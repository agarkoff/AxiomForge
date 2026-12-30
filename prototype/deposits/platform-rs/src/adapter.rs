use crate::common::{
    CoreDecision, call_core, connect_db, env_or, event_id_for, event_type_for, is_retryable,
    make_payload, payload_json, replica_id, wait_for_tables,
};
use postgres::types::ToSql;
use postgres::{Client, Transaction};
use serde_json::{Value, json};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tiny_http::{Header, Method, Request, Response, Server, StatusCode};

const MAX_TX_ATTEMPTS: usize = 24;
const MAX_BODY_BYTES: usize = 64 * 1024;
const WORKERS: usize = 32;

static OP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct ApiError {
    status: u16,
    body: Value,
}

impl ApiError {
    fn new(status: u16, error: &str) -> Self {
        Self {
            status,
            body: json!({ "error": error }),
        }
    }
    fn with_detail(status: u16, body: Value) -> Self {
        Self { status, body }
    }
}

enum OpErr {
    Db(postgres::Error),
    Api(ApiError),
}

impl From<postgres::Error> for OpErr {
    fn from(error: postgres::Error) -> Self {
        Self::Db(error)
    }
}

fn internal(detail: impl ToString) -> ApiError {
    ApiError::with_detail(
        500,
        json!({ "error": "internal_error", "detail": detail.to_string() }),
    )
}

fn parse_int(body: &Value, field: &str, minimum: Option<i64>) -> Result<i64, ApiError> {
    let value = body.get(field).and_then(Value::as_i64).ok_or_else(|| {
        ApiError::with_detail(
            400,
            json!({ "error": "invalid_field", "field": field, "detail": "integer expected" }),
        )
    })?;
    if let Some(minimum) = minimum
        && value < minimum
    {
        return Err(ApiError::with_detail(
            400,
            json!({
                "error": "invalid_field",
                "field": field,
                "detail": format!("must be >= {minimum}")
            }),
        ));
    }
    Ok(value)
}

fn generate_op_id() -> String {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_nanos())
        .unwrap_or(0);
    let counter = OP_COUNTER.fetch_add(1, Ordering::Relaxed);
    format!("op-{nanos:x}-{counter:x}")
}

fn parse_op_id(body: &Value) -> Result<String, ApiError> {
    match body.get("op_id") {
        None | Some(Value::Null) => Ok(generate_op_id()),
        Some(Value::String(value)) if !value.is_empty() && value.len() <= 200 => Ok(value.clone()),
        _ => Err(ApiError::with_detail(
            400,
            json!({ "error": "invalid_field", "field": "op_id" }),
        )),
    }
}

fn lookup_stored_operation(
    tx: &mut Transaction<'_>,
    op_id: &str,
    deposit_id: i64,
    kind: i32,
) -> Result<Option<(u16, Value)>, OpErr> {
    let row = tx
        .query_opt(
            "SELECT deposit_id, kind, http_status, response_json FROM operations WHERE op_id=$1",
            &[&op_id],
        )
        .map_err(OpErr::Db)?;
    let Some(row) = row else {
        return Ok(None);
    };
    let old_deposit_id: i64 = row.get(0);
    let old_kind: i32 = row.get(1);
    let old_status: i32 = row.get(2);
    let old_response: String = row.get(3);
    if old_deposit_id != deposit_id || old_kind != kind {
        return Err(OpErr::Api(ApiError::with_detail(
            409,
            json!({
                "error": "op_id_conflict",
                "detail": "op_id was already used for another deposit or operation kind"
            }),
        )));
    }
    let response: Value = serde_json::from_str(&old_response)
        .map_err(|error| OpErr::Api(internal(format!("stored response is invalid: {error}"))))?;
    Ok(Some((old_status as u16, response)))
}

#[allow(clippy::too_many_arguments)]
fn make_response(
    op_id: &str,
    deposit_id: i64,
    owner: i64,
    balance: i64,
    status: i32,
    sequence: i64,
    effect_kind: i32,
    effect_amount: i64,
) -> Value {
    json!({
        "op_id": op_id,
        "deposit": {
            "id": deposit_id,
            "owner": owner,
            "balance": balance,
            "status": status,
        },
        "effect": {
            "event_id": event_id_for(deposit_id, sequence),
            "event_type": event_type_for(effect_kind),
            "aggregate_id": deposit_id,
            "sequence": sequence,
            "amount": effect_amount,
        },
        "replica": replica_id(),
    })
}

fn handle_open(body: Value) -> Result<(u16, Value), ApiError> {
    let owner = parse_int(&body, "owner", Some(0))?;
    let amount = parse_int(&body, "amount", Some(0))?;
    let op_id = parse_op_id(&body)?;

    for _ in 0..MAX_TX_ATTEMPTS {
        let mut client = connect_db().map_err(|error| internal(error))?;
        let result: Result<(u16, Value), OpErr> = (|| {
            let mut tx = client.transaction().map_err(OpErr::Db)?;
            if let Some(row) = tx
                .query_opt(
                    "SELECT http_status, response_json FROM operations WHERE op_id=$1",
                    &[&op_id],
                )
                .map_err(OpErr::Db)?
            {
                let status: i32 = row.get(0);
                let response_json: String = row.get(1);
                let response: Value = serde_json::from_str(&response_json)
                    .map_err(|error| OpErr::Api(internal(error)))?;
                return Ok((status as u16, response));
            }

            let decision =
                call_core(0, owner, 0, 0, amount).map_err(|error| OpErr::Api(internal(error)))?;
            let CoreDecision::Applied {
                balance,
                status,
                effect_kind,
                effect_amount,
            } = decision
            else {
                return Err(OpErr::Api(internal("core rejected open unexpectedly")));
            };

            let row = tx
                .query_one(
                    "INSERT INTO deposits (owner, balance, status, event_seq) \
                     VALUES ($1, $2, $3, $4) RETURNING id",
                    &[&owner, &balance, &status, &1i64],
                )
                .map_err(OpErr::Db)?;
            let deposit_id: i64 = row.get(0);
            let event_id = event_id_for(deposit_id, 1);
            let event_type = event_type_for(effect_kind);
            let payload = make_payload(
                deposit_id,
                owner,
                1,
                effect_kind,
                effect_amount,
                balance,
                status,
                &op_id,
            );
            let payload_text = payload_json(&payload);
            let response = make_response(
                &op_id,
                deposit_id,
                owner,
                balance,
                status,
                1,
                effect_kind,
                effect_amount,
            );
            let response_text = serde_json::to_string(&response)
                .map_err(|error| OpErr::Api(internal(error)))?;

            let insert_effect: &[&(dyn ToSql + Sync)] = &[
                &event_id,
                &deposit_id,
                &1i64,
                &effect_kind,
                &event_type,
                &effect_amount,
                &payload_text,
            ];
            tx.execute(
                "INSERT INTO pending_effects \
                 (event_id, aggregate_id, aggregate_version, event_kind, event_type, amount, payload) \
                 VALUES ($1, $2, $3, $4, $5, $6, $7)",
                insert_effect,
            )
            .map_err(OpErr::Db)?;
            let insert_operation: &[&(dyn ToSql + Sync)] =
                &[&op_id, &deposit_id, &0i32, &201i32, &response_text];
            tx.execute(
                "INSERT INTO operations (op_id, deposit_id, kind, http_status, response_json) \
                 VALUES ($1, $2, $3, $4, $5)",
                insert_operation,
            )
            .map_err(OpErr::Db)?;
            tx.commit().map_err(OpErr::Db)?;
            Ok((201, response))
        })();

        match result {
            Ok(response) => return Ok(response),
            Err(OpErr::Api(error)) => return Err(error),
            Err(OpErr::Db(error)) if is_retryable(&error) => continue,
            Err(OpErr::Db(error)) => return Err(internal(error)),
        }
    }
    Err(ApiError::new(503, "too_many_concurrent_retries"))
}

fn handle_operation(
    deposit_id: i64,
    kind_name: &str,
    body: Value,
) -> Result<(u16, Value), ApiError> {
    let kind = match kind_name {
        "topup" => 1i32,
        "withdraw" => 2i32,
        "close" => 3i32,
        _ => return Err(ApiError::new(404, "unknown_operation")),
    };
    let op_id = parse_op_id(&body)?;
    let amount = if kind_name == "close" {
        match body.get("amount") {
            None | Some(Value::Null) => 0,
            _ => parse_int(&body, "amount", Some(0))?,
        }
    } else {
        parse_int(&body, "amount", Some(0))?
    };

    for _ in 0..MAX_TX_ATTEMPTS {
        let mut client = connect_db().map_err(|error| internal(error))?;
        let result: Result<(u16, Value), OpErr> = (|| {
            let mut tx = client.transaction().map_err(OpErr::Db)?;
            let row = tx
                .query_opt(
                    "SELECT owner, balance, status, event_seq FROM deposits \
                     WHERE id=$1 FOR UPDATE",
                    &[&deposit_id],
                )
                .map_err(OpErr::Db)?;
            let Some(row) = row else {
                return Err(OpErr::Api(ApiError::new(404, "deposit_not_found")));
            };
            let owner: i64 = row.get(0);
            let balance: i64 = row.get(1);
            let status: i32 = row.get(2);
            let sequence: i64 = row.get(3);

            if let Some(stored) = lookup_stored_operation(&mut tx, &op_id, deposit_id, kind)? {
                return Ok(stored);
            }

            let decision = call_core(kind, owner, balance, status, amount)
                .map_err(|error| OpErr::Api(internal(error)))?;
            let (new_balance, new_status, effect_kind, effect_amount) = match decision {
                CoreDecision::Applied {
                    balance,
                    status,
                    effect_kind,
                    effect_amount,
                } => (balance, status, effect_kind, effect_amount),
                CoreDecision::Rejected {
                    reason_code,
                    reason,
                } => {
                    return Err(OpErr::Api(ApiError::with_detail(
                        422,
                        json!({
                            "error": "rejected",
                            "deposit_id": deposit_id,
                            "reason_code": reason_code,
                            "reason": reason,
                        }),
                    )));
                }
            };

            let new_sequence = sequence + 1;
            tx.execute(
                "UPDATE deposits SET balance=$1, status=$2, event_seq=$3 WHERE id=$4",
                &[&new_balance, &new_status, &new_sequence, &deposit_id],
            )
            .map_err(OpErr::Db)?;

            let event_id = event_id_for(deposit_id, new_sequence);
            let event_type = event_type_for(effect_kind);
            let payload = make_payload(
                deposit_id,
                owner,
                new_sequence,
                effect_kind,
                effect_amount,
                new_balance,
                new_status,
                &op_id,
            );
            let payload_text = payload_json(&payload);
            let response = make_response(
                &op_id,
                deposit_id,
                owner,
                new_balance,
                new_status,
                new_sequence,
                effect_kind,
                effect_amount,
            );
            let response_text = serde_json::to_string(&response)
                .map_err(|error| OpErr::Api(internal(error)))?;

            let insert_effect: &[&(dyn ToSql + Sync)] = &[
                &event_id,
                &deposit_id,
                &new_sequence,
                &effect_kind,
                &event_type,
                &effect_amount,
                &payload_text,
            ];
            tx.execute(
                "INSERT INTO pending_effects \
                 (event_id, aggregate_id, aggregate_version, event_kind, event_type, amount, payload) \
                 VALUES ($1, $2, $3, $4, $5, $6, $7)",
                insert_effect,
            )
            .map_err(OpErr::Db)?;
            let insert_operation: &[&(dyn ToSql + Sync)] =
                &[&op_id, &deposit_id, &kind, &200i32, &response_text];
            tx.execute(
                "INSERT INTO operations (op_id, deposit_id, kind, http_status, response_json) \
                 VALUES ($1, $2, $3, $4, $5)",
                insert_operation,
            )
            .map_err(OpErr::Db)?;
            tx.commit().map_err(OpErr::Db)?;
            Ok((200, response))
        })();

        match result {
            Ok(response) => return Ok(response),
            Err(OpErr::Api(error)) => return Err(error),
            Err(OpErr::Db(error)) if is_retryable(&error) => continue,
            Err(OpErr::Db(error)) => return Err(internal(error)),
        }
    }
    Err(ApiError::new(503, "too_many_concurrent_retries"))
}

fn get_deposit(deposit_id: i64) -> Result<Value, ApiError> {
    let mut client = connect_db().map_err(|error| internal(error))?;
    let row = client
        .query_opt(
            "SELECT id, owner, balance, status FROM deposits WHERE id=$1",
            &[&deposit_id],
        )
        .map_err(|error| internal(error))?;
    let Some(row) = row else {
        return Err(ApiError::new(404, "deposit_not_found"));
    };
    let id: i64 = row.get(0);
    let owner: i64 = row.get(1);
    let balance: i64 = row.get(2);
    let status: i32 = row.get(3);
    Ok(json!({
        "deposit": {
            "id": id,
            "owner": owner,
            "balance": balance,
            "status": status,
        }
    }))
}

fn get_events(deposit_id: i64) -> Result<Value, ApiError> {
    let mut client = connect_db().map_err(|error| internal(error))?;
    let exists = client
        .query_opt("SELECT id FROM deposits WHERE id=$1", &[&deposit_id])
        .map_err(|error| internal(error))?;
    if exists.is_none() {
        return Err(ApiError::new(404, "deposit_not_found"));
    }
    let rows = client
        .query(
            "SELECT event_id, aggregate_version, event_kind, event_type, amount, \
                    status, payload, sent_at IS NOT NULL \
             FROM pending_effects WHERE aggregate_id=$1 ORDER BY aggregate_version ASC",
            &[&deposit_id],
        )
        .map_err(|error| internal(error))?;
    let mut events = Vec::with_capacity(rows.len());
    for row in rows {
        let event_id: String = row.get(0);
        let sequence: i64 = row.get(1);
        let event_kind: i32 = row.get(2);
        let event_type: String = row.get(3);
        let amount: i64 = row.get(4);
        let status: String = row.get(5);
        let payload_text: String = row.get(6);
        let payload: Value = serde_json::from_str(&payload_text).unwrap_or(Value::Null);
        let sent: bool = row.get(7);
        events.push(json!({
            "event_id": event_id,
            "sequence": sequence,
            "event_kind": event_kind,
            "event_type": event_type,
            "amount": amount,
            "status": status,
            "payload": payload,
            "sent": sent,
        }));
    }
    Ok(json!({ "deposit_id": deposit_id, "events": events }))
}

fn scalar(client: &mut Client, sql: &str) -> Result<i64, postgres::Error> {
    let row = client.query_one(sql, &[])?;
    Ok(row.get::<_, i64>(0))
}

fn collect_stats() -> Result<Value, ApiError> {
    let mut client = connect_db().map_err(|error| internal(error))?;
    let deposits = scalar(&mut client, "SELECT count(*) FROM deposits").map_err(internal)?;
    let active =
        scalar(&mut client, "SELECT count(*) FROM deposits WHERE status=0").map_err(internal)?;
    let closed =
        scalar(&mut client, "SELECT count(*) FROM deposits WHERE status=1").map_err(internal)?;
    let sum_balance = scalar(
        &mut client,
        "SELECT coalesce(sum(balance), 0)::BIGINT FROM deposits",
    )
    .map_err(internal)?;
    let operations = scalar(&mut client, "SELECT count(*) FROM operations").map_err(internal)?;
    let effects_total =
        scalar(&mut client, "SELECT count(*) FROM pending_effects").map_err(internal)?;
    let effects_pending = scalar(
        &mut client,
        "SELECT count(*) FROM pending_effects WHERE status='NEW'",
    )
    .map_err(internal)?;
    let effects_sent = scalar(
        &mut client,
        "SELECT count(*) FROM pending_effects WHERE status='SENT'",
    )
    .map_err(internal)?;
    let processed_events =
        scalar(&mut client, "SELECT count(*) FROM processed_events").map_err(internal)?;
    let projected_deposits =
        scalar(&mut client, "SELECT count(*) FROM projected_deposits").map_err(internal)?;
    let consumer_deliveries = scalar(
        &mut client,
        "SELECT deliveries FROM consumer_stats WHERE id=1",
    )
    .map_err(internal)?;
    let consumer_duplicates = scalar(
        &mut client,
        "SELECT duplicates FROM consumer_stats WHERE id=1",
    )
    .map_err(internal)?;
    let consumer_processed = scalar(
        &mut client,
        "SELECT processed FROM consumer_stats WHERE id=1",
    )
    .map_err(internal)?;
    let projection_mismatches = scalar(
        &mut client,
        "SELECT count(*) FROM (\
            SELECT d.id FROM deposits d \
            FULL OUTER JOIN projected_deposits p ON p.deposit_id = d.id \
            WHERE d.id IS NULL OR p.deposit_id IS NULL \
               OR d.owner <> p.owner OR d.balance <> p.balance \
               OR d.event_seq <> p.event_seq OR d.status <> p.status\
         ) diff",
    )
    .map_err(internal)?;
    let sequence_effect_mismatches = scalar(
        &mut client,
        "SELECT count(*) FROM deposits d \
         WHERE d.event_seq <> (\
             SELECT count(*) FROM pending_effects e WHERE e.aggregate_id = d.id\
         )",
    )
    .map_err(internal)?;
    let contiguous_sequence_mismatches = scalar(
        &mut client,
        "SELECT count(*) FROM deposits d \
         WHERE EXISTS (\
             SELECT 1 FROM generate_series(1, d.event_seq) g \
             WHERE NOT EXISTS (\
                 SELECT 1 FROM pending_effects e \
                 WHERE e.aggregate_id = d.id AND e.aggregate_version = g\
             )\
         )",
    )
    .map_err(internal)?;
    Ok(json!({
        "deposits": deposits,
        "active": active,
        "closed": closed,
        "sum_balance": sum_balance,
        "operations": operations,
        "effects_total": effects_total,
        "effects_pending": effects_pending,
        "effects_sent": effects_sent,
        "processed_events": processed_events,
        "projected_deposits": projected_deposits,
        "consumer_deliveries": consumer_deliveries,
        "consumer_duplicates": consumer_duplicates,
        "consumer_processed": consumer_processed,
        "projection_mismatches": projection_mismatches,
        "sequence_effect_mismatches": sequence_effect_mismatches,
        "contiguous_sequence_mismatches": contiguous_sequence_mismatches,
        "replica": replica_id(),
    }))
}

fn parse_body(raw: &str) -> Result<Value, ApiError> {
    if raw.len() > MAX_BODY_BYTES {
        return Err(ApiError::new(413, "body_too_large"));
    }
    if raw.trim().is_empty() {
        return Ok(json!({}));
    }
    serde_json::from_str(raw).map_err(|_| ApiError::new(400, "invalid_json"))
}

fn dispatch(is_get: bool, is_post: bool, path: &str, raw_body: &str) -> (u16, Value) {
    let outcome: Result<(u16, Value), ApiError> = (|| {
        if is_get && path == "/health" {
            return Ok((200, json!({ "status": "ok", "replica": replica_id() })));
        }
        if is_get && path == "/stats" {
            return Ok((200, collect_stats()?));
        }
        if is_post && path == "/deposits" {
            let body = parse_body(raw_body)?;
            return handle_open(body);
        }
        let parts: Vec<&str> = path
            .trim_matches('/')
            .split('/')
            .filter(|part| !part.is_empty())
            .collect();
        if parts.len() == 2 && parts[0] == "deposits" {
            if let Ok(deposit_id) = parts[1].parse::<i64>() {
                if is_get {
                    return Ok((200, get_deposit(deposit_id)?));
                }
            }
        }
        if parts.len() == 3 && parts[0] == "deposits" {
            if let Ok(deposit_id) = parts[1].parse::<i64>() {
                if parts[2] == "events" && is_get {
                    return Ok((200, get_events(deposit_id)?));
                }
                if parts[2] == "ops" && is_post {
                    let body = parse_body(raw_body)?;
                    let kind_name = body
                        .get("kind")
                        .and_then(Value::as_str)
                        .map(str::to_string)
                        .ok_or_else(|| {
                            ApiError::with_detail(
                                400,
                                json!({ "error": "invalid_field", "field": "kind" }),
                            )
                        })?;
                    return handle_operation(deposit_id, &kind_name, body);
                }
            }
        }
        Err(ApiError::new(404, "not_found"))
    })();
    match outcome {
        Ok(response) => response,
        Err(error) => (error.status, error.body),
    }
}

fn respond(request: Request, status: u16, body: Value) {
    let data = serde_json::to_vec(&body).unwrap_or_default();
    let response = Response::from_data(data)
        .with_status_code(StatusCode(status))
        .with_header(
            Header::from_bytes(&b"Content-Type"[..], &b"application/json"[..])
                .expect("static header"),
        );
    if let Err(error) = request.respond(response) {
        eprintln!("[{}] respond error: {error}", replica_id());
    }
}

fn handle_request(mut request: Request) {
    let is_get = request.method() == &Method::Get;
    let is_post = request.method() == &Method::Post;
    let path = request
        .url()
        .split('?')
        .next()
        .unwrap_or("")
        .to_string();
    let mut raw_body = String::new();
    if is_post {
        if let Err(error) = request.as_reader().read_to_string(&mut raw_body) {
            eprintln!("[{}] body read error: {error}", replica_id());
            respond(
                request,
                400,
                json!({ "error": "invalid_body" }),
            );
            return;
        }
    }
    let (status, body) = dispatch(is_get, is_post, &path, &raw_body);
    respond(request, status, body);
}

pub fn run() -> Result<(), Box<dyn std::error::Error>> {
    wait_for_tables("SELECT 1 FROM deposits LIMIT 1", Duration::from_secs(45))?;
    let port: u16 = env_or("PORT", "8080").parse()?;
    let server = Arc::new(
        Server::http(("0.0.0.0", port)).map_err(|error| format!("cannot bind HTTP server: {error}"))?,
    );
    eprintln!("[{}] listening on 0.0.0.0:{port}", replica_id());
    let mut workers = Vec::with_capacity(WORKERS);
    for _ in 0..WORKERS {
        let server = Arc::clone(&server);
        workers.push(thread::spawn(move || loop {
            match server.recv() {
                Ok(request) => handle_request(request),
                Err(error) => {
                    eprintln!("[{}] HTTP receive error: {error}", replica_id());
                    break;
                }
            }
        }));
    }
    for handle in workers {
        let _ = handle.join();
    }
    Ok(())
}
