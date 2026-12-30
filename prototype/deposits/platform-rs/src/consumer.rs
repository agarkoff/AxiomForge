use crate::common::{
    connect_db, ensure_topic, env_or, kafka_bootstrap, kafka_topic, wait_for_tables,
};
use postgres::{Client, Transaction};
use rdkafka::Message;
use rdkafka::config::ClientConfig;
use rdkafka::consumer::{BaseConsumer, CommitMode, Consumer};
use serde_json::Value;
use std::thread;
use std::time::Duration;

const NAME: &str = "effect-consumer";

fn required_i64(payload: &Value, key: &str) -> Result<i64, String> {
    payload
        .get(key)
        .and_then(Value::as_i64)
        .ok_or_else(|| format!("missing or invalid integer field {key:?}"))
}

fn required_str(payload: &Value, key: &str) -> Result<String, String> {
    payload
        .get(key)
        .and_then(Value::as_str)
        .map(str::to_string)
        .ok_or_else(|| format!("missing or invalid string field {key:?}"))
}

fn apply_event(
    tx: &mut Transaction<'_>,
    payload: &Value,
    inserted: bool,
) -> Result<(), String> {
    if !inserted {
        return Ok(());
    }
    let event_type = required_str(payload, "event_type")?;
    let deposit_id = required_i64(payload, "aggregate_id")?;
    let sequence = required_i64(payload, "aggregate_version")?;
    let owner = required_i64(payload, "owner")?;
    let amount = required_i64(payload, "amount")?;
    let expected_balance = required_i64(payload, "balance")?;
    let expected_status_i64 = required_i64(payload, "status")?;
    let expected_status = expected_status_i64 as i32;

    match event_type.as_str() {
        "DEPOSIT_OPENED" => {
            tx.execute(
                "INSERT INTO projected_deposits \
                 (deposit_id, owner, balance, event_seq, status) VALUES ($1, $2, $3, $4, $5)",
                &[
                    &deposit_id,
                    &owner,
                    &expected_balance,
                    &sequence,
                    &expected_status,
                ],
            )
            .map_err(|error| error.to_string())?;
        }
        "DEPOSIT_TOPPED_UP" => {
            let changed = tx
                .execute(
                    "UPDATE projected_deposits SET balance = balance + $1, event_seq = $2 \
                     WHERE deposit_id = $3 AND event_seq = $4 AND status = 0",
                    &[&amount, &sequence, &deposit_id, &(sequence - 1)],
                )
                .map_err(|error| error.to_string())?;
            if changed != 1 {
                return Err(format!(
                    "projection out of order for {event_type} deposit={deposit_id} seq={sequence}"
                ));
            }
        }
        "DEPOSIT_WITHDRAWN" => {
            let changed = tx
                .execute(
                    "UPDATE projected_deposits SET balance = balance - $1, event_seq = $2 \
                     WHERE deposit_id = $3 AND event_seq = $4 AND status = 0",
                    &[&amount, &sequence, &deposit_id, &(sequence - 1)],
                )
                .map_err(|error| error.to_string())?;
            if changed != 1 {
                return Err(format!(
                    "projection out of order for {event_type} deposit={deposit_id} seq={sequence}"
                ));
            }
        }
        "DEPOSIT_CLOSED" => {
            let changed = tx
                .execute(
                    "UPDATE projected_deposits SET balance = 0, status = 1, event_seq = $1 \
                     WHERE deposit_id = $2 AND event_seq = $3 AND status = 0",
                    &[&sequence, &deposit_id, &(sequence - 1)],
                )
                .map_err(|error| error.to_string())?;
            if changed != 1 {
                return Err(format!(
                    "projection out of order for {event_type} deposit={deposit_id} seq={sequence}"
                ));
            }
        }
        other => return Err(format!("unknown event type {other:?}")),
    }

    let row = tx
        .query_opt(
            "SELECT owner, balance, event_seq, status FROM projected_deposits \
             WHERE deposit_id = $1",
            &[&deposit_id],
        )
        .map_err(|error| error.to_string())?
        .ok_or_else(|| format!("projection row missing for deposit={deposit_id}"))?;
    let actual = (
        row.get::<_, i64>(0),
        row.get::<_, i64>(1),
        row.get::<_, i64>(2),
        row.get::<_, i32>(3),
    );
    let expected = (owner, expected_balance, sequence, expected_status);
    if actual != expected {
        return Err(format!(
            "projection mismatch deposit={deposit_id} seq={sequence}: {actual:?} != {expected:?}"
        ));
    }
    Ok(())
}

fn process_message(client: &mut Client, payload: &Value) -> Result<(bool, bool), String> {
    let mut tx = client.transaction().map_err(|error| error.to_string())?;
    let event_id = required_str(payload, "event_id")?;
    let aggregate_id = required_i64(payload, "aggregate_id")?;
    let aggregate_version = required_i64(payload, "aggregate_version")?;
    let event_type = required_str(payload, "event_type")?;
    let amount = required_i64(payload, "amount")?;

    let inserted_row = tx
        .query_opt(
            "INSERT INTO processed_events \
             (event_id, aggregate_id, aggregate_version, event_type, amount) \
             VALUES ($1, $2, $3, $4, $5) \
             ON CONFLICT (event_id) DO NOTHING RETURNING event_id",
            &[
                &event_id,
                &aggregate_id,
                &aggregate_version,
                &event_type,
                &amount,
            ],
        )
        .map_err(|error| error.to_string())?;
    let inserted = inserted_row.is_some();
    apply_event(&mut tx, payload, inserted)?;
    let processed_delta: i64 = if inserted { 1 } else { 0 };
    let duplicate_delta: i64 = if inserted { 0 } else { 1 };
    tx.execute(
        "UPDATE consumer_stats SET deliveries = deliveries + 1, \
         processed = processed + $1, duplicates = duplicates + $2 WHERE id = 1",
        &[&processed_delta, &duplicate_delta],
    )
    .map_err(|error| error.to_string())?;
    tx.commit().map_err(|error| error.to_string())?;
    Ok((inserted, !inserted))
}

pub fn run() -> Result<(), Box<dyn std::error::Error>> {
    wait_for_tables("SELECT 1 FROM projected_deposits LIMIT 1", Duration::from_secs(45))?;
    ensure_topic(Duration::from_secs(45))?;

    let topic = kafka_topic();
    let group = env_or("CONSUMER_GROUP", "deposit-projection");
    let consumer: BaseConsumer = ClientConfig::new()
        .set("bootstrap.servers", kafka_bootstrap())
        .set("group.id", group)
        .set("auto.offset.reset", "earliest")
        .set("enable.auto.commit", "false")
        .set("session.timeout.ms", "10000")
        .set("request.timeout.ms", "15000")
        .create()?;
    consumer.subscribe(&[topic.as_str()])?;
    eprintln!("[{NAME}] started");

    let mut client = connect_db()?;
    loop {
        let message = match consumer.poll(Duration::from_millis(500)) {
            None => continue,
            Some(Ok(message)) => message,
            Some(Err(error)) => {
                eprintln!("[{NAME}] poll error: {error}");
                continue;
            }
        };
        let payload_text = match message.payload() {
            Some(bytes) => String::from_utf8_lossy(bytes).into_owned(),
            None => {
                let _ = consumer.commit_message(&message, CommitMode::Sync);
                continue;
            }
        };
        let payload: Value = match serde_json::from_str(&payload_text) {
            Ok(payload) => payload,
            Err(error) => {
                eprintln!("[{NAME}] invalid JSON skipped: {error}");
                let _ = consumer.commit_message(&message, CommitMode::Sync);
                continue;
            }
        };
        loop {
            match process_message(&mut client, &payload) {
                Ok((inserted, _duplicate)) => {
                    let kind = if inserted {
                        "processed"
                    } else {
                        "DEDUPLICATED duplicate"
                    };
                    let event_id = payload
                        .get("event_id")
                        .and_then(Value::as_str)
                        .unwrap_or("?");
                    eprintln!(
                        "[{NAME}] {kind} {event_id} offset={}",
                        message.offset()
                    );
                    if let Err(error) = consumer.commit_message(&message, CommitMode::Sync) {
                        eprintln!("[{NAME}] commit failed: {error}");
                    }
                    break;
                }
                Err(error) => {
                    eprintln!("[{NAME}] message failed, retrying: {error}");
                    thread::sleep(Duration::from_millis(500));
                    match connect_db() {
                        Ok(reconnected) => client = reconnected,
                        Err(connect_error) => {
                            eprintln!("[{NAME}] database reconnect failed: {connect_error}");
                        }
                    }
                }
            }
        }
    }
}
