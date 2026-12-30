use futures_executor::block_on;
use postgres::error::SqlState;
use postgres::{Client, NoTls};
use rdkafka::admin::{AdminClient, AdminOptions, NewTopic, TopicReplication};
use rdkafka::client::DefaultClientContext;
use rdkafka::config::ClientConfig;
use serde_json::{Value, json};
use std::process::Command;
use std::thread;
use std::time::{Duration, Instant};

pub fn env_or(key: &str, default: &str) -> String {
    std::env::var(key).unwrap_or_else(|_| default.to_string())
}

pub fn core_bin() -> String {
    env_or("CORE_BIN", "/app/deposit_core")
}

pub fn db_url() -> String {
    env_or(
        "DATABASE_URL",
        "postgresql://deposit:deposit@postgres:5432/deposits",
    )
}

pub fn kafka_bootstrap() -> String {
    env_or("KAFKA_BOOTSTRAP", "kafka:9092")
}

pub fn kafka_topic() -> String {
    env_or("KAFKA_TOPIC", "deposit.events")
}

pub fn replica_id() -> String {
    env_or("REPLICA_ID", "api")
}

pub fn connect_db() -> Result<Client, postgres::Error> {
    Client::connect(&db_url(), NoTls)
}

pub fn wait_for_tables(check_sql: &str, timeout: Duration) -> Result<(), String> {
    let deadline = Instant::now() + timeout;
    let mut last: Option<String>;
    loop {
        match connect_db() {
            Ok(mut client) => match client.query(check_sql, &[]) {
                Ok(_) => return Ok(()),
                Err(error) => last = Some(error.to_string()),
            },
            Err(error) => last = Some(error.to_string()),
        }
        if Instant::now() >= deadline {
            return Err(format!(
                "database is not ready: {}",
                last.unwrap_or_default()
            ));
        }
        thread::sleep(Duration::from_millis(500));
    }
}

pub fn is_retryable(error: &postgres::Error) -> bool {
    matches!(
        error.code(),
        Some(code) if *code == SqlState::UNIQUE_VIOLATION || *code == SqlState::T_R_DEADLOCK_DETECTED
    )
}

pub fn ensure_topic(timeout: Duration) -> Result<(), String> {
    let deadline = Instant::now() + timeout;
    let topic = kafka_topic();
    let mut last = String::new();
    while Instant::now() < deadline {
        let admin = ClientConfig::new()
            .set("bootstrap.servers", &kafka_bootstrap())
            .set("request.timeout.ms", "3000")
            .create::<AdminClient<DefaultClientContext>>();
        match admin {
            Ok(admin) => {
                let new_topic = NewTopic::new(&topic, 3, TopicReplication::Fixed(1));
                let result = block_on(admin.create_topics(&[new_topic], &AdminOptions::new()));
                match result {
                    Ok(results) => {
                        let mut exists = false;
                        let mut failed = None;
                        for result in results {
                            if let Err((_name, code)) = result {
                                if format!("{code:?}").contains("TopicAlreadyExists") {
                                    exists = true;
                                } else {
                                    failed = Some(format!("{code:?}"));
                                }
                            }
                        }
                        if failed.is_none() {
                            if exists {
                                return Ok(());
                            }
                            return Ok(());
                        }
                        last = failed.unwrap_or_default();
                    }
                    Err(error) => {
                        if format!("{error:?}").contains("TopicAlreadyExists") {
                            return Ok(());
                        }
                        last = format!("{error:?}");
                    }
                }
            }
            Err(error) => last = format!("{error:?}"),
        }
        thread::sleep(Duration::from_millis(500));
    }
    Err(format!("Kafka topic setup failed: {last}"))
}

pub enum CoreDecision {
    Applied {
        balance: i64,
        status: i32,
        effect_kind: i32,
        effect_amount: i64,
    },
    Rejected {
        reason_code: i32,
        reason: String,
    },
}

pub fn call_core(
    kind: i32,
    owner: i64,
    balance: i64,
    status: i32,
    amount: i64,
) -> Result<CoreDecision, String> {
    let args = [
        kind.to_string(),
        owner.to_string(),
        balance.to_string(),
        status.to_string(),
        amount.to_string(),
    ];
    let output = Command::new(core_bin())
        .args(&args)
        .output()
        .map_err(|error| format!("cannot run verified core: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "verified core failed (rc={:?}): {}",
            output.status.code(),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let lines: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .collect();
    if lines.len() != 1 {
        return Err(format!("unexpected core output: {stdout:?}"));
    }
    let parts: Vec<&str> = lines[0].split_whitespace().collect();
    match parts.as_slice() {
        ["APPLIED", balance, status, effect_kind, effect_amount] => Ok(CoreDecision::Applied {
            balance: balance.parse().map_err(|_| "bad balance from core")?,
            status: status.parse().map_err(|_| "bad status from core")?,
            effect_kind: effect_kind.parse().map_err(|_| "bad effect kind from core")?,
            effect_amount: effect_amount.parse().map_err(|_| "bad effect amount from core")?,
        }),
        ["REJECTED", reason] => {
            let reason_code: i32 = reason.parse().map_err(|_| "bad reason from core")?;
            let reason = match reason_code {
                1 => "deposit_closed",
                2 => "insufficient_funds",
                3 => "invalid_amount",
                _ => "unknown",
            };
            Ok(CoreDecision::Rejected {
                reason_code,
                reason: reason.to_string(),
            })
        }
        _ => Err(format!("unknown core line: {:?}", lines[0])),
    }
}

pub fn event_id_for(deposit_id: i64, sequence: i64) -> String {
    format!("dep-{deposit_id}-e{sequence}")
}

pub fn event_type_for(effect_kind: i32) -> &'static str {
    match effect_kind {
        0 => "DEPOSIT_OPENED",
        1 => "DEPOSIT_TOPPED_UP",
        2 => "DEPOSIT_WITHDRAWN",
        3 => "DEPOSIT_CLOSED",
        _ => "UNKNOWN_EFFECT",
    }
}

#[allow(clippy::too_many_arguments)]
pub fn make_payload(
    deposit_id: i64,
    owner: i64,
    sequence: i64,
    effect_kind: i32,
    effect_amount: i64,
    balance: i64,
    status: i32,
    op_id: &str,
) -> Value {
    json!({
        "event_id": event_id_for(deposit_id, sequence),
        "event_type": event_type_for(effect_kind),
        "aggregate_id": deposit_id,
        "aggregate_version": sequence,
        "owner": owner,
        "amount": effect_amount,
        "balance": balance,
        "status": status,
        "op_id": op_id,
    })
}

pub fn payload_json(payload: &Value) -> String {
    serde_json::to_string(payload).unwrap_or_else(|_| "{}".to_string())
}
