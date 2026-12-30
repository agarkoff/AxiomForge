use crate::common::{
    connect_db, ensure_topic, env_or, kafka_bootstrap, kafka_topic, wait_for_tables,
};
use futures_executor::block_on;
use postgres::Client;
use rdkafka::config::ClientConfig;
use rdkafka::producer::{FutureProducer, FutureRecord};
use std::thread;
use std::time::Duration;

const NAME: &str = "effect-publisher";

pub fn run() -> Result<(), Box<dyn std::error::Error>> {
    wait_for_tables("SELECT 1 FROM pending_effects LIMIT 1", Duration::from_secs(45))?;
    ensure_topic(Duration::from_secs(45))?;

    let topic = kafka_topic();
    let producer: FutureProducer = ClientConfig::new()
        .set("bootstrap.servers", kafka_bootstrap())
        .set("acks", "all")
        .set("linger.ms", "5")
        .set("socket.timeout.ms", "10000")
        .create()?;
    let batch_size: i64 = env_or("EFFECT_BATCH_SIZE", "50").parse()?;
    let poll = Duration::from_millis(
        (env_or("EFFECT_POLL_SECONDS", "0.2").parse::<f64>()? * 1000.0) as u64,
    );
    eprintln!("[{NAME}] started");

    let mut client: Option<Client> = None;
    loop {
        if client.is_none() {
            match connect_db() {
                Ok(connected) => client = Some(connected),
                Err(error) => {
                    eprintln!("[{NAME}] database connect failed: {error}");
                    thread::sleep(Duration::from_millis(500));
                    continue;
                }
            }
        }

        let rows_result = {
            let conn = client.as_mut().expect("client connected");
            conn.query(
                "SELECT id, event_id, aggregate_id, payload FROM pending_effects \
                 WHERE status='NEW' ORDER BY id LIMIT $1",
                &[&batch_size],
            )
        };
        let rows = match rows_result {
            Ok(rows) => rows,
            Err(error) => {
                eprintln!("[{NAME}] query failed: {error}");
                client = None;
                thread::sleep(Duration::from_millis(500));
                continue;
            }
        };
        if rows.is_empty() {
            thread::sleep(poll);
            continue;
        }

        'batch: for row in rows {
            let row_id: i64 = row.get(0);
            let event_id: String = row.get(1);
            let aggregate_id: i64 = row.get(2);
            let payload: String = row.get(3);
            let key = aggregate_id.to_string();
            let record = FutureRecord::to(&topic).payload(&payload).key(&key);
            let delivery = block_on(producer.send(record, Duration::from_secs(10)));
            match delivery {
                Ok(_delivery) => {
                    let update = {
                        let conn = client.as_mut().expect("client connected");
                        conn.execute(
                            "UPDATE pending_effects SET status='SENT', sent_at=now() \
                             WHERE id=$1 AND status='NEW'",
                            &[&row_id],
                        )
                    };
                    match update {
                        Ok(_) => {
                            eprintln!(
                                "[{NAME}] delivered {event_id} aggregate={aggregate_id}"
                            );
                        }
                        Err(error) => {
                            eprintln!("[{NAME}] mark SENT failed: {error}");
                            client = None;
                            break 'batch;
                        }
                    }
                }
                Err((error, _message)) => {
                    eprintln!("[{NAME}] publish failed: {error}");
                    thread::sleep(Duration::from_millis(500));
                    break 'batch;
                }
            }
        }
    }
}
