// Kafka adapter for the native service support library (6b.1.2).
// Implements the small subset of the Kafka wire protocol needed by the
// publisher and consumer roles without external crates.
struct KReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> KReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }
    fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }
    fn take(&mut self, len: usize) -> Result<&'a [u8], String> {
        if self.pos + len > self.data.len() {
            return Err("truncated kafka response".into());
        }
        let slice = &self.data[self.pos..self.pos + len];
        self.pos += len;
        Ok(slice)
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    fn i16(&mut self) -> Result<i16, String> {
        let bytes = self.take(2)?;
        Ok(i16::from_be_bytes([bytes[0], bytes[1]]))
    }
    fn i32(&mut self) -> Result<i32, String> {
        let bytes = self.take(4)?;
        Ok(i32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
    }
    fn i64(&mut self) -> Result<i64, String> {
        let bytes = self.take(8)?;
        Ok(i64::from_be_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]))
    }
    fn string(&mut self) -> Result<String, String> {
        let len = self.i16()?;
        if len < 0 {
            return Ok(String::new());
        }
        let bytes = self.take(len as usize)?;
        Ok(String::from_utf8_lossy(bytes).into_owned())
    }
    fn nullable_bytes(&mut self) -> Result<Option<&'a [u8]>, String> {
        let len = self.i32()?;
        if len < 0 {
            Ok(None)
        } else {
            Ok(Some(self.take(len as usize)?))
        }
    }
    fn array_len(&mut self) -> Result<usize, String> {
        let len = self.i32()?;
        if len < 0 {
            return Err("negative kafka array length".into());
        }
        Ok(len as usize)
    }
}

fn kw_i16(out: &mut Vec<u8>, value: i16) {
    out.extend_from_slice(&value.to_be_bytes());
}
fn kw_i32(out: &mut Vec<u8>, value: i32) {
    out.extend_from_slice(&value.to_be_bytes());
}
fn kw_i64(out: &mut Vec<u8>, value: i64) {
    out.extend_from_slice(&value.to_be_bytes());
}
fn kw_string(out: &mut Vec<u8>, value: &str) {
    kw_i16(out, value.len() as i16);
    out.extend_from_slice(value.as_bytes());
}
fn kw_bytes(out: &mut Vec<u8>, value: &[u8]) {
    kw_i32(out, value.len() as i32);
    out.extend_from_slice(value);
}

fn kafka_bootstrap() -> String {
    std::env::var("KAFKA_BOOTSTRAP").unwrap_or_else(|_| "127.0.0.1:9092".into())
}

fn kafka_topic() -> String {
    std::env::var("KAFKA_TOPIC").unwrap_or_else(|_| "axiom.events".into())
}

struct KafkaConn {
    stream: TcpStream,
    correlation: i32,
    client_id: String,
}

impl KafkaConn {
    fn connect(address: &str) -> Result<Self, String> {
        let resolved = address
            .to_socket_addrs()
            .map_err(|error| format!("cannot resolve kafka {address}: {error}"))?
            .next()
            .ok_or_else(|| format!("kafka {address} has no address"))?;
        let stream = TcpStream::connect_timeout(&resolved, Duration::from_secs(5))
            .map_err(|error| format!("cannot connect kafka {address}: {error}"))?;
        let _ = stream.set_nodelay(true);
        let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(10)));
        Ok(Self {
            stream,
            correlation: 0,
            client_id: "axiom-service".into(),
        })
    }

    fn request(&mut self, api_key: i16, version: i16, body: &[u8]) -> Result<Vec<u8>, String> {
        self.correlation = self.correlation.wrapping_add(1);
        let mut payload = Vec::with_capacity(body.len() + 32);
        kw_i16(&mut payload, api_key);
        kw_i16(&mut payload, version);
        kw_i32(&mut payload, self.correlation);
        kw_string(&mut payload, &self.client_id);
        payload.extend_from_slice(body);
        let mut frame = Vec::with_capacity(payload.len() + 4);
        kw_i32(&mut frame, payload.len() as i32);
        frame.extend_from_slice(&payload);
        self.stream
            .write_all(&frame)
            .and_then(|_| self.stream.flush())
            .map_err(|error| format!("kafka write failed: {error}"))?;
        let mut head = [0u8; 4];
        self.stream
            .read_exact(&mut head)
            .map_err(|error| format!("kafka read failed: {error}"))?;
        let len = i32::from_be_bytes(head);
        if len < 4 || len > 64 * 1024 * 1024 {
            return Err(format!("invalid kafka response length {len}"));
        }
        let mut response = vec![0u8; len as usize];
        self.stream
            .read_exact(&mut response)
            .map_err(|error| format!("kafka response read failed: {error}"))?;
        let correlation = i32::from_be_bytes([response[0], response[1], response[2], response[3]]);
        if correlation != self.correlation {
            return Err("kafka correlation id mismatch".into());
        }
        Ok(response[4..].to_vec())
    }
}

struct KafkaMetadata {
    brokers: BTreeMap<i32, (String, i32)>,
    partitions: Vec<(i32, i32)>,
}

fn kafka_metadata_once(bootstrap: &str, topic: &str) -> Result<KafkaMetadata, String> {
    let mut conn = KafkaConn::connect(bootstrap)?;
    let mut body = Vec::new();
    kw_i32(&mut body, 1);
    kw_string(&mut body, topic);
    let response = conn.request(3, 0, &body)?;
    let mut reader = KReader::new(&response);
    let broker_count = reader.array_len()?;
    let mut brokers = BTreeMap::new();
    for _ in 0..broker_count {
        let id = reader.i32()?;
        let host = reader.string()?;
        let port = reader.i32()?;
        brokers.insert(id, (host, port));
    }
    let topic_count = reader.array_len()?;
    let mut partitions = Vec::new();
    let mut topic_error = 0i16;
    for _ in 0..topic_count {
        let error = reader.i16()?;
        if error != 0 {
            topic_error = error;
        }
        let _name = reader.string()?;
        let partition_count = reader.array_len()?;
        for _ in 0..partition_count {
            let partition_error = reader.i16()?;
            let partition = reader.i32()?;
            let leader = reader.i32()?;
            let replica_count = reader.array_len()?;
            for _ in 0..replica_count {
                let _ = reader.i32()?;
            }
            let isr_count = reader.array_len()?;
            for _ in 0..isr_count {
                let _ = reader.i32()?;
            }
            if partition_error == 0 && partition >= 0 {
                partitions.push((partition, leader));
            }
        }
    }
    if partitions.is_empty() {
        return Err(format!("kafka metadata has no partitions (topic error {topic_error})"));
    }
    Ok(KafkaMetadata { brokers, partitions })
}

fn kafka_metadata(bootstrap: &str, topic: &str) -> Result<KafkaMetadata, String> {
    let mut last = String::new();
    for _ in 0..30 {
        match kafka_metadata_once(bootstrap, topic) {
            Ok(metadata) => return Ok(metadata),
            Err(error) => {
                last = error;
                std::thread::sleep(Duration::from_millis(200));
            }
        }
    }
    Err(format!("kafka metadata failed: {last}"))
}

fn kafka_broker_address(metadata: &KafkaMetadata, leader: i32) -> Result<String, String> {
    let (host, port) = metadata
        .brokers
        .get(&leader)
        .ok_or_else(|| format!("kafka leader {leader} is not in metadata"))?;
    Ok(format!("{host}:{port}"))
}

fn crc32_ieee(data: &[u8]) -> u32 {
    let mut crc = 0xffff_ffffu32;
    for byte in data {
        crc ^= *byte as u32;
        for _ in 0..8 {
            if crc & 1 != 0 {
                crc = (crc >> 1) ^ 0xedb8_8320;
            } else {
                crc >>= 1;
            }
        }
    }
    !crc
}

fn kafka_message_set(key: &str, value: &str) -> Vec<u8> {
    let mut message_body = Vec::new();
    message_body.push(0u8); // magic
    message_body.push(0u8); // attributes
    kw_bytes(&mut message_body, key.as_bytes());
    kw_bytes(&mut message_body, value.as_bytes());
    let crc = crc32_ieee(&message_body);
    let mut message = Vec::new();
    kw_i32(&mut message, crc as i32);
    message.extend_from_slice(&message_body);
    let mut set = Vec::new();
    kw_i64(&mut set, 0);
    kw_bytes(&mut set, &message);
    set
}

fn kafka_produce_once(
    bootstrap: &str,
    topic: &str,
    key: &str,
    value: &str,
) -> Result<(), String> {
    let metadata = kafka_metadata(bootstrap, topic)?;
    let (partition, leader) = metadata
        .partitions
        .iter()
        .find(|(partition, _)| *partition == 0)
        .copied()
        .or_else(|| metadata.partitions.first().copied())
        .ok_or("kafka metadata has no partitions")?;
    let address = kafka_broker_address(&metadata, leader)?;
    let mut conn = KafkaConn::connect(&address)?;
    let mut body = Vec::new();
    kw_i16(&mut body, 1); // acks=1
    kw_i32(&mut body, 10_000);
    kw_i32(&mut body, 1);
    kw_string(&mut body, topic);
    kw_i32(&mut body, 1);
    kw_i32(&mut body, partition);
    let set = kafka_message_set(key, value);
    kw_bytes(&mut body, &set);
    let response = conn.request(0, 0, &body)?;
    let mut reader = KReader::new(&response);
    let topic_count = reader.array_len()?;
    for _ in 0..topic_count {
        let _topic = reader.string()?;
        let partition_count = reader.array_len()?;
        for _ in 0..partition_count {
            let _partition = reader.i32()?;
            let error = reader.i16()?;
            let _base_offset = reader.i64()?;
            if error != 0 {
                return Err(format!("kafka produce error code {error}"));
            }
        }
    }
    Ok(())
}

fn kafka_deliver(topic: &str, payload: &JVal) -> Result<(), String> {
    let bootstrap = kafka_bootstrap();
    let key = jget(payload, "key")
        .and_then(|value| match value {
            JVal::Str(text) => Some(text.clone()),
            _ => None,
        })
        .unwrap_or_default();
    let value = json_stringify(payload);
    let mut last = String::new();
    for _ in 0..10 {
        match kafka_produce_once(&bootstrap, topic, &key, &value) {
            Ok(()) => return Ok(()),
            Err(error) => {
                last = error;
                std::thread::sleep(Duration::from_millis(200));
            }
        }
    }
    Err(format!("kafka publish failed: {last}"))
}

fn kafka_read_varint(data: &[u8], pos: &mut usize) -> Result<i64, String> {
    let mut value = 0u64;
    let mut shift = 0u32;
    loop {
        if *pos >= data.len() {
            return Err("truncated kafka varint".into());
        }
        let byte = data[*pos];
        *pos += 1;
        value |= ((byte & 0x7f) as u64) << shift;
        if byte & 0x80 == 0 {
            break;
        }
        shift += 7;
        if shift > 63 {
            return Err("kafka varint is too long".into());
        }
    }
    Ok(((value >> 1) as i64) ^ -((value & 1) as i64))
}

fn kafka_parse_message_set(
    data: &[u8],
    offset_base: i64,
) -> Result<Vec<(i64, String)>, String> {
    let _ = offset_base;
    let mut out = Vec::new();
    let mut pos = 0usize;
    while pos + 12 <= data.len() {
        let offset = i64::from_be_bytes([
            data[pos],
            data[pos + 1],
            data[pos + 2],
            data[pos + 3],
            data[pos + 4],
            data[pos + 5],
            data[pos + 6],
            data[pos + 7],
        ]);
        let size = i32::from_be_bytes([
            data[pos + 8],
            data[pos + 9],
            data[pos + 10],
            data[pos + 11],
        ]);
        pos += 12;
        if size <= 0 || pos + size as usize > data.len() {
            break;
        }
        let message = &data[pos..pos + size as usize];
        pos += size as usize;
        if message.len() < 5 {
            continue;
        }
        let magic = message[4];
        if magic == 0 || magic == 1 {
            let mut body_pos = 6usize;
            if magic == 1 {
                body_pos = 14;
            }
            let mut reader = KReader::new(&message[body_pos..]);
            let _key = reader.nullable_bytes()?;
            if let Some(value) = reader.nullable_bytes()? {
                out.push((offset, String::from_utf8_lossy(value).into_owned()));
            }
        } else if magic == 2 && message.len() >= 49 {
            let attributes =
                i16::from_be_bytes([message[9], message[10]]) as u16;
            let records_count =
                i32::from_be_bytes([message[45], message[46], message[47], message[48]]);
            let mut record_pos = 49usize;
            for _ in 0..records_count.max(0) {
                let record_len = kafka_read_varint(message, &mut record_pos)?;
                if record_len < 0 || record_pos + record_len as usize > message.len() {
                    break;
                }
                let record_end = record_pos + record_len as usize;
                let record = &message[..record_end];
                let mut rpos = record_pos;
                let _attrs = record.get(rpos).copied().unwrap_or(0);
                rpos += 1;
                let _timestamp = kafka_read_varint(record, &mut rpos)?;
                let offset_delta = kafka_read_varint(record, &mut rpos)?;
                let key_len = kafka_read_varint(record, &mut rpos)?;
                if key_len > 0 {
                    rpos += key_len as usize;
                }
                let value_len = kafka_read_varint(record, &mut rpos)?;
                let value = if value_len >= 0 && rpos + value_len as usize <= record.len() {
                    let bytes = &record[rpos..rpos + value_len as usize];
                    Some(String::from_utf8_lossy(bytes).into_owned())
                } else {
                    None
                };
                let _ = attributes;
                if let Some(value) = value {
                    out.push((offset + offset_delta, value));
                }
                record_pos = record_end;
            }
        }
    }
    Ok(out)
}

fn kafka_fetch_once(
    address: &str,
    topic: &str,
    partition: i32,
    offset: i64,
) -> Result<(Vec<(i64, String)>, i64), String> {
    let mut conn = KafkaConn::connect(address)?;
    let mut body = Vec::new();
    kw_i32(&mut body, -1); // replica id
    kw_i32(&mut body, 200); // max wait ms
    kw_i32(&mut body, 1); // min bytes
    kw_i32(&mut body, 1);
    kw_string(&mut body, topic);
    kw_i32(&mut body, 1);
    kw_i32(&mut body, partition);
    kw_i64(&mut body, offset);
    kw_i32(&mut body, 1_048_576);
    let response = conn.request(1, 1, &body)?;
    let mut reader = KReader::new(&response);
    let _throttle = reader.i32()?;
    let topic_count = reader.array_len()?;
    let mut messages = Vec::new();
    let mut high_watermark = offset;
    for _ in 0..topic_count {
        let _topic = reader.string()?;
        let partition_count = reader.array_len()?;
        for _ in 0..partition_count {
            let _partition = reader.i32()?;
            let error = reader.i16()?;
            let watermark = reader.i64()?;
            let set = reader.nullable_bytes()?;
            if error != 0 {
                return Err(format!("kafka fetch error code {error}"));
            }
            high_watermark = watermark;
            if let Some(set) = set {
                messages.extend(kafka_parse_message_set(set, offset)?);
            }
        }
    }
    Ok((messages, high_watermark))
}

fn kafka_process_envelope(backend: &Backend, text: &str) -> Result<bool, String> {
    let envelope = JParser::new(text)
        .parse()
        .map_err(|error| format!("invalid kafka event envelope: {error}"))?;
    let effect = jget(&envelope, "effect")
        .cloned()
        .ok_or("kafka event envelope is missing effect")?;
    let key = jget(&envelope, "key")
        .cloned()
        .ok_or("kafka event envelope is missing key")?;
    let event_id = match jget(&envelope, "effect_id") {
        Some(JVal::Str(text)) => text.clone(),
        _ => {
            return Err("kafka event envelope is missing effect_id".into());
        }
    };
    let body = obj(vec![
        ("key", key.clone()),
        ("op_id", JVal::Str(event_id.clone())),
        ("event", effect),
    ]);
    let (status, response) = backend_invoke(backend, &body);
    if status >= 500 {
        eprintln!(
            "kafka consumer: handler failed ({status}): {}",
            json_stringify(&response)
        );
        return Ok(false);
    }
    let replayed = matches!(jget(&response, "replayed"), Some(JVal::Bool(true)));
    if replayed
        && let Ok((_, duplicate_event)) = platform_event_json("duplicate")
    {
        let duplicate_body = obj(vec![
            ("key", key),
            ("op_id", JVal::Str(format!("dup-{event_id}"))),
            ("event", duplicate_event),
        ]);
        let (duplicate_status, duplicate_response) = backend_invoke(backend, &duplicate_body);
        if duplicate_status >= 500 {
            eprintln!(
                "kafka consumer: duplicate handler failed ({duplicate_status}): {}",
                json_stringify(&duplicate_response)
            );
        }
    }
    if let Backend::Postgres(pg) = backend {
        let _ = pg_note_consumer(pg, replayed);
    }
    eprintln!(
        "consumer: {} effect_id={}",
        if replayed { "duplicate" } else { "processed" },
        event_id
    );
    Ok(true)
}

fn run_kafka_consumer(backend: Backend) -> Result<(), String> {
    let bootstrap = kafka_bootstrap();
    let topic = kafka_topic();
    let mut offsets: BTreeMap<i32, i64> = BTreeMap::new();
    loop {
        let metadata = match kafka_metadata(&bootstrap, &topic) {
            Ok(metadata) => metadata,
            Err(error) => {
                eprintln!("kafka consumer: {error}");
                std::thread::sleep(Duration::from_millis(500));
                continue;
            }
        };
        let mut progress = false;
        for &(partition, leader) in &metadata.partitions {
            let address = match kafka_broker_address(&metadata, leader) {
                Ok(address) => address,
                Err(error) => {
                    eprintln!("kafka consumer: {error}");
                    continue;
                }
            };
            let offset = *offsets.get(&partition).unwrap_or(&0);
            match kafka_fetch_once(&address, &topic, partition, offset) {
                Ok((messages, _high_watermark)) => {
                    for (message_offset, text) in messages {
                        match kafka_process_envelope(&backend, &text) {
                            Ok(true) => {
                                offsets.insert(partition, message_offset + 1);
                                progress = true;
                            }
                            Ok(false) => break,
                            Err(error) => {
                                eprintln!("kafka consumer: skipping bad message: {error}");
                                offsets.insert(partition, message_offset + 1);
                                progress = true;
                            }
                        }
                    }
                }
                Err(error) => {
                    eprintln!("kafka consumer: fetch failed: {error}");
                }
            }
        }
        if !progress {
            std::thread::sleep(Duration::from_millis(100));
        }
    }
}
