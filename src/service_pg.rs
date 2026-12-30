// PostgreSQL storage backend for the native service support library (6b.1.1).
// The wire protocol is implemented in-process so the generated service binary
// stays a static rustc-only build with no external crates.
#[derive(Clone)]
struct PgConfig {
    host: String,
    port: u16,
    user: String,
    password: String,
    database: String,
    namespace: String,
    pool: std::sync::Arc<std::sync::Mutex<Vec<PgConn>>>,
}

#[derive(Clone)]
enum Backend {
    File(PathBuf),
    Postgres(PgConfig),
}

fn parse_percent_text(text: &str) -> Result<String, String> {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() {
                return Err("truncated percent escape".into());
            }
            let hi = (bytes[i + 1] as char)
                .to_digit(16)
                .ok_or("invalid percent escape")?;
            let lo = (bytes[i + 2] as char)
                .to_digit(16)
                .ok_or("invalid percent escape")?;
            out.push(((hi << 4) | lo) as u8);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).map_err(|_| "percent-decoded text is not UTF-8".into())
}

fn sanitize_namespace(raw: &str) -> String {
    let mut out = String::new();
    for ch in raw.chars() {
        let lower = ch.to_ascii_lowercase();
        if lower.is_ascii_alphanumeric() || lower == '_' {
            out.push(lower);
        } else {
            out.push('_');
        }
        if out.len() >= 24 {
            break;
        }
    }
    if out.is_empty() {
        "default".into()
    } else {
        out
    }
}

fn parse_postgres_url(url: &str) -> Result<PgConfig, String> {
    let rest = url
        .strip_prefix("postgresql://")
        .or_else(|| url.strip_prefix("postgres://"))
        .ok_or("DATABASE_URL must start with postgresql:// or postgres://")?;
    let (authority, path) = match rest.split_once('/') {
        Some((authority, path)) => (authority, path),
        None => (rest, ""),
    };
    let (userinfo, hostport) = match authority.rsplit_once('@') {
        Some((userinfo, hostport)) => (Some(userinfo), hostport),
        None => (None, authority),
    };
    let (user, password) = match userinfo {
        Some(info) => match info.split_once(':') {
            Some((user, password)) => (
                parse_percent_text(user)?,
                parse_percent_text(password)?,
            ),
            None => (parse_percent_text(info)?, String::new()),
        },
        None => (String::new(), String::new()),
    };
    let (host, port) = if let Some(rest) = hostport.strip_prefix('[') {
        let end = rest.find(']').ok_or("unterminated IPv6 host in DATABASE_URL")?;
        let host = rest[..end].to_string();
        let after = &rest[end + 1..];
        let port = match after.strip_prefix(':') {
            Some(port) => port.parse().map_err(|_| "invalid port in DATABASE_URL")?,
            None => 5432,
        };
        (host, port)
    } else {
        match hostport.rsplit_once(':') {
            Some((host, port)) => (
                host.to_string(),
                port.parse().map_err(|_| "invalid port in DATABASE_URL")?,
            ),
            None => (hostport.to_string(), 5432),
        }
    };
    let database_raw = path.split('?').next().unwrap_or(path);
    let database = if database_raw.is_empty() {
        parse_percent_text(&user)?
    } else {
        parse_percent_text(database_raw)?
    };
    let namespace = sanitize_namespace(
        &std::env::var("AXIOM_SERVICE_NAMESPACE").unwrap_or_else(|_| "default".into()),
    );
    Ok(PgConfig {
        host,
        port,
        user,
        password,
        database,
        namespace,
        pool: std::sync::Arc::new(std::sync::Mutex::new(Vec::new())),
    })
}

impl PgConfig {
    fn take_conn(&self) -> Result<PgConn, PgError> {
        if let Some(conn) = self
            .pool
            .lock()
            .unwrap_or_else(|error| error.into_inner())
            .pop()
        {
            return Ok(conn);
        }
        PgConn::connect(self)
    }

    fn put_conn(&self, conn: PgConn) {
        let mut pool = self
            .pool
            .lock()
            .unwrap_or_else(|error| error.into_inner());
        if pool.len() < 32 {
            pool.push(conn);
        }
    }
}

fn backend_from_env() -> Result<Backend, String> {
    let mode = std::env::var("AXIOM_SERVICE_BACKEND").unwrap_or_else(|_| "file".into());
    match mode.as_str() {
        "file" => {
            let path = PathBuf::from(
                std::env::var("AXIOM_SERVICE_DATA")
                    .unwrap_or_else(|_| "axiom-service-state.json".into()),
            );
            Ok(Backend::File(path))
        }
        "postgres" => {
            let url = std::env::var("DATABASE_URL")
                .map_err(|_| "AXIOM_SERVICE_BACKEND=postgres requires DATABASE_URL".to_string())?;
            let config = parse_postgres_url(&url)?;
            pg_ensure_schema(&config)?;
            Ok(Backend::Postgres(config))
        }
        other => Err(format!(
            "unsupported AXIOM_SERVICE_BACKEND {other} (expected file or postgres)"
        )),
    }
}

struct PgError {
    code: String,
    message: String,
    io: bool,
}

impl PgError {
    fn io(message: impl Into<String>) -> Self {
        Self {
            code: String::new(),
            message: message.into(),
            io: true,
        }
    }
    fn proto(message: impl Into<String>) -> Self {
        Self {
            code: String::new(),
            message: message.into(),
            io: false,
        }
    }
    fn retryable(&self) -> bool {
        self.io
            || matches!(
                self.code.as_str(),
                "23505" | "40001" | "40P01" | "55P03" | "57P01"
            )
    }
}

impl From<std::io::Error> for PgError {
    fn from(error: std::io::Error) -> Self {
        Self::io(format!("postgres I/O: {error}"))
    }
}

struct PgResult {
    rows: Vec<Vec<Option<String>>>,
    tag: String,
}

struct PgConn {
    stream: TcpStream,
}

fn sql_text(text: &str) -> String {
    format!("'{}'", text.replace('\'', "''"))
}

fn pg_table(pg: &PgConfig, suffix: &str) -> String {
    format!("axiom_{}_{}", pg.namespace, suffix)
}

impl PgConn {
    fn connect(pg: &PgConfig) -> Result<Self, PgError> {
        let address = format!("{}:{}", pg.host, pg.port);
        let resolved = address
            .to_socket_addrs()
            .map_err(|error| PgError::io(format!("cannot resolve postgres {address}: {error}")))?
            .next()
            .ok_or_else(|| PgError::io(format!("postgres {address} has no address")))?;
        let stream = TcpStream::connect_timeout(&resolved, Duration::from_secs(5))
            .map_err(|error| PgError::io(format!("cannot connect postgres {address}: {error}")))?;
        let _ = stream.set_nodelay(true);
        let _ = stream.set_read_timeout(Some(Duration::from_secs(15)));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(15)));
        let mut conn = Self { stream };
        conn.startup(pg)?;
        Ok(conn)
    }

    fn send(&mut self, tag: u8, payload: &[u8]) -> Result<(), PgError> {
        let len = (payload.len() + 4) as i32;
        self.stream.write_all(&[tag])?;
        self.stream.write_all(&len.to_be_bytes())?;
        self.stream.write_all(payload)?;
        self.stream.flush()?;
        Ok(())
    }

    fn recv(&mut self) -> Result<(u8, Vec<u8>), PgError> {
        let mut head = [0u8; 5];
        self.stream.read_exact(&mut head)?;
        let len = i32::from_be_bytes([head[1], head[2], head[3], head[4]]);
        if len < 4 {
            return Err(PgError::proto("invalid postgres message length"));
        }
        let mut payload = vec![0u8; (len - 4) as usize];
        self.stream.read_exact(&mut payload)?;
        Ok((head[0], payload))
    }

    fn startup(&mut self, pg: &PgConfig) -> Result<(), PgError> {
        let mut payload = Vec::new();
        payload.extend_from_slice(&196608u32.to_be_bytes());
        let fields = [
            ("user", pg.user.as_str()),
            ("database", pg.database.as_str()),
            ("client_encoding", "UTF8"),
            ("application_name", "axiom-service"),
        ];
        for (key, value) in fields {
            payload.extend_from_slice(key.as_bytes());
            payload.push(0);
            payload.extend_from_slice(value.as_bytes());
            payload.push(0);
        }
        payload.push(0);
        let len = (payload.len() + 4) as i32;
        self.stream.write_all(&len.to_be_bytes())?;
        self.stream.write_all(&payload)?;
        self.stream.flush()?;

        let mut scram: Option<ScramState> = None;
        loop {
            let (tag, payload) = self.recv()?;
            match tag {
                b'R' => {
                    if payload.len() < 4 {
                        return Err(PgError::proto("truncated authentication message"));
                    }
                    let code = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
                    match code {
                        0 => {}
                        3 => {
                            let mut out = pg.password.as_bytes().to_vec();
                            out.push(0);
                            self.send(b'p', &out)?;
                        }
                        10 => {
                            let mechanisms = &payload[4..];
                            let names: Vec<&str> = mechanisms
                                .split(|byte| *byte == 0)
                                .filter(|part| !part.is_empty())
                                .map(|part| std::str::from_utf8(part).unwrap_or(""))
                                .collect();
                            if !names.contains(&"SCRAM-SHA-256") {
                                return Err(PgError::proto(format!(
                                    "unsupported postgres SASL mechanisms: {names:?}"
                                )));
                            }
                            let state = ScramState::start();
                            let first = format!("n,,n=,r={}", state.client_nonce);
                            let mut out = Vec::new();
                            out.extend_from_slice(b"SCRAM-SHA-256\0");
                            out.extend_from_slice(&(first.len() as i32).to_be_bytes());
                            out.extend_from_slice(first.as_bytes());
                            self.send(b'p', &out)?;
                            scram = Some(state);
                        }
                        11 => {
                            let Some(state) = scram.as_mut() else {
                                return Err(PgError::proto("unexpected SASLContinue"));
                            };
                            let server_first =
                                String::from_utf8_lossy(&payload[4..]).into_owned();
                            let final_message =
                                state.continue_with(&pg.password, &server_first)?;
                            self.send(b'p', final_message.as_bytes())?;
                        }
                        12 => {
                            let server_final =
                                String::from_utf8_lossy(&payload[4..]).into_owned();
                            if let Some(state) = scram.as_ref() {
                                state.verify_server(&server_final)?;
                            }
                        }
                        other => {
                            return Err(PgError::proto(format!(
                                "unsupported postgres authentication method {other}"
                            )));
                        }
                    }
                }
                b'S' | b'K' | b'N' => {}
                b'Z' => return Ok(()),
                b'E' => return Err(parse_pg_error(&payload)),
                other => {
                    return Err(PgError::proto(format!(
                        "unexpected postgres message {:?} during startup",
                        other as char
                    )));
                }
            }
        }
    }

    fn query(&mut self, sql: &str) -> Result<PgResult, PgError> {
        let mut payload = sql.as_bytes().to_vec();
        payload.push(0);
        self.send(b'Q', &payload)?;
        let mut columns: Vec<String> = Vec::new();
        let mut rows: Vec<Vec<Option<String>>> = Vec::new();
        let mut tag = String::new();
        let mut error: Option<PgError> = None;
        loop {
            let (kind, payload) = self.recv()?;
            match kind {
                b'T' => {
                    if payload.len() < 2 {
                        return Err(PgError::proto("truncated RowDescription"));
                    }
                    let count = i16::from_be_bytes([payload[0], payload[1]]) as usize;
                    let mut pos = 2;
                    columns.clear();
                    for _ in 0..count {
                        let end = payload[pos..]
                            .iter()
                            .position(|byte| *byte == 0)
                            .ok_or_else(|| PgError::proto("unterminated column name"))?
                            + pos;
                        columns.push(String::from_utf8_lossy(&payload[pos..end]).into_owned());
                        pos = end + 1 + 18;
                        if pos > payload.len() {
                            return Err(PgError::proto("truncated column description"));
                        }
                    }
                }
                b'D' => {
                    if payload.len() < 2 {
                        return Err(PgError::proto("truncated DataRow"));
                    }
                    let count = i16::from_be_bytes([payload[0], payload[1]]) as usize;
                    let mut pos = 2;
                    let mut row = Vec::with_capacity(count);
                    for _ in 0..count {
                        if pos + 4 > payload.len() {
                            return Err(PgError::proto("truncated DataRow field"));
                        }
                        let len = i32::from_be_bytes([
                            payload[pos],
                            payload[pos + 1],
                            payload[pos + 2],
                            payload[pos + 3],
                        ]);
                        pos += 4;
                        if len < 0 {
                            row.push(None);
                        } else {
                            let end = pos + len as usize;
                            if end > payload.len() {
                                return Err(PgError::proto("truncated DataRow value"));
                            }
                            row.push(Some(
                                String::from_utf8_lossy(&payload[pos..end]).into_owned(),
                            ));
                            pos = end;
                        }
                    }
                    rows.push(row);
                }
                b'C' => {
                    tag = String::from_utf8_lossy(&payload)
                        .trim_end_matches('\0')
                        .to_string();
                }
                b'E' => {
                    error = Some(parse_pg_error(&payload));
                }
                b'Z' => break,
                b'N' | b'S' | b'A' | b'I' => {}
                b'1' | b'2' | b'3' | b't' | b'n' => {}
                other => {
                    return Err(PgError::proto(format!(
                        "unexpected postgres message {:?}",
                        other as char
                    )));
                }
            }
        }
        if let Some(error) = error {
            return Err(error);
        }
        Ok(PgResult { rows, tag })
    }

    fn rows_affected(result: &PgResult) -> u64 {
        result
            .tag
            .split_whitespace()
            .last()
            .and_then(|part| part.parse().ok())
            .unwrap_or(0)
    }
}

fn parse_pg_error(payload: &[u8]) -> PgError {
    let mut code = String::new();
    let mut message = String::new();
    let mut pos = 0;
    while pos < payload.len() && payload[pos] != 0 {
        let field = payload[pos];
        pos += 1;
        let end = payload[pos..]
            .iter()
            .position(|byte| *byte == 0)
            .map(|offset| pos + offset)
            .unwrap_or(payload.len());
        let text = String::from_utf8_lossy(&payload[pos..end]).into_owned();
        if field == b'C' {
            code = text;
        } else if field == b'M' {
            message = text;
        }
        pos = end + 1;
    }
    PgError {
        code,
        message,
        io: false,
    }
}

fn base64_encode(bytes: &[u8]) -> String {
    const TABLE: &[u8; 64] =
        b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    let mut i = 0;
    while i < bytes.len() {
        let b0 = bytes[i];
        let b1 = if i + 1 < bytes.len() { bytes[i + 1] } else { 0 };
        let b2 = if i + 2 < bytes.len() { bytes[i + 2] } else { 0 };
        out.push(TABLE[(b0 >> 2) as usize] as char);
        out.push(TABLE[(((b0 & 0x03) << 4) | (b1 >> 4)) as usize] as char);
        if i + 1 < bytes.len() {
            out.push(TABLE[(((b1 & 0x0f) << 2) | (b2 >> 6)) as usize] as char);
        } else {
            out.push('=');
        }
        if i + 2 < bytes.len() {
            out.push(TABLE[(b2 & 0x3f) as usize] as char);
        } else {
            out.push('=');
        }
        i += 3;
    }
    out
}

fn base64_decode(text: &str) -> Result<Vec<u8>, String> {
    let mut values = Vec::new();
    for ch in text.chars() {
        let value = match ch {
            'A'..='Z' => ch as u8 - b'A',
            'a'..='z' => ch as u8 - b'a' + 26,
            '0'..='9' => ch as u8 - b'0' + 52,
            '+' => 62,
            '/' => 63,
            '=' => 64,
            '\r' | '\n' | ' ' | '\t' => continue,
            _ => return Err("invalid base64 character".into()),
        };
        values.push(value);
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < values.len() {
        let v0 = values[i] as u32;
        let v1 = *values.get(i + 1).unwrap_or(&64) as u32;
        let v2 = *values.get(i + 2).unwrap_or(&64) as u32;
        let v3 = *values.get(i + 3).unwrap_or(&64) as u32;
        if v1 == 64 {
            break;
        }
        out.push(((v0 << 2) | (v1 >> 4)) as u8);
        if v2 != 64 {
            out.push((((v1 & 0x0f) << 4) | (v2 >> 2)) as u8);
            if v3 != 64 {
                out.push((((v2 & 0x03) << 6) | v3) as u8);
            }
        }
        i += 4;
    }
    Ok(out)
}

fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut message = data.to_vec();
    message.push(0x80);
    while message.len() % 64 != 56 {
        message.push(0);
    }
    message.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in message.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; 32] {
    let mut block = [0u8; 64];
    if key.len() > 64 {
        let digest = sha256(key);
        block[..32].copy_from_slice(&digest);
    } else {
        block[..key.len()].copy_from_slice(key);
    }
    let mut inner = Vec::with_capacity(64 + data.len());
    for byte in block {
        inner.push(byte ^ 0x36);
    }
    inner.extend_from_slice(data);
    let inner_hash = sha256(&inner);
    let mut outer = Vec::with_capacity(64 + 32);
    for byte in block {
        outer.push(byte ^ 0x5c);
    }
    outer.extend_from_slice(&inner_hash);
    sha256(&outer)
}

fn hmac_sha256_parts(key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut data = Vec::new();
    for part in parts {
        data.extend_from_slice(part);
    }
    hmac_sha256(key, &data)
}

fn pbkdf2_sha256(password: &[u8], salt: &[u8], iterations: u32, out: &mut [u8]) {
    let mut block_index = 1u32;
    for chunk in out.chunks_mut(32) {
        let mut salt_block = salt.to_vec();
        salt_block.extend_from_slice(&block_index.to_be_bytes());
        let mut u = hmac_sha256(password, &salt_block);
        let mut t = u;
        for _ in 1..iterations {
            u = hmac_sha256(password, &u);
            for i in 0..32 {
                t[i] ^= u[i];
            }
        }
        chunk.copy_from_slice(&t[..chunk.len()]);
        block_index += 1;
    }
}

fn pg_random_bytes(len: usize) -> Vec<u8> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static STATE: AtomicU64 = AtomicU64::new(0);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|duration| duration.as_nanos() as u64)
        .unwrap_or(0);
    let seed = nanos
        ^ ((std::process::id() as u64) << 32)
        ^ STATE.fetch_add(0x9e3779b97f4a7c15, Ordering::Relaxed);
    let mut state = if seed == 0 { 1 } else { seed };
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        out.push((state >> 24) as u8);
    }
    out
}

struct ScramState {
    client_nonce: String,
    client_first_bare: String,
    salted_password: Vec<u8>,
    auth_message: String,
}

impl ScramState {
    fn start() -> Self {
        let client_nonce = base64_encode(&pg_random_bytes(18));
        let client_first_bare = format!("n=,r={client_nonce}");
        Self {
            client_nonce,
            client_first_bare,
            salted_password: Vec::new(),
            auth_message: String::new(),
        }
    }

    fn continue_with(&mut self, password: &str, server_first: &str) -> Result<String, PgError> {
        let mut nonce = None;
        let mut salt = None;
        let mut iterations = None;
        for part in server_first.split(',') {
            if let Some(value) = part.strip_prefix("r=") {
                nonce = Some(value.to_string());
            } else if let Some(value) = part.strip_prefix("s=") {
                salt = Some(base64_decode(value).map_err(PgError::proto)?);
            } else if let Some(value) = part.strip_prefix("i=") {
                iterations = Some(
                    value
                        .parse::<u32>()
                        .map_err(|_| PgError::proto("invalid SCRAM iteration count"))?,
                );
            }
        }
        let server_nonce = nonce.ok_or_else(|| PgError::proto("SCRAM server nonce missing"))?;
        if !server_nonce.starts_with(&self.client_nonce) {
            return Err(PgError::proto("SCRAM server nonce does not extend client nonce"));
        }
        let salt = salt.ok_or_else(|| PgError::proto("SCRAM salt missing"))?;
        let iterations = iterations.ok_or_else(|| PgError::proto("SCRAM iterations missing"))?;
        let mut salted = [0u8; 32];
        pbkdf2_sha256(password.as_bytes(), &salt, iterations, &mut salted);
        let client_key = hmac_sha256(&salted, b"Client Key");
        let stored_key = sha256(&client_key);
        let client_final_without_proof = format!("c=biws,r={server_nonce}");
        let auth_message = format!(
            "{},{},{}",
            self.client_first_bare, server_first, client_final_without_proof
        );
        let client_signature = hmac_sha256(&stored_key, auth_message.as_bytes());
        let mut proof = [0u8; 32];
        for i in 0..32 {
            proof[i] = client_key[i] ^ client_signature[i];
        }
        self.salted_password = salted.to_vec();
        self.auth_message = auth_message;
        Ok(format!(
            "{},p={}",
            client_final_without_proof,
            base64_encode(&proof)
        ))
    }

    fn verify_server(&self, server_final: &str) -> Result<(), PgError> {
        let Some(verifier) = server_final
            .split(',')
            .find_map(|part| part.strip_prefix("v="))
        else {
            return Ok(());
        };
        let server_key = hmac_sha256(&self.salted_password, b"Server Key");
        let expected = hmac_sha256(&server_key, self.auth_message.as_bytes());
        let actual = base64_decode(verifier).map_err(PgError::proto)?;
        if actual.as_slice() != expected.as_slice() {
            return Err(PgError::proto("SCRAM server signature mismatch"));
        }
        Ok(())
    }
}

fn pg_ensure_schema(pg: &PgConfig) -> Result<(), String> {
    let wait_ms = std::env::var("AXIOM_PG_WAIT_MS")
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(45_000);
    let deadline = Instant::now() + Duration::from_millis(wait_ms);
    loop {
        match pg_try_ensure_schema(pg) {
            Ok(()) => return Ok(()),
            Err(error) => {
                if Instant::now() >= deadline {
                    return Err(format!("postgres is not ready: {}", error.message));
                }
                std::thread::sleep(Duration::from_millis(200));
            }
        }
    }
}

fn pg_try_ensure_schema(pg: &PgConfig) -> Result<(), PgError> {
    let mut conn = PgConn::connect(pg)?;
    let aggregates = pg_table(pg, "aggregates");
    let operations = pg_table(pg, "operations");
    let outbox = pg_table(pg, "outbox");
    let processed = pg_table(pg, "processed_effects");
    let counters = pg_table(pg, "counters");
    let statements = [
        format!(
            "CREATE TABLE IF NOT EXISTS {aggregates} (aggregate_key TEXT PRIMARY KEY, state_json TEXT NOT NULL)"
        ),
        format!(
            "CREATE TABLE IF NOT EXISTS {operations} (op_id TEXT PRIMARY KEY, aggregate_key TEXT NOT NULL, response_json TEXT NOT NULL)"
        ),
        format!(
            "CREATE TABLE IF NOT EXISTS {outbox} (effect_id TEXT PRIMARY KEY, aggregate_key TEXT NOT NULL, sequence BIGINT NOT NULL, effect_json TEXT NOT NULL, sent BOOLEAN NOT NULL DEFAULT FALSE)"
        ),
        format!(
            "CREATE INDEX IF NOT EXISTS {}_pending_idx ON {outbox} (sent, sequence)",
            pg_table(pg, "outbox")
        ),
        format!(
            "CREATE TABLE IF NOT EXISTS {processed} (effect_id TEXT PRIMARY KEY)"
        ),
        format!(
            "CREATE TABLE IF NOT EXISTS {counters} (name TEXT PRIMARY KEY, value BIGINT NOT NULL)"
        ),
        format!(
            "INSERT INTO {counters} (name, value) VALUES \
             ('next_effect', 0), ('applied', 0), ('replayed', 0), \
             ('effects_sent', 0), ('errors', 0), ('delivery_failures', 0), \
             ('consumer_deliveries', 0), ('consumer_duplicates', 0), \
             ('consumer_processed', 0) \
             ON CONFLICT (name) DO NOTHING"
        ),
    ];
    for sql in statements {
        conn.query(&sql)?;
    }
    Ok(())
}

fn pg_open(pg: &PgConfig) -> Result<PgConn, String> {
    pg.take_conn()
        .map_err(|error| format!("postgres: {}", error.message))
}

fn pg_with_conn<T>(
    pg: &PgConfig,
    operation: impl FnOnce(&mut PgConn) -> Result<T, PgError>,
) -> Result<T, String> {
    let mut conn = pg_open(pg)?;
    match operation(&mut conn) {
        Ok(value) => {
            pg.put_conn(conn);
            Ok(value)
        }
        Err(error) => Err(format!("postgres: {}", error.message)),
    }
}

fn pg_counter_update(conn: &mut PgConn, pg: &PgConfig, name: &str) -> Result<(), String> {
    let counters = pg_table(pg, "counters");
    conn.query(&format!(
        "UPDATE {counters} SET value = value + 1 WHERE name = {}",
        sql_text(name)
    ))
    .map_err(|error| format!("postgres: {}", error.message))?;
    Ok(())
}

fn pg_invoke_once(
    pg: &PgConfig,
    key: &str,
    key_json: &JVal,
    op_id: &str,
    event_json: &JVal,
) -> Result<(u16, JVal), PgError> {
    let aggregates = pg_table(pg, "aggregates");
    let operations = pg_table(pg, "operations");
    let outbox = pg_table(pg, "outbox");
    let counters = pg_table(pg, "counters");
    let mut conn = pg.take_conn()?;
    conn.query("BEGIN")?;
    let outcome = (|| -> Result<(u16, JVal), PgError> {
        conn.query(&format!(
            "SELECT pg_advisory_xact_lock(hashtext({})::bigint)",
            sql_text(key)
        ))?;
        let stored = conn.query(&format!(
            "SELECT aggregate_key, response_json FROM {operations} WHERE op_id = {}",
            sql_text(op_id)
        ))?;
        if let Some(row) = stored.rows.first() {
            let existing_key = row.first().and_then(|value| value.clone()).unwrap_or_default();
            if existing_key != key {
                return Ok((
                    409,
                    error_json("op_id was already used for another key"),
                ));
            }
            let response_text = row.get(1).and_then(|value| value.clone()).unwrap_or_default();
            let mut response = JParser::new(&response_text)
                .parse()
                .map_err(|error| PgError::proto(format!("invalid stored response: {error}")))?;
            response = with_field(response, "status", JVal::Str("replayed".into()));
            response = with_field(response, "replayed", JVal::Bool(true));
            conn.query(&format!(
                "UPDATE {counters} SET value = value + 1 WHERE name = 'replayed'"
            ))?;
            return Ok((200, response));
        }

        let state_row = conn.query(&format!(
            "SELECT state_json FROM {aggregates} WHERE aggregate_key = {}",
            sql_text(key)
        ))?;
        let prior_state = match state_row
            .rows
            .first()
            .and_then(|row| row.first())
            .and_then(|value| value.clone())
        {
            Some(text) => JParser::new(&text)
                .parse()
                .map_err(|error| PgError::proto(format!("invalid stored state: {error}")))?,
            None => JVal::Null,
        };
        let (new_state, effects) = match call_handler(&prior_state, event_json) {
            Ok(result) => result,
            Err(status) => {
                conn.query(&format!(
                    "UPDATE {counters} SET value = value + 1 WHERE name = 'errors'"
                ))?;
                let (code, message) = match status {
                    2 => (400, "event is outside its input domain"),
                    3 => (422, "handler precondition rejected the event"),
                    _ => (500, "native handler failed"),
                };
                return Ok((code, error_json(message)));
            }
        };

        let mut effect_ids = Vec::new();
        let mut reply: Option<JVal> = None;
        for effect in &effects {
            if let Some((name, payload)) = effect_variant(effect) {
                if name == "Reply" && payload.len() == 1 {
                    if let JVal::Str(text) = &payload[0] {
                        reply = Some(obj(vec![
                            ("status", JVal::Num("200".into())),
                            ("body", JVal::Str(text.clone())),
                        ]));
                        continue;
                    }
                }
                if name == "HttpReply" && payload.len() == 2 {
                    if let (JVal::Num(status), JVal::Str(text)) = (&payload[0], &payload[1]) {
                        reply = Some(obj(vec![
                            ("status", JVal::Num(status.clone())),
                            ("body", JVal::Str(text.clone())),
                        ]));
                        continue;
                    }
                }
            }
            let seq_result = conn.query(&format!(
                "UPDATE {counters} SET value = value + 1 WHERE name = 'next_effect' RETURNING value - 1"
            ))?;
            let seq = seq_result
                .rows
                .first()
                .and_then(|row| row.first())
                .and_then(|value| value.clone())
                .and_then(|text| text.parse::<i64>().ok())
                .ok_or_else(|| PgError::proto("next_effect counter is missing"))?;
            let effect_id = format!("effect-{SERVICE_NAME}-{}-{seq}", key);
            conn.query(&format!(
                "INSERT INTO {outbox} (effect_id, aggregate_key, sequence, effect_json, sent) \
                 VALUES ({}, {}, {seq}, {}, FALSE)",
                sql_text(&effect_id),
                sql_text(key),
                sql_text(&json_stringify(effect))
            ))?;
            effect_ids.push(JVal::Str(effect_id));
        }

        conn.query(&format!(
            "INSERT INTO {aggregates} (aggregate_key, state_json) VALUES ({}, {}) \
             ON CONFLICT (aggregate_key) DO UPDATE SET state_json = EXCLUDED.state_json",
            sql_text(key),
            sql_text(&json_stringify(&new_state))
        ))?;
        conn.query(&format!(
            "UPDATE {counters} SET value = value + 1 WHERE name = 'applied'"
        ))?;
        let mut fields = vec![
            ("status", JVal::Str("applied".into())),
            ("op_id", JVal::Str(op_id.to_string())),
            ("key", key_json.clone()),
            ("state", new_state),
            ("effects", JVal::Arr(effects)),
            ("effect_ids", JVal::Arr(effect_ids)),
            ("replayed", JVal::Bool(false)),
        ];
        if let Some(reply) = reply {
            fields.push(("reply", reply));
        }
        let response = obj(fields);
        conn.query(&format!(
            "INSERT INTO {operations} (op_id, aggregate_key, response_json) \
             VALUES ({}, {}, {})",
            sql_text(op_id),
            sql_text(key),
            sql_text(&json_stringify(&response))
        ))?;
        Ok((200, response))
    })();

    match outcome {
        Ok(response) => {
            conn.query("COMMIT")?;
            pg.put_conn(conn);
            Ok(response)
        }
        Err(error) => {
            let _ = conn.query("ROLLBACK");
            Err(error)
        }
    }
}

fn pg_api_invoke(pg: &PgConfig, body: &JVal) -> (u16, JVal) {
    let Some(key_json) = jget(body, "key") else {
        return (400, error_json("request is missing key"));
    };
    let Some(event_json) = jget(body, "event") else {
        return (400, error_json("request is missing event"));
    };
    if let Err(error) = validate_json(KEY_DESC, key_json) {
        return (400, error_json(format!("invalid key: {error}")));
    }
    let key = match canonical_key(key_json) {
        Ok(key) => key,
        Err(error) => return (400, error_json(error)),
    };
    if let Err(error) = validate_json(EVENT_DESC, event_json) {
        if let Ok(mut conn) = pg.take_conn() {
            if pg_counter_update(&mut conn, pg, "errors").is_ok() {
                pg.put_conn(conn);
            }
        }
        return (400, error_json(format!("invalid event: {error}")));
    }
    let op_id = match jget(body, "op_id") {
        None | Some(JVal::Null) => format!("auto-{}", now_suffix()),
        Some(JVal::Str(text)) if !text.is_empty() && text.len() <= 256 => text.clone(),
        _ => return (400, error_json("op_id must be a non-empty string up to 256 bytes")),
    };
    for attempt in 0..24 {
        match pg_invoke_once(pg, &key, key_json, &op_id, event_json) {
            Ok(response) => return response,
            Err(error) if error.retryable() => {
                if attempt > 0 {
                    std::thread::sleep(Duration::from_millis(5));
                }
            }
            Err(error) => return (500, error_json(format!("postgres: {}", error.message))),
        }
    }
    (503, error_json("too_many_concurrent_retries"))
}

fn pg_note_consumer(pg: &PgConfig, replayed: bool) -> Result<(), String> {
    let counters = pg_table(pg, "counters");
    let mut conn = pg_open(pg)?;
    let processed_delta = if replayed { 0 } else { 1 };
    let duplicate_delta = if replayed { 1 } else { 0 };
    conn.query(&format!(
        "UPDATE {counters} SET value = value + 1 WHERE name = 'consumer_deliveries'"
    ))
    .map_err(|error| format!("postgres: {}", error.message))?;
    conn.query(&format!(
        "UPDATE {counters} SET value = value + {processed_delta} WHERE name = 'consumer_processed'"
    ))
    .map_err(|error| format!("postgres: {}", error.message))?;
    if duplicate_delta > 0 {
        conn.query(&format!(
            "UPDATE {counters} SET value = value + 1 WHERE name = 'consumer_duplicates'"
        ))
        .map_err(|error| format!("postgres: {}", error.message))?;
    }
    pg.put_conn(conn);
    Ok(())
}

fn pg_read_state(pg: &PgConfig, key: &str, key_json: JVal) -> Result<JVal, String> {
    let aggregates = pg_table(pg, "aggregates");
    let mut conn = pg_open(pg)?;
    let result = conn
        .query(&format!(
            "SELECT state_json FROM {aggregates} WHERE aggregate_key = {}",
            sql_text(key)
        ))
        .map_err(|error| format!("postgres: {}", error.message))?;
    let state = match result
        .rows
        .first()
        .and_then(|row| row.first())
        .and_then(|value| value.clone())
    {
        Some(text) => JParser::new(&text)
            .parse()
            .map_err(|error| format!("invalid stored state: {error}"))?,
        None => JVal::Null,
    };
    pg.put_conn(conn);
    Ok(obj(vec![("key", key_json), ("state", state)]))
}

fn pg_read_events(pg: &PgConfig, pending_only: bool) -> Result<JVal, String> {
    let outbox = pg_table(pg, "outbox");
    let mut conn = pg_open(pg)?;
    let filter = if pending_only {
        " WHERE sent = FALSE"
    } else {
        ""
    };
    let result = conn
        .query(&format!(
            "SELECT effect_id, aggregate_key, sequence, effect_json, sent FROM {outbox}{filter} ORDER BY sequence"
        ))
        .map_err(|error| format!("postgres: {}", error.message))?;
    let mut entries = Vec::new();
    for row in result.rows {
        let id = row.first().and_then(|value| value.clone()).unwrap_or_default();
        let key = row.get(1).and_then(|value| value.clone()).unwrap_or_default();
        let seq: u64 = row
            .get(2)
            .and_then(|value| value.clone())
            .and_then(|text| text.parse().ok())
            .unwrap_or(0);
        let effect_text = row.get(3).and_then(|value| value.clone()).unwrap_or_default();
        let effect = JParser::new(&effect_text)
            .parse()
            .map_err(|error| format!("invalid stored effect: {error}"))?;
        let sent = row.get(4).and_then(|value| value.clone()).as_deref() == Some("t");
        entries.push(obj(vec![
            ("id", JVal::Str(id)),
            ("key", JVal::Str(key)),
            ("sequence", JVal::Num(seq.to_string())),
            ("effect", effect),
            ("sent", JVal::Bool(sent)),
        ]));
    }
    pg.put_conn(conn);
    Ok(obj(vec![("events", JVal::Arr(entries))]))
}

fn pg_read_stats(pg: &PgConfig) -> Result<JVal, String> {
    let aggregates = pg_table(pg, "aggregates");
    let operations = pg_table(pg, "operations");
    let outbox = pg_table(pg, "outbox");
    let processed = pg_table(pg, "processed_effects");
    let counters = pg_table(pg, "counters");
    let mut conn = pg_open(pg)?;
    let counts = conn
        .query(&format!(
            "SELECT \
             (SELECT count(*) FROM {aggregates}), \
             (SELECT count(*) FROM {operations}), \
             (SELECT count(*) FROM {outbox}), \
             (SELECT count(*) FROM {outbox} WHERE sent = FALSE), \
             (SELECT count(*) FROM {outbox} WHERE sent = TRUE), \
             (SELECT count(*) FROM {processed})"
        ))
        .map_err(|error| format!("postgres: {}", error.message))?;
    let row = counts
        .rows
        .first()
        .ok_or("postgres stats query returned no row")?;
    let value_at = |index: usize| -> u64 {
        row.get(index)
            .and_then(|value| value.clone())
            .and_then(|text| text.parse().ok())
            .unwrap_or(0)
    };
    let counters_result = conn
        .query(&format!("SELECT name, value FROM {counters}"))
        .map_err(|error| format!("postgres: {}", error.message))?;
    let mut values: BTreeMap<String, u64> = BTreeMap::new();
    for counter in counters_result.rows {
        let name = counter
            .first()
            .and_then(|value| value.clone())
            .unwrap_or_default();
        let value = counter
            .get(1)
            .and_then(|value| value.clone())
            .and_then(|text| text.parse().ok())
            .unwrap_or(0);
        values.insert(name, value);
    }
    let counter = |name: &str| values.get(name).copied().unwrap_or(0);
    let (live, peak_live, allocations, resets) = service_arena_stats();
    pg.put_conn(conn);
    Ok(obj(vec![
        ("service", JVal::Str(SERVICE_NAME.into())),
        ("handler", JVal::Str(SERVICE_HANDLER.into())),
        ("aggregates", JVal::Num(value_at(0).to_string())),
        ("operations", JVal::Num(value_at(1).to_string())),
        ("effects_total", JVal::Num(value_at(2).to_string())),
        ("effects_pending", JVal::Num(value_at(3).to_string())),
        ("effects_sent", JVal::Num(value_at(4).to_string())),
        ("applied", JVal::Num(counter("applied").to_string())),
        ("replayed", JVal::Num(counter("replayed").to_string())),
        ("effects_delivered", JVal::Num(counter("effects_sent").to_string())),
        ("errors", JVal::Num(counter("errors").to_string())),
        (
            "effect_delivery_failures",
            JVal::Num(counter("delivery_failures").to_string()),
        ),
        ("processed_effects", JVal::Num(value_at(5).to_string())),
        (
            "consumer_deliveries",
            JVal::Num(counter("consumer_deliveries").to_string()),
        ),
        (
            "consumer_duplicates",
            JVal::Num(counter("consumer_duplicates").to_string()),
        ),
        (
            "consumer_processed",
            JVal::Num(counter("consumer_processed").to_string()),
        ),
        ("arena_live", JVal::Num(live.to_string())),
        ("arena_peak_live", JVal::Num(peak_live.to_string())),
        ("arena_allocations", JVal::Num(allocations.to_string())),
        ("arena_resets", JVal::Num(resets.to_string())),
    ]))
}

fn pg_publish_once(pg: &PgConfig, sink: &str) -> Result<usize, String> {
    let outbox = pg_table(pg, "outbox");
    let counters = pg_table(pg, "counters");
    let mut conn = pg_open(pg)?;
    let mut delivered = 0;
    loop {
        let pending = conn
            .query(&format!(
                "SELECT effect_id, aggregate_key, sequence, effect_json FROM {outbox} WHERE sent = FALSE ORDER BY sequence LIMIT 1"
            ))
            .map_err(|error| format!("postgres: {}", error.message))?;
        let Some(row) = pending.rows.first() else {
            break;
        };
        let id = row.first().and_then(|value| value.clone()).unwrap_or_default();
        let key = row.get(1).and_then(|value| value.clone()).unwrap_or_default();
        let seq: u64 = row
            .get(2)
            .and_then(|value| value.clone())
            .and_then(|text| text.parse().ok())
            .unwrap_or(0);
        let effect_text = row.get(3).and_then(|value| value.clone()).unwrap_or_default();
        let effect = JParser::new(&effect_text)
            .parse()
            .map_err(|error| format!("invalid stored effect: {error}"))?;
        let payload = obj(vec![
            ("effect_id", JVal::Str(id.clone())),
            ("key", JVal::Str(key.clone())),
            ("sequence", JVal::Num(seq.to_string())),
            ("effect", effect),
        ]);
        if let Err(error) = deliver_payload(sink, &payload) {
            let _ = conn.query(&format!(
                "UPDATE {counters} SET value = value + 1 WHERE name = 'delivery_failures'"
            ));
            return Err(error);
        }
        let updated = conn
            .query(&format!(
                "UPDATE {outbox} SET sent = TRUE WHERE effect_id = {} AND sent = FALSE",
                sql_text(&id)
            ))
            .map_err(|error| format!("postgres: {}", error.message))?;
        if PgConn::rows_affected(&updated) > 0 {
            conn.query(&format!(
                "UPDATE {counters} SET value = value + 1 WHERE name = 'effects_sent'"
            ))
            .map_err(|error| format!("postgres: {}", error.message))?;
            eprintln!("publisher: delivered {} key={}", id, key);
            delivered += 1;
        }
    }
    pg.put_conn(conn);
    Ok(delivered)
}
