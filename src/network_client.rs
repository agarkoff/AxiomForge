// Minimal HTTP/1.1 client shared by the native runtime and the test evaluator.
use std::collections::HashMap;
use std::io::{Read, Write};
use std::net::{IpAddr, SocketAddr, TcpStream, ToSocketAddrs};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NetError {
    Timeout,
    Unavailable,
    Protocol(String),
    LimitExceeded,
}

#[derive(Clone, Debug)]
pub struct NetResponse {
    pub status: i64,
    pub headers: Vec<(String, String)>,
    pub body: String,
}

#[derive(Clone, Copy, Debug)]
pub struct NetLimits {
    pub max_response_bytes: usize,
    pub max_headers: usize,
}

impl NetLimits {
    pub fn defaults() -> Self {
        Self {
            max_response_bytes: 1_048_576,
            max_headers: 100,
        }
    }
}

pub fn env_limits() -> NetLimits {
    let mut limits = NetLimits::defaults();
    if let Ok(value) = std::env::var("AXIOM_NETWORK_MAX_RESPONSE_BYTES")
        && let Ok(parsed) = value.trim().parse::<usize>()
    {
        limits.max_response_bytes = parsed;
    }
    if let Ok(value) = std::env::var("AXIOM_NETWORK_MAX_HEADERS")
        && let Ok(parsed) = value.trim().parse::<usize>()
    {
        limits.max_headers = parsed;
    }
    limits
}

fn protocol(message: impl Into<String>) -> NetError {
    NetError::Protocol(message.into())
}

fn remaining(deadline: Instant) -> Result<Duration, NetError> {
    let now = Instant::now();
    if now >= deadline {
        return Err(NetError::Timeout);
    }
    Ok(deadline - now)
}

fn map_io(error: &std::io::Error) -> NetError {
    match error.kind() {
        std::io::ErrorKind::TimedOut | std::io::ErrorKind::WouldBlock => NetError::Timeout,
        _ => NetError::Unavailable,
    }
}

fn parse_url(url: &str) -> Result<(String, u16, String), NetError> {
    if url.bytes().any(|byte| byte <= 0x20 || byte == 0x7f) {
        return Err(protocol("URL contains whitespace or control characters"));
    }
    let rest = url
        .strip_prefix("http://")
        .ok_or_else(|| protocol("unsupported URL scheme (expected http://)"))?;
    let (authority, path) = match rest.find('/') {
        Some(index) => (&rest[..index], rest[index..].to_string()),
        None => (rest, "/".to_string()),
    };
    if authority.is_empty() {
        return Err(protocol("URL host is empty"));
    }
    if authority.contains('@') {
        return Err(protocol("URL userinfo is not supported"));
    }
    let (host, port) = if let Some(after_bracket) = authority.strip_prefix('[') {
        let end = after_bracket
            .find(']')
            .ok_or_else(|| protocol("malformed IPv6 URL host"))?;
        let host = &after_bracket[..end];
        let tail = &after_bracket[end + 1..];
        let port = if tail.is_empty() {
            80
        } else if let Some(raw) = tail.strip_prefix(':') {
            raw.parse::<u16>()
                .map_err(|_| protocol("invalid URL port"))?
        } else {
            return Err(protocol("malformed IPv6 URL host"));
        };
        (host.to_string(), port)
    } else if let Some((host, raw)) = authority.rsplit_once(':') {
        let port = raw
            .parse::<u16>()
            .map_err(|_| protocol("invalid URL port"))?;
        (host.to_string(), port)
    } else {
        (authority.to_string(), 80)
    };
    if host.is_empty() {
        return Err(protocol("URL host is empty"));
    }
    Ok((host, port, if path.is_empty() { "/".into() } else { path }))
}

fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn is_token(byte: u8) -> bool {
    matches!(
        byte,
        b'!' | b'#' | b'$' | b'%' | b'&' | b'\'' | b'*' | b'+' | b'-' | b'.' | b'^' | b'_'
            | b'`' | b'|' | b'~' | b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z'
    )
}

fn valid_token(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(is_token)
}

fn valid_header_value(text: &str) -> bool {
    text.bytes()
        .all(|byte| byte == b'\t' || (byte >= 0x20 && byte != 0x7f))
}

// Headers that the client emits itself from the URL, method and body. A caller
// supplied value would duplicate (or override) the framing of the request, so
// it is rejected instead of producing an ambiguous message on the wire.
fn managed_request_header(name: &str) -> bool {
    matches!(
        name,
        "host" | "content-length" | "connection" | "transfer-encoding" | "trailer" | "upgrade"
    )
}

// Resolver threads can outlive a timed-out lookup (the OS call has no timeout),
// so cap how many may be in flight at once and share one lookup per host.
const MAX_DNS_THREADS: usize = 8;

type DnsOutcome = Result<Vec<SocketAddr>, String>;

struct DnsSlot {
    outcome: Mutex<Option<DnsOutcome>>,
    ready: Condvar,
}

struct DnsState {
    cache: HashMap<(String, u16), Vec<SocketAddr>>,
    inflight: HashMap<(String, u16), Arc<DnsSlot>>,
    active_threads: usize,
}

fn dns_state() -> &'static Mutex<DnsState> {
    static STATE: OnceLock<Mutex<DnsState>> = OnceLock::new();
    STATE.get_or_init(|| {
        Mutex::new(DnsState {
            cache: HashMap::new(),
            inflight: HashMap::new(),
            active_threads: 0,
        })
    })
}

fn lock_unpoisoned<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn resolve_with_deadline(
    host: &str,
    port: u16,
    deadline: Instant,
) -> Result<Vec<SocketAddr>, NetError> {
    if let Ok(ip) = host.parse::<IpAddr>() {
        return Ok(vec![SocketAddr::new(ip, port)]);
    }
    remaining(deadline)?;
    let key = (host.to_ascii_lowercase(), port);
    let (slot, is_owner) = {
        let mut state = lock_unpoisoned(dns_state());
        if let Some(addresses) = state.cache.get(&key) {
            return Ok(addresses.clone());
        }
        if let Some(slot) = state.inflight.get(&key) {
            (Arc::clone(slot), false)
        } else {
            if state.active_threads >= MAX_DNS_THREADS {
                return Err(NetError::Unavailable);
            }
            let slot = Arc::new(DnsSlot {
                outcome: Mutex::new(None),
                ready: Condvar::new(),
            });
            state.inflight.insert(key.clone(), Arc::clone(&slot));
            state.active_threads += 1;
            (slot, true)
        }
    };
    if is_owner {
        let target = host.to_string();
        let thread_key = key.clone();
        let thread_slot = Arc::clone(&slot);
        let spawned = std::thread::Builder::new()
            .name("axiom-dns".into())
            .spawn(move || {
                let outcome: DnsOutcome = match (target.as_str(), port).to_socket_addrs() {
                    Ok(addresses) => {
                        let addresses = addresses.collect::<Vec<_>>();
                        if addresses.is_empty() {
                            Err("host resolved to no addresses".into())
                        } else {
                            Ok(addresses)
                        }
                    }
                    Err(error) => Err(error.to_string()),
                };
                {
                    let mut state = lock_unpoisoned(dns_state());
                    if let Ok(addresses) = &outcome {
                        state.cache.insert(thread_key.clone(), addresses.clone());
                    }
                    state.inflight.remove(&thread_key);
                    state.active_threads = state.active_threads.saturating_sub(1);
                }
                *lock_unpoisoned(&thread_slot.outcome) = Some(outcome);
                thread_slot.ready.notify_all();
            });
        if spawned.is_err() {
            let mut state = lock_unpoisoned(dns_state());
            state.inflight.remove(&key);
            state.active_threads = state.active_threads.saturating_sub(1);
            *lock_unpoisoned(&slot.outcome) = Some(Err("cannot start resolver thread".into()));
            slot.ready.notify_all();
        }
    }
    let finish = |outcome: DnsOutcome| match outcome {
        Ok(addresses) if !addresses.is_empty() => Ok(addresses),
        _ => Err(NetError::Unavailable),
    };
    let mut outcome = lock_unpoisoned(&slot.outcome);
    loop {
        if let Some(done) = outcome.clone() {
            return finish(done);
        }
        let wait = remaining(deadline)?;
        let (guard, timed) = slot
            .ready
            .wait_timeout(outcome, wait)
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        outcome = guard;
        if timed.timed_out() {
            // A result may have arrived while the wait timed out.
            if let Some(done) = outcome.clone() {
                return finish(done);
            }
            return Err(NetError::Timeout);
        }
    }
}

struct ResponseHead {
    status: i64,
    headers: Vec<(String, String)>,
    content_length: Option<usize>,
}

fn parse_response_head(header_bytes: &[u8], limits: &NetLimits) -> Result<ResponseHead, NetError> {
    let text = std::str::from_utf8(header_bytes)
        .map_err(|_| protocol("response headers are not UTF-8"))?;
    let mut lines = text.split("\r\n");
    let status_line = lines
        .next()
        .ok_or_else(|| protocol("empty response status line"))?;
    let mut parts = status_line.split_whitespace();
    let version = parts
        .next()
        .ok_or_else(|| protocol("malformed response status line"))?;
    if version != "HTTP/1.0" && version != "HTTP/1.1" {
        return Err(protocol("malformed response status line"));
    }
    let status = parts
        .next()
        .ok_or_else(|| protocol("missing response status"))?
        .parse::<i64>()
        .map_err(|_| protocol("invalid response status"))?;
    if !(100..=599).contains(&status) {
        return Err(protocol("response status out of range"));
    }
    let mut headers = Vec::new();
    let mut content_length: Option<usize> = None;
    for line in lines {
        if line.is_empty() {
            continue;
        }
        if line.starts_with(' ') || line.starts_with('\t') {
            return Err(protocol("folded response headers are not supported"));
        }
        let (name, value) = line
            .split_once(':')
            .ok_or_else(|| protocol("malformed response header"))?;
        let name = name.trim();
        if !valid_token(name) {
            return Err(protocol("invalid response header name"));
        }
        let value = value.trim();
        if !valid_header_value(value) {
            return Err(protocol("invalid response header value"));
        }
        if headers.len() >= limits.max_headers {
            return Err(NetError::LimitExceeded);
        }
        let lower = name.to_ascii_lowercase();
        if lower == "transfer-encoding" {
            return Err(protocol(
                "response Transfer-Encoding is not supported (chunked responses are rejected)",
            ));
        }
        if lower == "content-length" {
            if content_length.is_some() {
                return Err(protocol("duplicate Content-Length header"));
            }
            if value.is_empty()
                || value.len() > 18
                || !value.bytes().all(|byte| byte.is_ascii_digit())
            {
                return Err(protocol("invalid Content-Length header"));
            }
            let parsed = value
                .parse::<usize>()
                .map_err(|_| protocol("invalid Content-Length header"))?;
            if parsed > limits.max_response_bytes {
                return Err(NetError::LimitExceeded);
            }
            content_length = Some(parsed);
        }
        headers.push((name.to_string(), value.to_string()));
    }
    Ok(ResponseHead {
        status,
        headers,
        content_length,
    })
}

pub fn request(
    method: &str,
    url: &str,
    headers: &[(String, String)],
    body: &str,
    timeout_ms: u64,
    limits: &NetLimits,
) -> Result<NetResponse, NetError> {
    if !valid_token(method) {
        return Err(protocol("invalid request method"));
    }
    for (name, value) in headers {
        if !valid_token(name) {
            return Err(protocol("invalid request header name"));
        }
        if managed_request_header(&name.to_ascii_lowercase()) {
            return Err(protocol(format!(
                "request header {name} is managed by the HTTP client"
            )));
        }
        if !valid_header_value(value) {
            return Err(protocol("invalid request header value"));
        }
    }
    if timeout_ms == 0 {
        return Err(protocol("timeout_ms must be positive"));
    }
    let deadline = Instant::now()
        .checked_add(Duration::from_millis(timeout_ms))
        .ok_or_else(|| protocol("timeout_ms is too large"))?;
    let (host, port, path) = parse_url(url)?;
    let addresses = resolve_with_deadline(&host, port, deadline)?;
    // Try every resolved address in parallel (like Happy Eyeballs): on Windows a
    // refused IPv6 loopback connect can stall for seconds, which would otherwise
    // consume the whole timeout before the IPv4 attempt starts.
    let (tx, rx) = mpsc::channel();
    for address in &addresses {
        let wait = remaining(deadline)?;
        let tx = tx.clone();
        let address = *address;
        std::thread::Builder::new()
            .name("axiom-connect".into())
            .spawn(move || {
                let _ = tx.send(TcpStream::connect_timeout(&address, wait));
            })
            .map_err(|_| NetError::Unavailable)?;
    }
    drop(tx);
    let mut pending = addresses.len();
    let mut last_error = None;
    let mut stream = None;
    while pending > 0 {
        let wait = remaining(deadline)?;
        match rx.recv_timeout(wait) {
            Ok(Ok(connected)) => {
                stream = Some(connected);
                break;
            }
            Ok(Err(error)) => {
                last_error = Some(map_io(&error));
                pending -= 1;
            }
            Err(RecvTimeoutError::Timeout) => return Err(NetError::Timeout),
            Err(RecvTimeoutError::Disconnected) => break,
        }
    }
    let Some(mut stream) = stream else {
        return Err(last_error.unwrap_or(NetError::Unavailable));
    };

    let mut request = format!("{method} {path} HTTP/1.1\r\nHost: {host}");
    if port != 80 {
        request.push_str(&format!(":{port}"));
    }
    request.push_str("\r\nConnection: close\r\n");
    if !body.is_empty() {
        request.push_str(&format!("Content-Length: {}\r\n", body.len()));
    }
    for (name, value) in headers {
        request.push_str(name);
        request.push_str(": ");
        request.push_str(value);
        request.push_str("\r\n");
    }
    request.push_str("\r\n");
    request.push_str(body);

    let wait = remaining(deadline)?;
    stream
        .set_write_timeout(Some(wait))
        .map_err(|_| NetError::Unavailable)?;
    stream
        .write_all(request.as_bytes())
        .map_err(|error| map_io(&error))?;

    let header_cap = 65_536usize;
    let hard_cap = limits
        .max_response_bytes
        .saturating_add(header_cap)
        .saturating_add(4);
    let mut raw = Vec::new();
    let mut chunk = [0u8; 4096];
    let mut head: Option<ResponseHead> = None;
    let mut interim_responses = 0usize;
    loop {
        if let Some(header_end) = find_bytes(&raw, b"\r\n\r\n") {
            if header_end > header_cap {
                return Err(NetError::LimitExceeded);
            }
            if head.is_none() {
                let parsed = parse_response_head(&raw[..header_end], limits)?;
                if (100..=199).contains(&parsed.status) {
                    // Interim responses (100 Continue, 103 Early Hints, ...) are
                    // dropped and the final response is read next.
                    if parsed.status == 101 {
                        return Err(protocol(
                            "101 Switching Protocols is not supported",
                        ));
                    }
                    interim_responses += 1;
                    if interim_responses > 16 {
                        return Err(protocol("too many interim responses"));
                    }
                    raw.drain(..header_end + 4);
                    continue;
                }
                head = Some(parsed);
            }
            let body_start = header_end + 4;
            if let Some(expected) = head.as_ref().and_then(|head| head.content_length) {
                if raw.len() >= body_start + expected {
                    break;
                }
            }
        }
        let wait = remaining(deadline)?;
        stream
            .set_read_timeout(Some(wait))
            .map_err(|_| NetError::Unavailable)?;
        match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(count) => {
                raw.extend_from_slice(&chunk[..count]);
                if raw.len() > hard_cap {
                    return Err(NetError::LimitExceeded);
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(map_io(&error)),
        }
    }

    let header_end = find_bytes(&raw, b"\r\n\r\n").ok_or(NetError::Unavailable)?;
    if header_end > header_cap {
        return Err(NetError::LimitExceeded);
    }
    let head = head.ok_or(NetError::Unavailable)?;
    let body_start = header_end + 4;
    let body_bytes = match head.content_length {
        Some(expected) => {
            let available = &raw[body_start..];
            if available.len() < expected {
                return Err(NetError::Unavailable);
            }
            &available[..expected]
        }
        None => &raw[body_start..],
    };
    if body_bytes.len() > limits.max_response_bytes {
        return Err(NetError::LimitExceeded);
    }
    let body = String::from_utf8(body_bytes.to_vec())
        .map_err(|_| protocol("response body is not valid UTF-8"))?;
    Ok(NetResponse {
        status: head.status,
        headers: head.headers,
        body,
    })
}
