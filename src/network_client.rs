// Minimal HTTP/1.1 client shared by the native runtime and the test evaluator.
use std::io::{Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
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
    if host.contains(['\r', '\n']) || path.contains(['\r', '\n']) {
        return Err(protocol("URL contains a control character"));
    }
    Ok((host, port, if path.is_empty() { "/".into() } else { path }))
}

fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn header_content_length(header_bytes: &[u8]) -> Result<Option<usize>, NetError> {
    let text = std::str::from_utf8(header_bytes).map_err(|_| protocol("response headers are not UTF-8"))?;
    let mut lines = text.split("\r\n");
    let _status = lines
        .next()
        .ok_or_else(|| protocol("empty response status line"))?;
    let mut length = None;
    for line in lines {
        if line.is_empty() {
            continue;
        }
        let (name, value) = line
            .split_once(':')
            .ok_or_else(|| protocol("malformed response header"))?;
        if name.trim().eq_ignore_ascii_case("content-length") {
            let parsed = value
                .trim()
                .parse::<usize>()
                .map_err(|_| protocol("invalid Content-Length header"))?;
            length = Some(parsed);
        }
    }
    Ok(length)
}

pub fn request(
    method: &str,
    url: &str,
    headers: &[(String, String)],
    body: &str,
    timeout_ms: u64,
    limits: &NetLimits,
) -> Result<NetResponse, NetError> {
    if method.is_empty() || method.contains(['\r', '\n', ' ']) {
        return Err(protocol("invalid request method"));
    }
    for (name, value) in headers {
        if name.is_empty() || name.contains(['\r', '\n', ':']) || value.contains(['\r', '\n']) {
            return Err(protocol("invalid request header"));
        }
    }
    if timeout_ms == 0 {
        return Err(protocol("timeout_ms must be positive"));
    }
    let deadline = Instant::now()
        .checked_add(Duration::from_millis(timeout_ms))
        .ok_or_else(|| protocol("timeout_ms is too large"))?;
    let (host, port, path) = parse_url(url)?;
    let addresses = (host.as_str(), port)
        .to_socket_addrs()
        .map_err(|_| NetError::Unavailable)?;
    let mut last_error = None;
    let mut stream = None;
    for address in addresses {
        let wait = remaining(deadline)?;
        match TcpStream::connect_timeout(&address, wait) {
            Ok(connected) => {
                stream = Some(connected);
                break;
            }
            Err(error) => last_error = Some(map_io(&error)),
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
    loop {
        if let Some(header_end) = find_bytes(&raw, b"\r\n\r\n") {
            if header_end > header_cap {
                return Err(NetError::LimitExceeded);
            }
            let header_bytes = &raw[..header_end];
            let content_length = header_content_length(header_bytes)?;
            let body_start = header_end + 4;
            if let Some(expected) = content_length {
                if expected > limits.max_response_bytes {
                    return Err(NetError::LimitExceeded);
                }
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
    let content_length = header_content_length(&raw[..header_end])?;
    let header_text = std::str::from_utf8(&raw[..header_end])
        .map_err(|_| protocol("response headers are not UTF-8"))?;
    let mut lines = header_text.split("\r\n");
    let status_line = lines
        .next()
        .ok_or_else(|| protocol("empty response status line"))?;
    let mut parts = status_line.split_whitespace();
    let version = parts
        .next()
        .ok_or_else(|| protocol("malformed response status line"))?;
    if !version.starts_with("HTTP/") {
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
    let mut parsed_headers = Vec::new();
    for line in lines {
        if line.is_empty() {
            continue;
        }
        let (name, value) = line
            .split_once(':')
            .ok_or_else(|| protocol("malformed response header"))?;
        if parsed_headers.len() >= limits.max_headers {
            return Err(NetError::LimitExceeded);
        }
        parsed_headers.push((name.trim().to_string(), value.trim().to_string()));
    }
    let body_start = header_end + 4;
    let body_bytes = &raw[body_start..];
    if let Some(expected) = content_length
        && body_bytes.len() < expected
    {
        return Err(NetError::Unavailable);
    }
    if body_bytes.len() > limits.max_response_bytes {
        return Err(NetError::LimitExceeded);
    }
    let body = String::from_utf8(body_bytes.to_vec())
        .map_err(|_| protocol("response body is not valid UTF-8"))?;
    Ok(NetResponse {
        status,
        headers: parsed_headers,
        body,
    })
}
