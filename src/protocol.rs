//! Pure protocol codecs shared by the `axiom test` interpreter and the native
//! runtime. This file is compiled as `protocol_codec` in the compiler and
//! embedded verbatim into every generated runtime wrapper, so it must only
//! depend on `std` and must not use crate-internal items.

use std::collections::BTreeMap;

pub const MAX_JSON_DEPTH: usize = 512;
pub const MAX_DECIMAL_LEN: usize = 4096;
const MAX_HTTP_HEAD_BYTES: usize = 1 << 20;

/// Normalizes a JSON number token into the canonical decimal form used by
/// `Json::Decimal`: plain decimal notation with a fractional part, no leading
/// zeros, no trailing zeros in the fraction (except one digit for integers),
/// and no negative zero. `-0.0` and `1.50` normalize to `0.0` and `1.5`;
/// `1e3` normalizes to `1000.0`.
pub fn normalize_json_decimal(token: &str) -> Result<String, String> {
    let bytes = token.as_bytes();
    let mut pos = 0usize;
    let negative = if bytes.get(pos) == Some(&b'-') {
        pos += 1;
        true
    } else {
        false
    };
    let int_start = pos;
    while bytes.get(pos).is_some_and(u8::is_ascii_digit) {
        pos += 1;
    }
    if pos == int_start {
        return Err("expected digits in JSON number".into());
    }
    if bytes[int_start] == b'0' && pos - int_start > 1 {
        return Err("leading zero in JSON number".into());
    }
    let int_digits = &token[int_start..pos];
    let mut frac_digits = "";
    if bytes.get(pos) == Some(&b'.') {
        pos += 1;
        let frac_start = pos;
        while bytes.get(pos).is_some_and(u8::is_ascii_digit) {
            pos += 1;
        }
        if pos == frac_start {
            return Err("expected digits after decimal point".into());
        }
        frac_digits = &token[frac_start..pos];
    }
    let mut exponent: i64 = 0;
    if matches!(bytes.get(pos), Some(b'e' | b'E')) {
        pos += 1;
        let mut exp_negative = false;
        if matches!(bytes.get(pos), Some(b'+' | b'-')) {
            exp_negative = bytes[pos] == b'-';
            pos += 1;
        }
        let exp_start = pos;
        while bytes.get(pos).is_some_and(u8::is_ascii_digit) {
            pos += 1;
        }
        if pos == exp_start {
            return Err("expected exponent digits".into());
        }
        if pos - exp_start > 9 {
            return Err("decimal exponent is out of range".into());
        }
        let magnitude: i64 = token[exp_start..pos]
            .parse()
            .map_err(|_| "decimal exponent is out of range".to_string())?;
        exponent = if exp_negative { -magnitude } else { magnitude };
    }
    if pos != bytes.len() {
        return Err("unexpected character in JSON number".into());
    }
    let mut digits = String::with_capacity(int_digits.len() + frac_digits.len());
    digits.push_str(int_digits);
    digits.push_str(frac_digits);
    let frac_len = frac_digits.len() as i64;
    let mut exp10 = exponent - frac_len;
    let Some(first_nonzero) = digits.bytes().position(|b| b != b'0') else {
        return Ok("0.0".into());
    };
    let mut sig = digits[first_nonzero..].to_string();
    while sig.ends_with('0') {
        sig.pop();
        exp10 += 1;
    }
    let n = sig.len() as i64;
    let point = n + exp10;
    let total_len = if point <= 0 {
        2 + (-point) as usize + sig.len()
    } else if point >= n {
        point as usize + 2
    } else {
        sig.len() + 1
    };
    if total_len > MAX_DECIMAL_LEN {
        return Err(format!(
            "decimal number exceeds {MAX_DECIMAL_LEN} characters"
        ));
    }
    let mut out = String::with_capacity(total_len + usize::from(negative));
    if negative {
        out.push('-');
    }
    if point <= 0 {
        out.push_str("0.");
        for _ in 0..(-point) {
            out.push('0');
        }
        out.push_str(&sig);
    } else if point >= n {
        out.push_str(&sig);
        for _ in 0..(point - n) {
            out.push('0');
        }
        out.push_str(".0");
    } else {
        let split = point as usize;
        out.push_str(&sig[..split]);
        out.push('.');
        out.push_str(&sig[split..]);
    }
    Ok(out)
}


pub const MAX_HTTP_WIRE_BYTES: usize = 65_536;
pub const MAX_HTTP_HEADERS: usize = 100;
pub const MAX_HTTP_HEADER_NAME: usize = 256;
pub const MAX_HTTP_HEADER_VALUE: usize = 8_192;
pub const MAX_HTTP_CHUNKS: usize = 1_024;
pub const MAX_URL_BYTES: usize = 4_096;
pub const MAX_QUERY_PARAMS: usize = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UrlParts {
    pub scheme: String,
    pub host: String,
    pub port: i64,
    pub path: String,
    pub query: String,
    pub fragment: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpRequestParts {
    pub method: String,
    pub path: String,
    pub query: String,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpResponseParts {
    pub status: i64,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

fn is_unreserved(byte: u8) -> bool {
    matches!(byte, b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~')
}

pub fn percent_encode(text: &str) -> String {
    let mut out = String::new();
    for byte in text.bytes() {
        if is_unreserved(byte) {
            out.push(byte as char);
        } else {
            out.push_str(&format!("%{byte:02X}"));
        }
    }
    out
}

fn percent_decode_bytes(text: &str, plus_is_space: bool) -> Result<Vec<u8>, String> {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'%' => {
                if i + 2 >= bytes.len() {
                    return Err("truncated percent escape".into());
                }
                let hi = (bytes[i + 1] as char)
                    .to_digit(16)
                    .ok_or_else(|| format!("invalid percent escape at byte {i}"))?;
                let lo = (bytes[i + 2] as char)
                    .to_digit(16)
                    .ok_or_else(|| format!("invalid percent escape at byte {i}"))?;
                out.push(((hi << 4) | lo) as u8);
                i += 3;
            }
            b'+' if plus_is_space => {
                out.push(b' ');
                i += 1;
            }
            byte => {
                out.push(byte);
                i += 1;
            }
        }
    }
    Ok(out)
}

pub fn percent_decode(text: &str) -> Result<String, String> {
    let bytes = percent_decode_bytes(text, false)?;
    String::from_utf8(bytes).map_err(|error| {
        format!(
            "percent-decoded bytes are not valid UTF-8 at byte {}",
            error.utf8_error().valid_up_to()
        )
    })
}

fn form_decode(text: &str) -> Result<String, String> {
    let bytes = percent_decode_bytes(text, true)?;
    String::from_utf8(bytes).map_err(|error| {
        format!(
            "query component is not valid UTF-8 at byte {}",
            error.utf8_error().valid_up_to()
        )
    })
}

pub fn hex_encode(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        out.push(DIGITS[(byte >> 4) as usize] as char);
        out.push(DIGITS[(byte & 0x0f) as usize] as char);
    }
    out
}

pub fn hex_decode(text: &str) -> Result<Vec<u8>, String> {
    let bytes = text.as_bytes();
    if bytes.len() % 2 != 0 {
        return Err("hex string must have even length".into());
    }
    fn nibble(byte: u8) -> Option<u8> {
        match byte {
            b'0'..=b'9' => Some(byte - b'0'),
            b'a'..=b'f' => Some(byte - b'a' + 10),
            b'A'..=b'F' => Some(byte - b'A' + 10),
            _ => None,
        }
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for (index, pair) in bytes.chunks(2).enumerate() {
        let hi =
            nibble(pair[0]).ok_or_else(|| format!("invalid hex digit at byte {}", index * 2))?;
        let lo = nibble(pair[1])
            .ok_or_else(|| format!("invalid hex digit at byte {}", index * 2 + 1))?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

pub fn base64_encode(bytes: &[u8]) -> String {
    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity((bytes.len() + 2) / 3 * 4);
    for chunk in bytes.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = chunk.get(1).copied().unwrap_or(0) as u32;
        let b2 = chunk.get(2).copied().unwrap_or(0) as u32;
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(ALPHABET[((triple >> 18) & 0x3f) as usize] as char);
        out.push(ALPHABET[((triple >> 12) & 0x3f) as usize] as char);
        if chunk.len() > 1 {
            out.push(ALPHABET[((triple >> 6) & 0x3f) as usize] as char);
        } else {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(ALPHABET[(triple & 0x3f) as usize] as char);
        } else {
            out.push('=');
        }
    }
    out
}

pub fn base64_decode(text: &str) -> Result<Vec<u8>, String> {
    let bytes = text.as_bytes();
    if bytes.len() % 4 != 0 {
        return Err("base64 length must be a multiple of 4".into());
    }
    fn value(byte: u8) -> Option<u32> {
        match byte {
            b'A'..=b'Z' => Some((byte - b'A') as u32),
            b'a'..=b'z' => Some((byte - b'a' + 26) as u32),
            b'0'..=b'9' => Some((byte - b'0' + 52) as u32),
            b'+' => Some(62),
            b'/' => Some(63),
            _ => None,
        }
    }
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3);
    for (index, chunk) in bytes.chunks(4).enumerate() {
        let padding = chunk.iter().filter(|&&byte| byte == b'=').count();
        if padding > 2 {
            return Err(format!("invalid base64 padding in group {index}"));
        }
        if padding > 0 && index + 1 != bytes.len() / 4 {
            return Err("base64 padding is only allowed at the end".into());
        }
        if chunk[..4 - padding].iter().any(|&byte| byte == b'=') {
            return Err(format!("invalid base64 padding in group {index}"));
        }
        let mut acc: u32 = 0;
        for (position, &byte) in chunk.iter().enumerate() {
            let v = if byte == b'=' {
                0
            } else {
                value(byte).ok_or_else(|| {
                    format!("invalid base64 character at byte {}", index * 4 + position)
                })?
            };
            acc = (acc << 6) | v;
        }
        let b0 = ((acc >> 16) & 0xff) as u8;
        let b1 = ((acc >> 8) & 0xff) as u8;
        let b2 = (acc & 0xff) as u8;
        match padding {
            0 => out.extend_from_slice(&[b0, b1, b2]),
            1 => {
                if acc & 0x3f != 0 {
                    return Err(format!(
                        "non-canonical base64 padding bits in group {index}"
                    ));
                }
                out.extend_from_slice(&[b0, b1]);
            }
            2 => {
                if acc & 0xffff != 0 {
                    return Err(format!(
                        "non-canonical base64 padding bits in group {index}"
                    ));
                }
                out.push(b0);
            }
            _ => unreachable!(),
        }
    }
    Ok(out)
}

fn valid_scheme(scheme: &str) -> bool {
    let bytes = scheme.as_bytes();
    match bytes.first() {
        Some(first) if first.is_ascii_alphabetic() => {}
        _ => return false,
    }
    bytes
        .iter()
        .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'+' | b'-' | b'.'))
}

fn forbidden_url_byte(byte: u8) -> bool {
    byte <= 0x20 || byte == 0x7f
}

pub fn url_parse(text: &str) -> Result<UrlParts, String> {
    if text.is_empty() {
        return Err("URL is empty".into());
    }
    if text.len() > MAX_URL_BYTES {
        return Err(format!("URL exceeds {MAX_URL_BYTES} bytes"));
    }
    if text.bytes().any(forbidden_url_byte) {
        return Err("URL contains whitespace or control characters".into());
    }
    let Some((scheme_raw, after_scheme)) = text.split_once("://") else {
        return Err("URL must include scheme://authority".into());
    };
    if !valid_scheme(scheme_raw) {
        return Err("invalid URL scheme".into());
    }
    let scheme = scheme_raw.to_ascii_lowercase();
    let (without_fragment, fragment) = match after_scheme.split_once('#') {
        Some((rest, fragment)) => (rest, fragment.to_string()),
        None => (after_scheme, String::new()),
    };
    let (authority_and_path, query) = match without_fragment.split_once('?') {
        Some((rest, query)) => (rest, query.to_string()),
        None => (without_fragment, String::new()),
    };
    let (authority, path) = match authority_and_path.split_once('/') {
        Some((authority, path)) => (authority, format!("/{path}")),
        None => (authority_and_path, "/".to_string()),
    };
    if authority.is_empty() {
        return Err("URL host is empty".into());
    }
    if authority.contains('@') {
        return Err("URL userinfo is not supported".into());
    }
    let (host, port_text) = if let Some(rest) = authority.strip_prefix('[') {
        let Some((inner, tail)) = rest.split_once(']') else {
            return Err("unterminated IPv6 host".into());
        };
        if inner.is_empty()
            || !inner
                .bytes()
                .all(|b| b.is_ascii_hexdigit() || b == b':' || b == b'.')
        {
            return Err("invalid IPv6 host".into());
        }
        let host = format!("[{}]", inner.to_ascii_lowercase());
        match tail {
            "" => (host, None),
            tail => {
                let Some(port) = tail.strip_prefix(':') else {
                    return Err("unexpected characters after IPv6 host".into());
                };
                (host, Some(port.to_string()))
            }
        }
    } else {
        let (host, port) = match authority.split_once(':') {
            Some((host, port)) => (host, Some(port.to_string())),
            None => (authority, None),
        };
        if host.is_empty() {
            return Err("URL host is empty".into());
        }
        if !host
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
        {
            return Err("invalid URL host".into());
        }
        (host.to_ascii_lowercase(), port)
    };
    let port = match port_text {
        None => 0,
        Some(port) => {
            if port.is_empty() || port.len() > 5 || !port.bytes().all(|b| b.is_ascii_digit()) {
                return Err("invalid URL port".into());
            }
            let value: i64 = port.parse().map_err(|_| "invalid URL port".to_string())?;
            if !(1..=65535).contains(&value) {
                return Err("URL port must be between 1 and 65535".into());
            }
            value
        }
    };
    Ok(UrlParts {
        scheme,
        host,
        port,
        path,
        query,
        fragment,
    })
}

pub fn url_format(url: &UrlParts) -> String {
    let mut out = String::new();
    out.push_str(&url.scheme.to_ascii_lowercase());
    out.push_str("://");
    out.push_str(&url.host.to_ascii_lowercase());
    if url.port != 0 {
        out.push(':');
        out.push_str(&url.port.to_string());
    }
    if url.path.is_empty() {
        out.push('/');
    } else if url.path.starts_with('/') {
        out.push_str(&url.path);
    } else {
        out.push('/');
        out.push_str(&url.path);
    }
    if !url.query.is_empty() {
        out.push('?');
        out.push_str(&url.query);
    }
    if !url.fragment.is_empty() {
        out.push('#');
        out.push_str(&url.fragment);
    }
    out
}

pub fn query_parse(query: &str) -> Result<Vec<(String, String)>, String> {
    if query.len() > MAX_URL_BYTES {
        return Err(format!("query string exceeds {MAX_URL_BYTES} bytes"));
    }
    let query = query.strip_prefix('?').unwrap_or(query);
    if query.is_empty() {
        return Ok(vec![]);
    }
    let mut pairs: Vec<(String, String)> = Vec::new();
    let mut seen = 0usize;
    for segment in query.split('&') {
        if segment.is_empty() {
            continue;
        }
        seen += 1;
        if seen > MAX_QUERY_PARAMS {
            return Err(format!(
                "query string has more than {MAX_QUERY_PARAMS} parameters"
            ));
        }
        let (raw_key, raw_value) = match segment.split_once('=') {
            Some((key, value)) => (key, value),
            None => (segment, ""),
        };
        let key = form_decode(raw_key)?;
        if key.is_empty() {
            return Err("query parameter has an empty name".into());
        }
        let value = form_decode(raw_value)?;
        match pairs.iter_mut().find(|(existing, _)| *existing == key) {
            Some((_, existing_value)) => *existing_value = value,
            None => pairs.push((key, value)),
        }
    }
    Ok(pairs)
}

pub fn query_format(pairs: &[(String, String)]) -> Result<String, String> {
    if pairs.len() > MAX_QUERY_PARAMS {
        return Err(format!("query has more than {MAX_QUERY_PARAMS} parameters"));
    }
    let mut sorted: BTreeMap<&str, &str> = BTreeMap::new();
    for (key, value) in pairs {
        if key.is_empty() {
            return Err("query parameter has an empty name".into());
        }
        sorted.insert(key.as_str(), value.as_str());
    }
    let mut out = String::new();
    for (key, value) in sorted {
        if !out.is_empty() {
            out.push('&');
        }
        out.push_str(&percent_encode(key));
        out.push('=');
        out.push_str(&percent_encode(value));
        if out.len() > MAX_URL_BYTES {
            return Err(format!("query string exceeds {MAX_URL_BYTES} bytes"));
        }
    }
    Ok(out)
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
    text.len() <= MAX_HTTP_HEADER_VALUE
        && text
            .bytes()
            .all(|byte| byte == b'\t' || (byte >= 0x20 && byte != 0x7f))
}

fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    haystack
        .windows(needle.len())
        .position(|window| window == needle)
}

fn parse_head<'a>(wire: &'a [u8]) -> Result<(&'a str, Vec<(String, String)>, &'a [u8]), String> {
    if wire.len() > MAX_HTTP_WIRE_BYTES {
        return Err(format!("HTTP message exceeds {MAX_HTTP_WIRE_BYTES} bytes"));
    }
    let Some(separator) = find_bytes(wire, b"\r\n\r\n") else {
        return Err("HTTP message has no header terminator".into());
    };
    let head_bytes = &wire[..separator];
    for (index, &byte) in head_bytes.iter().enumerate() {
        if byte == b'\n' && (index == 0 || head_bytes[index - 1] != b'\r') {
            return Err("HTTP headers must use CRLF line endings".into());
        }
        if byte == b'\r' && head_bytes.get(index + 1) != Some(&b'\n') {
            return Err("HTTP headers must use CRLF line endings".into());
        }
    }
    let head = std::str::from_utf8(head_bytes)
        .map_err(|_| "HTTP headers are not valid UTF-8".to_string())?;
    let mut lines = head.split("\r\n");
    let start_line = lines
        .next()
        .ok_or_else(|| "HTTP message is empty".to_string())?;
    if start_line.is_empty() {
        return Err("HTTP start line is empty".into());
    }
    let mut headers: Vec<(String, String)> = Vec::new();
    for line in lines {
        if line.is_empty() {
            return Err("unexpected blank line inside HTTP headers".into());
        }
        if line.contains('\r') || line.contains('\n') {
            return Err("HTTP header contains a bare line break".into());
        }
        let Some((name, value)) = line.split_once(':') else {
            return Err("HTTP header line has no colon".into());
        };
        if name.is_empty() || name.len() > MAX_HTTP_HEADER_NAME || !valid_token(name) {
            return Err("invalid HTTP header name".into());
        }
        let value = value.trim_matches(|ch| ch == ' ' || ch == '\t');
        if !valid_header_value(value) {
            return Err("invalid HTTP header value".into());
        }
        let lower = name.to_ascii_lowercase();
        match headers.iter_mut().find(|(existing, _)| *existing == lower) {
            Some((_, existing_value)) => *existing_value = value.to_string(),
            None => {
                if headers.len() >= MAX_HTTP_HEADERS {
                    return Err(format!(
                        "HTTP message has more than {MAX_HTTP_HEADERS} headers"
                    ));
                }
                headers.push((lower, value.to_string()));
            }
        }
    }
    Ok((start_line, headers, &wire[separator + 4..]))
}

fn header_lookup<'a>(headers: &'a [(String, String)], name: &str) -> Option<&'a str> {
    let lower = name.to_ascii_lowercase();
    headers
        .iter()
        .find(|(key, _)| *key == lower)
        .map(|(_, value)| value.as_str())
}

fn parse_content_length(text: &str) -> Result<usize, String> {
    if text.is_empty() || text.len() > 18 || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid Content-Length header".into());
    }
    let value: usize = text
        .parse()
        .map_err(|_| "invalid Content-Length header".to_string())?;
    if value > MAX_HTTP_WIRE_BYTES {
        return Err(format!(
            "Content-Length exceeds {MAX_HTTP_WIRE_BYTES} bytes"
        ));
    }
    Ok(value)
}

fn decode_chunked(body: &[u8]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    let mut pos = 0usize;
    let mut chunks = 0usize;
    loop {
        let Some(line_end) = find_bytes(&body[pos..], b"\r\n") else {
            return Err("truncated chunk size line".into());
        };
        let line = std::str::from_utf8(&body[pos..pos + line_end])
            .map_err(|_| "chunk size line is not ASCII".to_string())?;
        let size_text = line.split(';').next().unwrap_or("");
        if size_text.is_empty()
            || size_text.len() > 16
            || !size_text.bytes().all(|b| b.is_ascii_hexdigit())
        {
            return Err("invalid chunk size".into());
        }
        let size =
            usize::from_str_radix(size_text, 16).map_err(|_| "invalid chunk size".to_string())?;
        if size > MAX_HTTP_WIRE_BYTES {
            return Err(format!("chunked body exceeds {MAX_HTTP_WIRE_BYTES} bytes"));
        }
        pos += line_end + 2;
        if size == 0 {
            if body[pos..].starts_with(b"\r\n") {
                pos += 2;
            } else {
                return Err("chunked trailers are not supported".into());
            }
            if pos != body.len() {
                return Err("trailing bytes after chunked body".into());
            }
            return Ok(out);
        }
        chunks += 1;
        if chunks > MAX_HTTP_CHUNKS {
            return Err(format!("more than {MAX_HTTP_CHUNKS} chunks"));
        }
        if out.len() + size > MAX_HTTP_WIRE_BYTES {
            return Err(format!("chunked body exceeds {MAX_HTTP_WIRE_BYTES} bytes"));
        }
        if pos + size + 2 > body.len() {
            return Err("truncated chunk data".into());
        }
        out.extend_from_slice(&body[pos..pos + size]);
        pos += size;
        if &body[pos..pos + 2] != b"\r\n" {
            return Err("chunk data is not terminated by CRLF".into());
        }
        pos += 2;
    }
}

fn extract_body(
    headers: &[(String, String)],
    body: &[u8],
    is_request: bool,
) -> Result<Vec<u8>, String> {
    let transfer_encoding = header_lookup(headers, "transfer-encoding");
    let content_length = header_lookup(headers, "content-length");
    if transfer_encoding.is_some() && content_length.is_some() {
        return Err("message has both Transfer-Encoding and Content-Length".into());
    }
    if let Some(encoding) = transfer_encoding {
        if !encoding.eq_ignore_ascii_case("chunked") {
            return Err("unsupported Transfer-Encoding".into());
        }
        return decode_chunked(body);
    }
    if let Some(length) = content_length {
        let length = parse_content_length(length)?;
        if body.len() < length {
            return Err("truncated HTTP body".into());
        }
        if body.len() > length {
            return Err("trailing bytes after HTTP body".into());
        }
        return Ok(body[..length].to_vec());
    }
    if is_request {
        if !body.is_empty() {
            return Err("request body requires Content-Length or Transfer-Encoding".into());
        }
        return Ok(vec![]);
    }
    Ok(body.to_vec())
}

pub fn http_parse_request(wire: &[u8]) -> Result<HttpRequestParts, String> {
    let (start_line, headers, body_bytes) = parse_head(wire)?;
    let mut parts = start_line.split(' ');
    let method = parts.next().unwrap_or("");
    let target = parts.next().unwrap_or("");
    let version = parts.next().unwrap_or("");
    if parts.next().is_some() || method.is_empty() || target.is_empty() || version.is_empty() {
        return Err("malformed HTTP request line".into());
    }
    if !valid_token(method) {
        return Err("invalid HTTP method".into());
    }
    if version != "HTTP/1.1" && version != "HTTP/1.0" {
        return Err("unsupported HTTP version".into());
    }
    if !target.starts_with('/') {
        return Err("request target must be an origin-form path".into());
    }
    if target.contains('#') {
        return Err("request target must not contain a fragment".into());
    }
    let (path, query) = match target.split_once('?') {
        Some((path, query)) => (path.to_string(), query.to_string()),
        None => (target.to_string(), String::new()),
    };
    if version == "HTTP/1.1" && header_lookup(&headers, "host").is_none() {
        return Err("HTTP/1.1 request requires a Host header".into());
    }
    let body = extract_body(&headers, body_bytes, true)?;
    Ok(HttpRequestParts {
        method: method.to_string(),
        path,
        query,
        headers,
        body,
    })
}

fn validate_headers_for_format(
    headers: &[(String, String)],
) -> Result<Vec<(String, String)>, String> {
    if headers.len() > MAX_HTTP_HEADERS + 2 {
        return Err(format!(
            "HTTP message has more than {MAX_HTTP_HEADERS} headers"
        ));
    }
    let mut normalized: Vec<(String, String)> = Vec::new();
    for (name, value) in headers {
        if !valid_token(name) || name.len() > MAX_HTTP_HEADER_NAME {
            return Err("invalid HTTP header name".into());
        }
        if !valid_header_value(value) {
            return Err("invalid HTTP header value".into());
        }
        let lower = name.to_ascii_lowercase();
        if lower == "content-length" || lower == "transfer-encoding" {
            continue;
        }
        if normalized.iter().any(|(existing, _)| *existing == lower) {
            return Err(format!("duplicate HTTP header name {lower}"));
        }
        normalized.push((lower, value.clone()));
    }
    Ok(normalized)
}

fn assemble_wire(
    start_line: &str,
    mut headers: Vec<(String, String)>,
    body: &[u8],
) -> Result<Vec<u8>, String> {
    headers.push(("content-length".into(), body.len().to_string()));
    headers.sort_by(|a, b| a.0.cmp(&b.0));
    if headers.len() > MAX_HTTP_HEADERS {
        return Err(format!(
            "HTTP message has more than {MAX_HTTP_HEADERS} headers"
        ));
    }
    let mut out = Vec::new();
    out.extend_from_slice(start_line.as_bytes());
    out.extend_from_slice(b"\r\n");
    for (name, value) in headers {
        out.extend_from_slice(name.as_bytes());
        out.extend_from_slice(b": ");
        out.extend_from_slice(value.as_bytes());
        out.extend_from_slice(b"\r\n");
    }
    out.extend_from_slice(b"\r\n");
    out.extend_from_slice(body);
    if out.len() > MAX_HTTP_WIRE_BYTES {
        return Err(format!("HTTP message exceeds {MAX_HTTP_WIRE_BYTES} bytes"));
    }
    Ok(out)
}

pub fn http_format_request(
    method: &str,
    path: &str,
    query: &str,
    headers: &[(String, String)],
    body: &[u8],
) -> Result<Vec<u8>, String> {
    if !valid_token(method) {
        return Err("invalid HTTP method".into());
    }
    if !path.starts_with('/') || path.bytes().any(forbidden_url_byte) || path.contains('#') {
        return Err("invalid HTTP request path".into());
    }
    if query.bytes().any(forbidden_url_byte) || query.contains('#') {
        return Err("invalid HTTP request query".into());
    }
    let headers = validate_headers_for_format(headers)?;
    if !headers.iter().any(|(name, _)| name == "host") {
        return Err("request requires a Host header".into());
    }
    let target = if query.is_empty() {
        path.to_string()
    } else {
        format!("{path}?{query}")
    };
    let start_line = format!("{method} {target} HTTP/1.1");
    assemble_wire(&start_line, headers, body)
}

pub fn http_parse_response(wire: &[u8]) -> Result<HttpResponseParts, String> {
    let (start_line, headers, body_bytes) = parse_head(wire)?;
    let Some((version, rest)) = start_line.split_once(' ') else {
        return Err("malformed HTTP status line".into());
    };
    if version != "HTTP/1.1" && version != "HTTP/1.0" {
        return Err("unsupported HTTP version".into());
    }
    let (code, reason) = match rest.split_once(' ') {
        Some((code, reason)) => (code, reason),
        None => (rest, ""),
    };
    if code.len() != 3 || !code.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid HTTP status code".into());
    }
    let status: i64 = code
        .parse()
        .map_err(|_| "invalid HTTP status code".to_string())?;
    if !(100..=599).contains(&status) {
        return Err("HTTP status must be between 100 and 599".into());
    }
    if reason.bytes().any(|byte| byte < 0x20 || byte == 0x7f) {
        return Err("invalid HTTP reason phrase".into());
    }
    let body = extract_body(&headers, body_bytes, false)?;
    Ok(HttpResponseParts {
        status,
        headers,
        body,
    })
}

fn reason_phrase(status: i64) -> &'static str {
    match status {
        200 => "OK",
        201 => "Created",
        202 => "Accepted",
        204 => "No Content",
        301 => "Moved Permanently",
        302 => "Found",
        304 => "Not Modified",
        400 => "Bad Request",
        401 => "Unauthorized",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        409 => "Conflict",
        422 => "Unprocessable Entity",
        429 => "Too Many Requests",
        500 => "Internal Server Error",
        502 => "Bad Gateway",
        503 => "Service Unavailable",
        504 => "Gateway Timeout",
        _ => "Unknown",
    }
}

pub fn http_format_response(
    status: i64,
    headers: &[(String, String)],
    body: &[u8],
) -> Result<Vec<u8>, String> {
    if !(100..=599).contains(&status) {
        return Err("HTTP status must be between 100 and 599".into());
    }
    let headers = validate_headers_for_format(headers)?;
    let start_line = format!("HTTP/1.1 {status} {}", reason_phrase(status));
    assemble_wire(&start_line, headers, body)
}

pub fn header_get(headers: &[(String, String)], name: &str) -> Option<String> {
    let lower = name.to_ascii_lowercase();
    if let Some((_, value)) = headers.iter().find(|(key, _)| *key == lower) {
        return Some(value.clone());
    }
    headers
        .iter()
        .filter(|(key, _)| key.eq_ignore_ascii_case(&lower))
        .min_by(|a, b| a.0.cmp(&b.0))
        .map(|(_, value)| value.clone())
}

pub fn header_put_pairs(
    headers: &[(String, String)],
    name: &str,
    value: &str,
) -> Vec<(String, String)> {
    let lower = name.to_ascii_lowercase();
    let mut out: Vec<(String, String)> = headers
        .iter()
        .filter(|(key, _)| key.to_ascii_lowercase() != lower)
        .cloned()
        .collect();
    out.push((lower, value.to_string()));
    out
}

pub fn header_remove_pairs(headers: &[(String, String)], name: &str) -> Vec<(String, String)> {
    let lower = name.to_ascii_lowercase();
    headers
        .iter()
        .filter(|(key, _)| key.to_ascii_lowercase() != lower)
        .cloned()
        .collect()
}
