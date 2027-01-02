#![cfg(windows)]
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-stage6a2-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn z3() -> Option<String> {
    if let Ok(path) = std::env::var("AXIOM_Z3")
        && Path::new(&path).exists()
    {
        return Some(path);
    }
    let local = Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/bin/z3.exe");
    if local.exists() {
        return Some(local.to_string_lossy().into_owned());
    }
    None
}

fn axiom(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args(args)
        .output()
        .unwrap()
}
fn stdout_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}
fn stderr_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).trim().to_string()
}
fn run(path: &Path) -> Output {
    Command::new(path).output().unwrap()
}
fn check_source(temp: &Temp, name: &str, source: &str, z3: &str) -> Output {
    let src = temp.file(&format!("{name}.ax"));
    fs::write(&src, source).unwrap();
    axiom(&[
        "check",
        src.to_str().unwrap(),
        "--z3",
        z3,
        "--no-synth",
        "--time-ms",
        "30000",
    ])
}
fn compile_source(temp: &Temp, name: &str, source: &str, z3: &str) -> PathBuf {
    let src = temp.file(&format!("{name}.ax"));
    fs::write(&src, source).unwrap();
    let exe = temp.file(&format!("{name}.exe"));
    let out = axiom(&[
        "compile",
        src.to_str().unwrap(),
        "--z3",
        z3,
        "--no-synth",
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{name}: {}", stderr_text(&out));
    exe
}

#[test]
fn bytes_and_header_contracts_are_proven() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = r##"
fn hex_roundtrip(b: Bytes) -> Bool
    ensure result == true
    body match bytes_from_hex(bytes_to_hex(b)) {
        Ok(decoded) => decoded == b,
        Err(_) => false
    }

fn base64_roundtrip(b: Bytes) -> Bool
    ensure result == true
    body match bytes_from_base64(bytes_to_base64(b)) {
        Ok(decoded) => decoded == b,
        Err(_) => false
    }

fn hex_length(b: Bytes) -> Integer
    ensure result == 2 * length(b)
    body length(bytes_to_hex(b))

fn concat_length(a: Bytes, b: Bytes) -> Integer
    ensure result == length(a) + length(b)
    body length(concat(a, b))

fn slice_length(b: Bytes, lo: Integer, hi: Integer) -> Integer
    require 0 <= lo and lo <= hi and hi <= length(b)
    ensure result == hi - lo
    body length(slice(b, lo, hi))

fn utf8_error_never_empty(b: Bytes) -> Bool
    ensure result == true
    body match bytes_to_text(b) {
        Ok(_) => true,
        Err(message) => length(message) > 0
    }

fn hex_error_never_empty(text: Text) -> Bool
    ensure result == true
    body match bytes_from_hex(text) {
        Ok(_) => true,
        Err(message) => length(message) > 0
    }

fn base64_error_never_empty(text: Text) -> Bool
    ensure result == true
    body match bytes_from_base64(text) {
        Ok(_) => true,
        Err(message) => length(message) > 0
    }

fn percent_error_never_empty(text: Text) -> Bool
    ensure result == true
    body match percent_decode(text) {
        Ok(_) => true,
        Err(message) => length(message) > 0
    }

fn url_error_never_empty(text: Text) -> Bool
    ensure result == true
    body match url_parse(text) {
        Ok(_) => true,
        Err(message) => length(message) > 0
    }

fn query_error_never_empty(text: Text) -> Bool
    ensure result == true
    body match url_parse_query(text) {
        Ok(_) => true,
        Err(message) => length(message) > 0
    }

fn request_parse_error_never_empty(wire: Bytes) -> Bool
    ensure result == true
    body match http_parse_request(wire) {
        Ok(_) => true,
        Err(message) => length(message) > 0
    }

fn response_parse_error_never_empty(wire: Bytes) -> Bool
    ensure result == true
    body match http_parse_response(wire) {
        Ok(_) => true,
        Err(message) => length(message) > 0
    }

fn header_put_then_get(headers: Map<Text, Text>, name: Text, value: Text) -> Option<Text>
    ensure match result {
        Some(found) => found == value,
        None => false
    }
    body http_header_get(http_header_put(headers, name, value), name)

fn header_case_insensitive(headers: Map<Text, Text>, value: Text) -> Option<Text>
    ensure match result {
        Some(found) => found == value,
        None => false
    }
    body http_header_get(http_header_put(headers, "Content-Type", value), "content-TYPE")

fn header_put_overwrites_case_variant(headers: Map<Text, Text>) -> Option<Text>
    ensure match result {
        Some(found) => found == "second",
        None => false
    }
    body http_header_get(
        http_header_put(http_header_put(headers, "Host", "first"), "host", "second"),
        "HOST"
    )

fn header_remove_cases(headers: Map<Text, Text>) -> Option<Text>
    ensure match result {
        None => true,
        Some(_) => false
    }
    body http_header_get(http_header_remove(headers, "X-Request-Id"), "x-request-id")

entry proc main()
    effects console
    ensure true
{
    call println("contracts");
}
"##;
    let checked = check_source(&temp, "contracts", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    for symbol in [
        "hex_roundtrip: verified",
        "base64_roundtrip: verified",
        "hex_length: verified",
        "concat_length: verified",
        "slice_length: verified",
        "utf8_error_never_empty: verified",
        "hex_error_never_empty: verified",
        "base64_error_never_empty: verified",
        "percent_error_never_empty: verified",
        "url_error_never_empty: verified",
        "query_error_never_empty: verified",
        "request_parse_error_never_empty: verified",
        "response_parse_error_never_empty: verified",
        "header_put_then_get: verified",
        "header_case_insensitive: verified",
        "header_put_overwrites_case_variant: verified",
        "header_remove_cases: verified",
    ] {
        assert!(summary.contains(symbol), "missing {symbol}: {summary}");
    }
}

#[test]
fn bytes_and_http_codecs_runtime() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = r##"
proc run_bytes_1()
    effects console
    ensure true
{
    let data: Bytes = text_to_bytes("héllo");
    call println_int(length(data));
    call println(bytes_to_hex(data));
    call println(match bytes_to_text(data) {
        Ok(text) => text,
        Err(message) => "ERR:" + message
    });
    let bad: Bytes = match bytes_from_hex("fffe") {
        Ok(value) => value,
        Err(_) => text_to_bytes("")
    };
    call println(match bytes_to_text(bad) {
        Ok(_) => "unexpected",
        Err(_) => "invalid-utf8"
    });
    call println(match bytes_to_text(bad) {
        Ok(_) => "unexpected",
        Err(message) => if length(message) > 0 then "invalid-utf8-message" else "empty-message"
    });
}

proc run_bytes_2()
    effects console
    ensure true
{
    let data: Bytes = text_to_bytes("héllo");
    call println(bytes_to_base64(data));
    call println(match bytes_from_base64("aMOpbGxv") {
        Ok(value) => bytes_to_hex(value),
        Err(message) => "ERR:" + message
    });
    call println(match bytes_from_base64("aMOpbGxv!") {
        Ok(_) => "unexpected",
        Err(_) => "bad-base64"
    });
    call println(match bytes_from_base64("AB==") {
        Ok(_) => "unexpected",
        Err(_) => "noncanonical-base64"
    });
}

proc run_bytes_3()
    effects console
    ensure true
{
    call println(percent_encode("a b/ы"));
    call println(match percent_decode("a%20b%2F%D1%8B") {
        Ok(text) => text,
        Err(message) => "ERR:" + message
    });
    call println(match percent_decode("%zz") {
        Ok(_) => "unexpected",
        Err(_) => "bad-percent"
    });
    call println(match percent_decode("%D1") {
        Ok(_) => "unexpected",
        Err(_) => "bad-utf8-percent"
    });
}

proc run_bytes_4()
    effects console
    ensure true
{
    let part: Bytes = slice(text_to_bytes("héllo"), 0, 2);
    call println(bytes_to_hex(part));
    let joined: Bytes = concat(part, text_to_bytes("!"));
    call println(bytes_to_hex(joined));
    call println(match bytes_from_hex("48656C6C6F") {
        Ok(value) => match bytes_to_text(value) {
            Ok(text) => text,
            Err(_) => "ERR"
        },
        Err(_) => "ERR"
    });
    call println(match bytes_from_hex("abc") {
        Ok(_) => "unexpected",
        Err(_) => "bad-hex-length"
    });
    call println(match bytes_from_hex("zz") {
        Ok(_) => "unexpected",
        Err(_) => "bad-hex-char"
    });
    call println(bytes_to_hex(slice(text_to_bytes("0123456789"), 3, 6)));
    call println_int(length(text_to_bytes("")));
    call println_int(length(concat(text_to_bytes("ab"), text_to_bytes("cde"))));
}

proc run_url()
    effects console
    ensure true
{
    call println(match url_parse("HTTP://Example.COM:8080/a?x=1#frag") {
        Ok(url) => url.scheme + "|" + url.host + "|" + int_to_text(url.port) + "|" + url.path + "|" + url.query + "|" + url.fragment,
        Err(message) => "ERR:" + message
    });
    call println(match url_parse("https://Example.com") {
        Ok(url) => url.scheme + "|" + url.host + "|" + int_to_text(url.port) + "|" + url.path + "|" + url.query + "|" + url.fragment,
        Err(message) => "ERR:" + message
    });
    call println(match url_parse("http://[2001:DB8::1]:8443/x") {
        Ok(url) => url.host + ":" + int_to_text(url.port),
        Err(message) => "ERR:" + message
    });
    call println(match url_parse("HTTP://Example.COM:8080/a?x=1#frag") {
        Ok(url) => url_format(url),
        Err(message) => "ERR:" + message
    });
    call println(match url_parse("example.com/path") {
        Ok(_) => "unexpected",
        Err(_) => "bad-url"
    });
    call println(match url_parse("http://user@host/") {
        Ok(_) => "unexpected",
        Err(_) => "bad-url"
    });
    call println(match url_parse("http://host:0/") {
        Ok(_) => "unexpected",
        Err(_) => "bad-url"
    });
    call println(match url_parse("http://host:65536/") {
        Ok(_) => "unexpected",
        Err(_) => "bad-url"
    });
    call println(match url_parse("1http://host/") {
        Ok(_) => "unexpected",
        Err(_) => "bad-url"
    });
    call println(match url_parse("http://host/a b") {
        Ok(_) => "unexpected",
        Err(_) => "bad-url"
    });
    call println(match url_parse_query("?a=1&b=hello+world&c=%D1%8B&a=2") {
        Ok(params) => match http_header_get(params, "a") {
            Some(value) => value,
            None => "missing"
        },
        Err(message) => "ERR:" + message
    });
    call println(match url_parse_query("?b=hello+world") {
        Ok(params) => match http_header_get(params, "b") {
            Some(value) => value,
            None => "missing"
        },
        Err(message) => "ERR:" + message
    });
    call println(match url_parse_query("a=1&&b") {
        Ok(params) => int_to_text(map_size(params)),
        Err(message) => "ERR:" + message
    });
    call println(match url_parse_query("=1") {
        Ok(_) => "unexpected",
        Err(_) => "empty-query-key"
    });
    call println(match url_parse_query("a=%zz") {
        Ok(_) => "unexpected",
        Err(_) => "bad-query-percent"
    });
    let params: Map<Text, Text> = map_put(map_put(map_empty(), "b", "two words"), "a", "1");
    call println(match url_format_query(params) {
        Ok(text) => text,
        Err(message) => "ERR:" + message
    });
    call println(match url_format_query(map_put(map_empty(), "", "x")) {
        Ok(_) => "unexpected",
        Err(_) => "empty-format-key"
    });
}

proc run_http_request()
    effects console
    ensure true
{
    let wire: Bytes = text_to_bytes("POST /deposits?dry=1 HTTP/1.1\r\nHost: Example.COM\r\nContent-Type: application/json\r\nContent-Length: 5\r\n\r\nhello");
    call println(match http_parse_request(wire) {
        Ok(req) => req.method + " " + req.path + " " + req.query + " " + match http_header_get(req.headers, "HOST") {
            Some(value) => value,
            None => "missing"
        } + " " + bytes_to_hex(req.body),
        Err(message) => "ERR:" + message
    });
    let duplicate: Bytes = text_to_bytes("GET /x HTTP/1.1\r\nHost: a\r\nX-A: 1\r\nx-a: 2\r\n\r\n");
    call println(match http_parse_request(duplicate) {
        Ok(req) => match http_header_get(req.headers, "x-a") {
            Some(value) => value,
            None => "missing"
        },
        Err(message) => "ERR:" + message
    });
    let old_http: Bytes = text_to_bytes("GET /old HTTP/1.0\r\n\r\n");
    call println(match http_parse_request(old_http) {
        Ok(req) => req.path,
        Err(message) => "ERR:" + message
    });
    let chunked: Bytes = text_to_bytes("POST /c HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5;ext=1\r\nhello\r\n6\r\n world\r\n0\r\n\r\n");
    call println(match http_parse_request(chunked) {
        Ok(req) => bytes_to_hex(req.body),
        Err(message) => "ERR:" + message
    });
    let bare_lf: Bytes = text_to_bytes("GET / HTTP/1.1\nHost: a\n\n");
    call println(match http_parse_request(bare_lf) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let missing_host: Bytes = text_to_bytes("GET / HTTP/1.1\r\n\r\n");
    call println(match http_parse_request(missing_host) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let conflict: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n");
    call println(match http_parse_request(conflict) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let truncated: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhi");
    call println(match http_parse_request(truncated) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let trailing: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 2\r\n\r\nhello");
    call println(match http_parse_request(trailing) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let body_no_length: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\n\r\nhi");
    call println(match http_parse_request(body_no_length) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let absolute_target: Bytes = text_to_bytes("GET http://host/ HTTP/1.1\r\nHost: a\r\n\r\n");
    call println(match http_parse_request(absolute_target) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let bad_version: Bytes = text_to_bytes("GET / HTTP/2.0\r\nHost: a\r\n\r\n");
    call println(match http_parse_request(bad_version) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let bad_header_name: Bytes = text_to_bytes("GET / HTTP/1.1\r\nHost: a\r\nBad Name: v\r\n\r\n");
    call println(match http_parse_request(bad_header_name) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let huge_length: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 999999999\r\n\r\n");
    call println(match http_parse_request(huge_length) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let bad_encoding: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip\r\n\r\n");
    call println(match http_parse_request(bad_encoding) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let trailers: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX: y\r\n\r\n");
    call println(match http_parse_request(trailers) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let truncated_chunk: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhel");
    call println(match http_parse_request(truncated_chunk) {
        Ok(_) => "unexpected",
        Err(_) => "bad-request"
    });
    let request: HttpRequest = HttpRequest {
        method: "POST",
        path: "/dep",
        query: "x=1",
        headers: map_put(map_empty(), "Host", "api.local"),
        body: text_to_bytes("abc")
    };
    call println(match http_format_request(request) {
        Ok(formatted) => match http_parse_request(formatted) {
            Ok(parsed) => parsed.method + " " + parsed.path + " " + parsed.query + " " + int_to_text(length(parsed.body)) + " " + match bytes_to_text(parsed.body) {
                Ok(text) => text,
                Err(_) => "ERR"
            } + " " + match http_header_get(parsed.headers, "host") {
                Some(value) => value,
                None => "missing"
            },
            Err(message) => "ERR:" + message
        },
        Err(message) => "ERR:" + message
    });
    let no_host: HttpRequest = HttpRequest {
        method: "GET",
        path: "/",
        query: "",
        headers: map_empty(),
        body: text_to_bytes("")
    };
    call println(match http_format_request(no_host) {
        Ok(_) => "unexpected",
        Err(_) => "format-requires-host"
    });
    let bad_method: HttpRequest = HttpRequest {
        method: "BAD METHOD",
        path: "/",
        query: "",
        headers: map_put(map_empty(), "Host", "a"),
        body: text_to_bytes("")
    };
    call println(match http_format_request(bad_method) {
        Ok(_) => "unexpected",
        Err(_) => "format-rejects-method"
    });
    let bad_header: HttpRequest = HttpRequest {
        method: "GET",
        path: "/",
        query: "",
        headers: map_put(map_put(map_empty(), "Host", "a"), "X-Test", "a\r\nInjected: 1"),
        body: text_to_bytes("")
    };
    call println(match http_format_request(bad_header) {
        Ok(_) => "unexpected",
        Err(_) => "format-rejects-header"
    });
}

proc run_http_response()
    effects console
    ensure true
{
    let chunked: Bytes = text_to_bytes("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nX-Test: a\r\n\r\n5\r\nhello\r\n6\r\n world\r\n0\r\n\r\n");
    call println(match http_parse_response(chunked) {
        Ok(resp) => int_to_text(resp.status) + " " + match bytes_to_text(resp.body) {
            Ok(text) => text,
            Err(_) => "ERR"
        } + " " + match http_header_get(resp.headers, "x-test") {
            Some(value) => value,
            None => "missing"
        },
        Err(message) => "ERR:" + message
    });
    let eof_body: Bytes = text_to_bytes("HTTP/1.0 200 OK\r\n\r\nbye");
    call println(match http_parse_response(eof_body) {
        Ok(resp) => int_to_text(resp.status) + " " + match bytes_to_text(resp.body) {
            Ok(text) => text,
            Err(_) => "ERR"
        },
        Err(message) => "ERR:" + message
    });
    let bad_status: Bytes = text_to_bytes("HTTP/1.1 99 Bad\r\n\r\n");
    call println(match http_parse_response(bad_status) {
        Ok(_) => "unexpected",
        Err(_) => "bad-response"
    });
    let bad_status_line: Bytes = text_to_bytes("HTTP/1.1 OK\r\n\r\n");
    call println(match http_parse_response(bad_status_line) {
        Ok(_) => "unexpected",
        Err(_) => "bad-response"
    });
    let truncated: Bytes = text_to_bytes("HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhi");
    call println(match http_parse_response(truncated) {
        Ok(_) => "unexpected",
        Err(_) => "bad-response"
    });
    let response: HttpResponse = HttpResponse {
        status: 201,
        headers: map_put(map_put(map_empty(), "Content-Type", "text/plain"), "Content-Length", "999"),
        body: text_to_bytes("created")
    };
    call println(match http_format_response(response) {
        Ok(formatted) => match http_parse_response(formatted) {
            Ok(parsed) => int_to_text(parsed.status) + " " + match bytes_to_text(parsed.body) {
                Ok(text) => text,
                Err(_) => "ERR"
            } + " " + match http_header_get(parsed.headers, "content-length") {
                Some(value) => value,
                None => "missing"
            } + " " + match http_header_get(parsed.headers, "content-type") {
                Some(value) => value,
                None => "missing"
            },
            Err(message) => "ERR:" + message
        },
        Err(message) => "ERR:" + message
    });
    let headers: Map<Text, Text> = map_put(map_empty(), "X-Case", "One");
    call println(match http_header_get(http_header_put(headers, "x-CASE", "Two"), "X-case") {
        Some(value) => value,
        None => "missing"
    });
    call println(match http_header_get(http_header_remove(headers, "x-case"), "X-Case") {
        None => "removed",
        Some(_) => "unexpected"
    });
}

proc run_limits()
    effects console
    ensure true
{
    var long_url: Text := "http://example.com/";
    var i: Integer := 0;
    while i < 4200
        invariant i >= 0 and i <= 4200
    {
        long_url := long_url + "a";
        i := i + 1;
    }
    call println(match url_parse(long_url) {
        Ok(_) => "unexpected",
        Err(_) => "url-too-long"
    });

    let over_limit_chunk: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n10001\r\na\r\n0\r\n\r\n");
    call println(match http_parse_request(over_limit_chunk) {
        Ok(_) => "unexpected",
        Err(_) => "chunk-too-large"
    });
    let max_size_chunk: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\nffffffffffffffff\r\na\r\n0\r\n\r\n");
    call println(match http_parse_request(max_size_chunk) {
        Ok(_) => "unexpected",
        Err(_) => "chunk-too-large"
    });

    var chunks: Text := "";
    var j: Integer := 0;
    while j < 1025
        invariant j >= 0 and j <= 1025
    {
        chunks := chunks + "1\r\na\r\n";
        j := j + 1;
    }
    let chunk_wire: Bytes = text_to_bytes("POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n" + chunks + "0\r\n\r\n");
    call println(match http_parse_request(chunk_wire) {
        Ok(_) => "unexpected",
        Err(_) => "too-many-chunks"
    });

    var many_headers: Text := "";
    var k: Integer := 0;
    while k < 101
        invariant k >= 0 and k <= 101
    {
        many_headers := many_headers + "X-" + int_to_text(k) + ": v\r\n";
        k := k + 1;
    }
    let header_wire: Bytes = text_to_bytes("GET / HTTP/1.1\r\nHost: a\r\n" + many_headers + "\r\n");
    call println(match http_parse_request(header_wire) {
        Ok(_) => "unexpected",
        Err(_) => "too-many-headers"
    });

    var pad: Text := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    var p: Integer := 0;
    while p < 7
        invariant p >= 0 and p <= 7
    {
        pad := pad + pad;
        p := p + 1;
    }
    let long_value_wire: Bytes = text_to_bytes("GET / HTTP/1.1\r\nHost: a\r\nX: " + pad + "\r\n\r\n");
    call println(match http_parse_request(long_value_wire) {
        Ok(_) => "unexpected",
        Err(_) => "header-value-too-long"
    });

    var pad2: Text := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    var q: Integer := 0;
    while q < 6
        invariant q >= 0 and q <= 6
    {
        pad2 := pad2 + pad2;
        q := q + 1;
    }
    var big_headers: Text := "";
    var r: Integer := 0;
    while r < 11
        invariant r >= 0 and r <= 11
    {
        big_headers := big_headers + "X-P" + int_to_text(r) + ": " + pad2 + "\r\n";
        r := r + 1;
    }
    let big_wire: Bytes = text_to_bytes("GET / HTTP/1.1\r\nHost: a\r\n" + big_headers + "\r\n");
    call println(match http_parse_request(big_wire) {
        Ok(_) => "unexpected",
        Err(_) => "wire-too-large"
    });

    var params: Text := "";
    var s: Integer := 0;
    while s < 257
        invariant s >= 0 and s <= 257
    {
        params := params + "a=1&";
        s := s + 1;
    }
    call println(match url_parse_query(params) {
        Ok(_) => "unexpected",
        Err(_) => "too-many-query-params"
    });
}

entry proc main()
    effects console
    ensure true
{
    call run_bytes_1();
    call run_bytes_2();
    call run_bytes_3();
    call run_bytes_4();
    call run_url();
    call run_http_request();
    call run_http_response();
    call run_limits();
}
"##;
    let checked = check_source(&temp, "runtime", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = compile_source(&temp, "runtime", source, &z3);
    let out = run(&exe);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let expected = [
        "6",
        "68c3a96c6c6f",
        "héllo",
        "invalid-utf8",
        "invalid-utf8-message",
        "aMOpbGxv",
        "68c3a96c6c6f",
        "bad-base64",
        "noncanonical-base64",
        "a%20b%2F%D1%8B",
        "a b/ы",
        "bad-percent",
        "bad-utf8-percent",
        "68c3",
        "68c321",
        "Hello",
        "bad-hex-length",
        "bad-hex-char",
        "333435",
        "0",
        "5",
        "http|example.com|8080|/a|x=1|frag",
        "https|example.com|0|/||",
        "[2001:db8::1]:8443",
        "http://example.com:8080/a?x=1#frag",
        "bad-url",
        "bad-url",
        "bad-url",
        "bad-url",
        "bad-url",
        "bad-url",
        "2",
        "hello world",
        "2",
        "empty-query-key",
        "bad-query-percent",
        "a=1&b=two%20words",
        "empty-format-key",
        "POST /deposits dry=1 Example.COM 68656c6c6f",
        "2",
        "/old",
        "68656c6c6f20776f726c64",
        "bad-request",
        "bad-request",
        "bad-request",
        "bad-request",
        "bad-request",
        "bad-request",
        "bad-request",
        "bad-request",
        "bad-request",
        "bad-request",
        "bad-request",
        "bad-request",
        "bad-request",
        "POST /dep x=1 3 abc api.local",
        "format-requires-host",
        "format-rejects-method",
        "format-rejects-header",
        "200 hello world a",
        "200 bye",
        "bad-response",
        "bad-response",
        "bad-response",
        "201 created 7 text/plain",
        "Two",
        "removed",
        "url-too-long",
        "chunk-too-large",
        "chunk-too-large",
        "too-many-chunks",
        "too-many-headers",
        "header-value-too-long",
        "wire-too-large",
        "too-many-query-params",
    ];
    assert_eq!(
        stdout_text(&out),
        expected.join("\n"),
        "unexpected runtime output"
    );
}

#[test]
fn codec_type_and_slice_errors() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "bytes_to_text_text",
            "fn bad(s: Text) -> Integer\n    ensure result >= 0\n    body match bytes_to_text(s) {\n        Ok(_) => 0,\n        Err(_) => 1\n    }\n",
            "bytes_to_text expects Bytes",
        ),
        (
            "http_parse_text",
            "fn bad(s: Text) -> Integer\n    ensure result >= 0\n    body match http_parse_request(s) {\n        Ok(_) => 0,\n        Err(_) => 1\n    }\n",
            "expects Bytes",
        ),
        (
            "length_integer",
            "fn bad(n: Integer) -> Integer\n    ensure result >= 0\n    body length(n)\n",
            "length expects",
        ),
        (
            "url_parse_integer",
            "fn bad(n: Integer) -> Integer\n    ensure result >= 0\n    body match url_parse(n) {\n        Ok(_) => 0,\n        Err(_) => 1\n    }\n",
            "url_parse expects Text",
        ),
        (
            "header_get_wrong_value",
            "fn bad(h: Map<Text, Integer>) -> Integer\n    ensure result >= 0\n    body match http_header_get(h, \"x\") {\n        Some(_) => 0,\n        None => 1\n    }\n",
            "http_header_get expects",
        ),
        (
            "concat_mixed",
            "fn bad(t: Text, b: Bytes) -> Integer\n    ensure result >= 0\n    body length(concat(t, b))\n",
            "concat expects two Text or two Bytes",
        ),
    ];
    for (name, source, needle) in cases {
        let out = check_source(&temp, name, source, &z3);
        assert!(!out.status.success(), "{name}: unexpectedly accepted");
        let err = stderr_text(&out);
        assert!(err.contains(needle), "{name}: {err}");
    }
}

#[test]
fn bytes_slice_requires_proven_bounds() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = r##"
fn bad(b: Bytes, lo: Integer, hi: Integer) -> Integer
    ensure result >= 0
    body length(slice(b, lo, hi))

entry proc main()
    effects console
    ensure true
{
    call println("bad");
}
"##;
    let out = check_source(&temp, "bad_slice", source, &z3);
    assert!(!out.status.success(), "unchecked slice bounds accepted");
    let text = format!("{} {}", stdout_text(&out), stderr_text(&out));
    assert!(
        text.contains("counterexample") || text.contains("bounds") || text.contains("definedness"),
        "{text}"
    );
}

#[test]
fn axiom_test_interprets_bytes_and_http_codecs() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = r##"
test "bytes and http codecs in interpreter" {
    assert bytes_to_hex(text_to_bytes("hi")) == "6869";
    assert length(text_to_bytes("héllo")) == 6;
    assert percent_encode("a b") == "a%20b";
    assert match percent_decode("a%20b") {
        Ok(text) => text == "a b",
        Err(_) => false
    };
    assert match bytes_from_hex("fffe") {
        Ok(bytes) => match bytes_to_text(bytes) {
            Err(message) => length(message) > 0,
            Ok(_) => false
        },
        Err(_) => false
    };
    assert match url_parse("HTTP://Example.COM:8080/a?x=1#f") {
        Ok(url) => url.host == "example.com" and url.port == 8080 and url.path == "/a" and url.query == "x=1" and url.fragment == "f",
        Err(_) => false
    };
    assert match url_parse_query("a=1&b=hello+world") {
        Ok(params) => match http_header_get(params, "b") {
            Some(value) => value == "hello world",
            None => false
        },
        Err(_) => false
    };
    let wire: Bytes = text_to_bytes("POST /dep?x=1 HTTP/1.1\r\nHost: api\r\nContent-Length: 5\r\n\r\nhello");
    assert match http_parse_request(wire) {
        Ok(req) => req.method == "POST" and req.path == "/dep" and req.query == "x=1" and length(req.body) == 5 and match bytes_to_text(req.body) {
            Ok(text) => text == "hello",
            Err(_) => false
        },
        Err(_) => false
    };
    let resp: HttpResponse = HttpResponse { status: 201, headers: map_put(map_empty(), "X-Test", "1"), body: text_to_bytes("ok") };
    assert match http_format_response(resp) {
        Ok(formatted) => match http_parse_response(formatted) {
            Ok(parsed) => parsed.status == 201 and length(parsed.body) == 2,
            Err(_) => false
        },
        Err(_) => false
    };
}
"##;
    let src = temp.file("interp.ax");
    fs::write(&src, source).unwrap();
    let out = axiom(&[
        "test",
        src.to_str().unwrap(),
        "--z3",
        &z3,
        "--no-synth",
        "--time-ms",
        "30000",
    ]);
    assert!(
        out.status.success(),
        "stdout: {}\nstderr: {}",
        stdout_text(&out),
        stderr_text(&out)
    );
}
