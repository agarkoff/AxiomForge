#![cfg(windows)]
use axiom::cache::Json;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-stage6c-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
    fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.file(name);
        fs::write(&path, source).unwrap();
        path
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

fn json(out: &Output) -> Json {
    Json::parse(&stdout_text(out)).unwrap_or_else(|e| {
        panic!(
            "invalid JSON: {e}\nstdout: {}\nstderr: {}",
            stdout_text(out),
            stderr_text(out)
        )
    })
}

fn obj<'a>(value: &'a Json, key: &str) -> &'a Json {
    match value {
        Json::Object(map) => map
            .get(key)
            .unwrap_or_else(|| panic!("missing {key} in {value:?}")),
        _ => panic!("expected object, got {value:?}"),
    }
}

fn arr(value: &Json) -> &Vec<Json> {
    match value {
        Json::Array(items) => items,
        _ => panic!("expected array, got {value:?}"),
    }
}

fn json_str(value: &Json) -> &str {
    match value {
        Json::String(s) => s,
        _ => panic!("expected string, got {value:?}"),
    }
}

const PROOF_PROGRAM: &str = r#"
proc fetch(req: NetworkRequest) -> Result<HttpResponse, NetworkError>
    effects network
    require length(req.method) > 0 and length(req.url) > 0
        and req.timeout_ms > 0 and length(req.idempotency_key) > 0
    ensure match result {
        Ok(r) => r.status >= 100 and r.status <= 599,
        Err(_) => true
    }
{
    let res: Result<HttpResponse, NetworkError> = call network_retry(req, 3);
    return res;
}

proc replay(req: NetworkRequest) -> Bool
    effects network
    require length(req.method) > 0 and length(req.url) > 0
        and req.timeout_ms > 0 and length(req.idempotency_key) > 0
    ensure result == true
{
    let first: Result<HttpResponse, NetworkError> = call network_retry(req, 3);
    let second: Result<HttpResponse, NetworkError> = call network_retry(req, 3);
    return match first {
        Ok(a) => match second {
            Ok(b) => a.status == b.status and a.body == b.body,
            Err(_) => false
        },
        Err(_) => true
    };
}
"#;

#[test]
fn network_contracts_are_proven_and_violations_rejected() {
    let Some(z3_path) = z3() else {
        return;
    };
    let temp = Temp::new();
    let good = temp.write("good.ax", PROOF_PROGRAM);
    let out = axiom(&[
        "check",
        good.to_str().unwrap(),
        "--z3",
        &z3_path,
        "--no-cache",
    ]);
    assert!(
        out.status.success(),
        "valid network program rejected: {}",
        stderr_text(&out)
    );
    let text = stdout_text(&out);
    assert!(text.contains("fetch: verified proc"), "{text}");
    assert!(text.contains("replay: verified proc"), "{text}");

    let example = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("network_client.ax");
    let out = axiom(&[
        "check",
        example.to_str().unwrap(),
        "--z3",
        &z3_path,
        "--no-cache",
    ]);
    assert!(
        out.status.success(),
        "examples/network_client.ax rejected: {}",
        stderr_text(&out)
    );

    let missing_effect = temp.write(
        "missing_effect.ax",
        "\
proc fetch_req(req: NetworkRequest) -> Result<HttpResponse, NetworkError>
    ensure true
{
    let res: Result<HttpResponse, NetworkError> = call network_request(req);
    return res;
}
",
    );
    let out = axiom(&[
        "check",
        missing_effect.to_str().unwrap(),
        "--z3",
        &z3_path,
        "--no-cache",
    ]);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("effect network is used but not declared"),
        "{err}"
    );

    let bad_precondition = temp.write(
        "bad_precondition.ax",
        "\
proc fetch_bad(req: NetworkRequest) -> Result<HttpResponse, NetworkError>
    effects network
    require length(req.method) > 0 and length(req.url) > 0 and req.timeout_ms > 0
    ensure true
{
    let res: Result<HttpResponse, NetworkError> = call network_retry(req, 3);
    return res;
}
",
    );
    let out = axiom(&[
        "check",
        bad_precondition.to_str().unwrap(),
        "--z3",
        &z3_path,
        "--no-cache",
    ]);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("precondition of network_retry"),
        "expected retry precondition failure, got: {err}"
    );

    let bad_attempts = temp.write(
        "bad_attempts.ax",
        "\
proc fetch_bad(req: NetworkRequest) -> Result<HttpResponse, NetworkError>
    effects network
    require length(req.method) > 0 and length(req.url) > 0
        and req.timeout_ms > 0 and length(req.idempotency_key) > 0
    ensure true
{
    let res: Result<HttpResponse, NetworkError> = call network_retry(req, 0);
    return res;
}
",
    );
    let out = axiom(&[
        "check",
        bad_attempts.to_str().unwrap(),
        "--z3",
        &z3_path,
        "--no-cache",
    ]);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("positive max_attempts") || err.contains("precondition of network_retry"),
        "expected max_attempts precondition failure, got: {err}"
    );

    let bad_invariant = temp.write(
        "bad_invariant.ax",
        "\
proc fetch_empty() -> Result<HttpResponse, NetworkError>
    effects network
    ensure true
{
    let req: NetworkRequest = NetworkRequest {
        method: \"GET\",
        url: \"\",
        headers: map_empty(),
        body: \"\",
        timeout_ms: 100,
        idempotency_key: \"op-1\"
    };
    let res: Result<HttpResponse, NetworkError> = call network_request(req);
    return res;
}
",
    );
    let out = axiom(&[
        "check",
        bad_invariant.to_str().unwrap(),
        "--z3",
        &z3_path,
        "--no-cache",
    ]);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("NetworkRequest") || err.contains("invariant"),
        "expected NetworkRequest invariant failure, got: {err}"
    );

    let broken_contract = temp.write(
        "broken_contract.ax",
        "\
proc bad_replay(req: NetworkRequest) -> Bool
    effects network
    require length(req.method) > 0 and length(req.url) > 0
        and req.timeout_ms > 0 and length(req.idempotency_key) > 0
    ensure result == true
{
    let first: Result<HttpResponse, NetworkError> = call network_retry(req, 3);
    let second: Result<HttpResponse, NetworkError> = call network_retry(req, 3);
    return match first {
        Ok(a) => match second {
            Ok(b) => a.status != b.status or a.body != b.body,
            Err(_) => false
        },
        Err(_) => true
    };
}
",
    );
    let out = axiom(&[
        "check",
        broken_contract.to_str().unwrap(),
        "--z3",
        &z3_path,
        "--no-cache",
    ]);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("postcondition") && err.contains("bad_replay"),
        "expected refuted idempotency postcondition, got: {err}"
    );
}

#[derive(Clone)]
enum Action {
    Respond(u16, String),
    Raw(Vec<u8>),
    Close,
    Partial,
    Malformed,
    DelayRespond(u64, u16, String),
}

struct Server {
    url: String,
    connections: Arc<Mutex<Vec<String>>>,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl Server {
    fn start(actions: Vec<Action>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let connections = Arc::new(Mutex::new(Vec::new()));
        let stop = Arc::new(AtomicBool::new(false));
        let actions = Arc::new(actions);
        let index = Arc::new(AtomicUsize::new(0));
        let connections_thread = Arc::clone(&connections);
        let stop_thread = Arc::clone(&stop);
        let handle = thread::spawn(move || {
            while !stop_thread.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_read_timeout(Some(Duration::from_millis(1000)));
                        let request = read_request(&mut stream);
                        connections_thread
                            .lock()
                            .unwrap()
                            .push(String::from_utf8_lossy(&request).into_owned());
                        let current = index.fetch_add(1, Ordering::SeqCst);
                        let action = actions
                            .get(current)
                            .cloned()
                            .unwrap_or(Action::Respond(500, "unexpected".into()));
                        match action {
                            Action::Respond(status, body) => {
                                let response = format!(
                                    "HTTP/1.1 {status} OK\r\nContent-Length: {}\r\nConnection: close\r\nX-Server: test\r\n\r\n{body}",
                                    body.len()
                                );
                                let _ = stream.write_all(response.as_bytes());
                                let _ = stream.flush();
                            }
                            Action::Raw(response) => {
                                let _ = stream.write_all(&response);
                                let _ = stream.flush();
                            }
                            Action::Close => {}
                            Action::Partial => {
                                let _ = stream.write_all(b"HTTP/1.1 200 OK\r\n");
                                let _ = stream.flush();
                            }
                            Action::Malformed => {
                                let _ = stream.write_all(b"NOTHTTP\r\n\r\n");
                                let _ = stream.flush();
                            }
                            Action::DelayRespond(delay, status, body) => {
                                thread::sleep(Duration::from_millis(delay));
                                let response = format!(
                                    "HTTP/1.1 {status} OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                    body.len()
                                );
                                let _ = stream.write_all(response.as_bytes());
                                let _ = stream.flush();
                            }
                        }
                    }
                    Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            url,
            connections,
            stop,
            handle: Some(handle),
        }
    }
    fn connections(&self) -> usize {
        self.connections.lock().unwrap().len()
    }
    fn request(&self, index: usize) -> String {
        self.connections.lock().unwrap()[index].clone()
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

fn read_request(stream: &mut TcpStream) -> Vec<u8> {
    let mut buffer = Vec::new();
    let mut chunk = [0u8; 1024];
    loop {
        match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(count) => {
                buffer.extend_from_slice(&chunk[..count]);
                if let Some(header_end) = find_bytes(&buffer, b"\r\n\r\n") {
                    let headers = String::from_utf8_lossy(&buffer[..header_end]).into_owned();
                    let content_length = headers
                        .lines()
                        .find_map(|line| {
                            let (name, value) = line.split_once(':')?;
                            if name.trim().eq_ignore_ascii_case("content-length") {
                                value.trim().parse::<usize>().ok()
                            } else {
                                None
                            }
                        })
                        .unwrap_or(0);
                    let needed = header_end + 4 + content_length;
                    if buffer.len() >= needed {
                        buffer.truncate(needed);
                        break;
                    }
                }
            }
            Err(_) => break,
        }
    }
    buffer
}

fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

const CLIENT_PROGRAM: &str = r#"
fn render(res: Result<HttpResponse, NetworkError>) -> Text
    ensure true
    body match res {
        Ok(response) => "ok:" + int_to_text(response.status) + "|" + match bytes_to_text(response.body) { Ok(t) => t, Err(_) => "bad" },
        Err(error) => match error {
            Timeout => "err:timeout",
            Unavailable => "err:unavailable",
            Protocol(message) => "err:protocol:" + message,
            LimitExceeded => "err:limit"
        }
    }

entry proc main(mode: Text, url: Text) -> Text
    effects network
    require length(url) > 0
    ensure true
{
    let request: NetworkRequest = NetworkRequest {
        method: "POST",
        url: url,
        headers: map_put(map_empty(), "X-Test", "yes"),
        body: "payload",
        timeout_ms: 100,
        idempotency_key: "op-key"
    };
    if mode == "request" {
        let res: Result<HttpResponse, NetworkError> = call network_request(request);
        return render(res);
    }
    if mode == "request-twice" {
        let first: Result<HttpResponse, NetworkError> = call network_request(request);
        let second: Result<HttpResponse, NetworkError> = call network_request(request);
        return render(first) + "|" + render(second);
    }
    if mode == "retry" {
        let res: Result<HttpResponse, NetworkError> = call network_retry(request, 3);
        return render(res);
    }
    if mode == "retry-twice" {
        let first: Result<HttpResponse, NetworkError> = call network_retry(request, 3);
        let second: Result<HttpResponse, NetworkError> = call network_retry(request, 3);
        return render(first) + "|" + render(second);
    }
    if mode == "distinct" {
        let first: Result<HttpResponse, NetworkError> = call network_request(request);
        let other: NetworkRequest = request { idempotency_key: "op-key-2" };
        let second: Result<HttpResponse, NetworkError> = call network_request(other);
        return render(first) + "|" + render(second);
    }
    if mode == "managed-host" {
        let bad: NetworkRequest = request { headers: map_put(map_empty(), "Host", "evil") };
        let res: Result<HttpResponse, NetworkError> = call network_request(bad);
        return render(res);
    }
    if mode == "managed-length" {
        let bad: NetworkRequest = request { headers: map_put(map_empty(), "Content-Length", "999") };
        let res: Result<HttpResponse, NetworkError> = call network_request(bad);
        return render(res);
    }
    if mode == "managed-connection" {
        let bad: NetworkRequest = request { headers: map_put(map_empty(), "Connection", "keep-alive") };
        let res: Result<HttpResponse, NetworkError> = call network_request(bad);
        return render(res);
    }
    return "unknown-mode";
}
"#;

fn run_exe(exe: &Path, args: &[&str], env: &[(&str, &str)]) -> String {
    let mut command = Command::new(exe);
    command.args(args);
    for (key, value) in env {
        command.env(key, value);
    }
    let out = command.output().unwrap();
    assert!(
        out.status.success(),
        "exe failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    stdout_text(&out)
}

#[test]
fn native_network_runtime_covers_request_timeout_retry_idempotency_and_limits() {
    let Some(z3_path) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source_path = temp.write("netcli.ax", CLIENT_PROGRAM);
    let exe = temp.file("netcli.exe");
    let out = axiom(&[
        "compile",
        source_path.to_str().unwrap(),
        "--z3",
        &z3_path,
        "--no-cache",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "compile failed: {}\n{}",
        stdout_text(&out),
        stderr_text(&out)
    );

    // Request/response: method, URL with query, headers and body reach the server.
    let server = Server::start(vec![Action::Respond(201, "created".into())]);
    let result = run_exe(
        &exe,
        &["request", &format!("{}/items?x=1", server.url)],
        &[],
    );
    assert_eq!(result, "ok:201|created");
    assert_eq!(server.connections(), 1);
    let raw = server.request(0);
    assert!(raw.starts_with("POST /items?x=1 HTTP/1.1\r\n"), "{raw}");
    assert!(raw.contains("\r\nX-Test: yes\r\n"), "{raw}");
    assert!(raw.ends_with("\r\n\r\npayload"), "{raw}");
    drop(server);

    // Hostname URLs go through the cached, deadline-bounded DNS resolver.
    let server = Server::start(vec![Action::Respond(200, "named".into())]);
    let named_url = server.url.replace("127.0.0.1", "localhost");
    assert_eq!(
        run_exe(&exe, &["request", &format!("{named_url}/named")], &[]),
        "ok:200|named"
    );
    assert_eq!(server.connections(), 1);
    drop(server);

    // Time limit: delayed response is reported as a typed Timeout.
    let server = Server::start(vec![Action::DelayRespond(250, 200, "late".into())]);
    let result = run_exe(&exe, &["request", &format!("{}/slow", server.url)], &[]);
    assert_eq!(result, "err:timeout");
    drop(server);

    // Partial failure: a truncated response and an abrupt close are Unavailable.
    let server = Server::start(vec![Action::Partial]);
    assert_eq!(
        run_exe(&exe, &["request", &format!("{}/partial", server.url)], &[]),
        "err:unavailable"
    );
    drop(server);
    let server = Server::start(vec![Action::Close]);
    assert_eq!(
        run_exe(&exe, &["request", &format!("{}/closed", server.url)], &[]),
        "err:unavailable"
    );
    drop(server);

    // Protocol failure is typed and not retried.
    let server = Server::start(vec![Action::Malformed]);
    let result = run_exe(&exe, &["retry", &format!("{}/bad", server.url)], &[]);
    assert!(result.starts_with("err:protocol:"), "{result}");
    assert_eq!(server.connections(), 1);
    drop(server);

    // Chunked responses are rejected as a typed protocol error instead of
    // being returned with the chunk framing as body.
    let server = Server::start(vec![Action::Raw(
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n5\r\nhello\r\n0\r\n\r\n".to_vec(),
    )]);
    let result = run_exe(&exe, &["request", &format!("{}/chunked", server.url)], &[]);
    assert!(result.contains("chunked"), "{result}");
    assert!(result.starts_with("err:protocol:"), "{result}");
    drop(server);

    // Interim 1xx responses are skipped and the final response is returned.
    let server = Server::start(vec![Action::Raw(
        b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok"
            .to_vec(),
    )]);
    assert_eq!(
        run_exe(&exe, &["request", &format!("{}/interim", server.url)], &[]),
        "ok:200|ok"
    );
    drop(server);
    let server = Server::start(vec![Action::Raw(
        b"HTTP/1.1 103 Early Hints\r\nLink: </x>\r\n\r\nHTTP/1.1 201 Created\r\nContent-Length: 4\r\n\r\ndone"
            .to_vec(),
    )]);
    assert_eq!(
        run_exe(&exe, &["request", &format!("{}/hints", server.url)], &[]),
        "ok:201|done"
    );
    drop(server);
    // 101 Switching Protocols cannot be handled by this client.
    let server = Server::start(vec![Action::Raw(
        b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n\r\n".to_vec(),
    )]);
    let result = run_exe(&exe, &["request", &format!("{}/upgrade", server.url)], &[]);
    assert!(result.starts_with("err:protocol:"), "{result}");
    drop(server);

    // Duplicate Content-Length headers are rejected.
    let server = Server::start(vec![Action::Raw(
        b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\nok".to_vec(),
    )]);
    let result = run_exe(&exe, &["request", &format!("{}/dup", server.url)], &[]);
    assert!(
        result.starts_with("err:protocol:") && result.contains("Content-Length"),
        "{result}"
    );
    drop(server);
    let server = Server::start(vec![Action::Raw(
        b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 5\r\n\r\nhello".to_vec(),
    )]);
    let result = run_exe(&exe, &["request", &format!("{}/dup2", server.url)], &[]);
    assert!(result.starts_with("err:protocol:"), "{result}");
    drop(server);

    // Caller supplied framing headers are rejected before a socket is opened.
    for mode in ["managed-host", "managed-length", "managed-connection"] {
        let server = Server::start(vec![Action::Respond(200, "never".into())]);
        let result = run_exe(&exe, &[mode, &format!("{}/{mode}", server.url)], &[]);
        assert!(
            result.starts_with("err:protocol:") && result.contains("managed by the HTTP client"),
            "{mode}: {result}"
        );
        assert_eq!(server.connections(), 0, "{mode}");
        drop(server);
    }

    // Retry: an unavailable first attempt is followed by a successful one and
    // the success is cached by idempotency key, so the replay opens no socket.
    let server = Server::start(vec![
        Action::Close,
        Action::Respond(200, "recovered".into()),
        Action::Respond(500, "must-not-be-called".into()),
    ]);
    let result = run_exe(
        &exe,
        &["retry-twice", &format!("{}/retry", server.url)],
        &[],
    );
    assert_eq!(result, "ok:200|recovered|ok:200|recovered");
    assert_eq!(server.connections(), 2);
    drop(server);

    // Retry budget: at most max_attempts (3) attempts are made.
    let server = Server::start(vec![Action::Close, Action::Close, Action::Close]);
    assert_eq!(
        run_exe(&exe, &["retry", &format!("{}/exhausted", server.url)], &[]),
        "err:unavailable"
    );
    assert_eq!(server.connections(), 3);
    drop(server);

    // Single request caching with a non-empty idempotency key.
    let server = Server::start(vec![
        Action::Respond(200, "cached".into()),
        Action::Respond(500, "must-not-be-called".into()),
    ]);
    let result = run_exe(
        &exe,
        &["request-twice", &format!("{}/cached", server.url)],
        &[],
    );
    assert_eq!(result, "ok:200|cached|ok:200|cached");
    assert_eq!(server.connections(), 1);
    drop(server);

    // Resource limit: response body size.
    let server = Server::start(vec![Action::Respond(200, "0123456789".into())]);
    let result = run_exe(
        &exe,
        &["request", &format!("{}/big", server.url)],
        &[("AXIOM_NETWORK_MAX_RESPONSE_BYTES", "4")],
    );
    assert_eq!(result, "err:limit");
    drop(server);

    // Resource limit: header count.
    let server = Server::start(vec![Action::Respond(200, "ok".into())]);
    let result = run_exe(
        &exe,
        &["request", &format!("{}/headers", server.url)],
        &[("AXIOM_NETWORK_MAX_HEADERS", "1")],
    );
    assert_eq!(result, "err:limit");
    drop(server);

    // Resource limit: total requests per process; the second distinct request
    // is rejected before touching the network.
    let server = Server::start(vec![
        Action::Respond(200, "first".into()),
        Action::Respond(200, "second".into()),
    ]);
    let result = run_exe(
        &exe,
        &["distinct", &format!("{}/limit", server.url)],
        &[("AXIOM_NETWORK_MAX_REQUESTS", "1")],
    );
    assert_eq!(result, "ok:200|first|err:limit");
    assert_eq!(server.connections(), 1);
    drop(server);
}

#[test]
fn network_provider_tests_and_reports_are_reproducible() {
    let example = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("network_client.ax");
    let first = axiom(&[
        "test",
        example.to_str().unwrap(),
        "--format=json",
        "--no-cache",
    ]);
    assert!(
        first.status.success(),
        "example tests failed: {}",
        stderr_text(&first)
    );
    let document = json(&first);
    assert_eq!(json_str(obj(&document, "schema")), "axiom.test.v1");
    assert_eq!(json_str(obj(&document, "status")), "passed");
    let tests = arr(obj(&document, "tests"));
    assert_eq!(tests.len(), 4);
    let retry_test = &tests[0];
    assert_eq!(
        json_str(obj(obj(retry_test, "provided"), "network")),
        "Network"
    );
    let observed = obj(retry_test, "observed");
    assert_eq!(json_str(obj(observed, "network_idempotent_hits")), "1");
    assert_eq!(json_str(obj(observed, "network_remaining")), "0");
    let attempts = arr(obj(observed, "network_attempts"));
    assert_eq!(attempts.len(), 2);
    assert!(json_str(&attempts[0]).ends_with("err:timeout"));
    assert!(json_str(&attempts[1]).ends_with("ok:200"));
    let second = axiom(&[
        "test",
        example.to_str().unwrap(),
        "--format=json",
        "--no-cache",
    ]);
    assert!(second.status.success());
    assert_eq!(
        stdout_text(&first),
        stdout_text(&second),
        "network test report with provider must be deterministic"
    );

    let temp = Temp::new();

    // Script exhaustion is a test failure, not a silent success.
    let exhausted = temp.write(
        "exhausted.ax",
        "\
test \"empty network script fails\" effects network {
    let net: std.test.Network = std.test.Network.new(list_empty());
    provide { network => net } {
        let req: NetworkRequest = NetworkRequest {
            method: \"GET\",
            url: \"http://service.local/x\",
            headers: map_empty(),
            body: \"\",
            timeout_ms: 100,
            idempotency_key: \"op-1\"
        };
        let res: Result<HttpResponse, NetworkError> = call network_request(req);
        assert (match res { Ok(_) => false, Err(_) => false });
    }
}
",
    );
    let out = axiom(&[
        "test",
        exhausted.to_str().unwrap(),
        "--format=json",
        "--no-cache",
    ]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr_text(&out));
    let document = json(&out);
    assert_eq!(json_str(obj(&document, "status")), "failed");
    let diagnostic = &arr(obj(&arr(obj(&document, "tests"))[0], "diagnostics"))[0];
    assert!(
        json_str(obj(diagnostic, "message")).contains("script exhausted"),
        "{diagnostic:?}"
    );

    // Precondition violation in a test body is reported with exit code 3.
    let missing_key = temp.write(
        "missing_key.ax",
        "\
proc retry_without_key(url: Text) -> Result<HttpResponse, NetworkError>
    effects network
    require length(url) > 0
    ensure true
{
    let req: NetworkRequest = NetworkRequest {
        method: \"GET\",
        url: url,
        headers: map_empty(),
        body: \"\",
        timeout_ms: 100,
        idempotency_key: \"\"
    };
    let res: Result<HttpResponse, NetworkError> = call network_retry(req, 3);
    return res;
}

test \"network_retry needs an idempotency key\" effects network {
    let net: std.test.Network = std.test.Network.new(list_empty());
    provide { network => net } {
        let res: Result<HttpResponse, NetworkError> =
            call retry_without_key(\"http://service.local/x\");
        assert (match res { Ok(_) => false, Err(_) => false });
    }
}
",
    );
    let out = axiom(&[
        "test",
        missing_key.to_str().unwrap(),
        "--format=json",
        "--no-cache",
    ]);
    assert_eq!(out.status.code(), Some(3), "{}", stderr_text(&out));
    let document = json(&out);
    assert_eq!(json_str(obj(&document, "status")), "failed");

    // Real network fallback in `axiom test` when no provider is bound.
    let server = Server::start(vec![Action::Respond(200, "real".into())]);
    let real = temp.write(
        "real.ax",
        &format!(
            "\
test \"real evaluator network call\" effects network {{
    let req: NetworkRequest = NetworkRequest {{
        method: \"GET\",
        url: \"{}/real\",
        headers: map_empty(),
        body: \"\",
        timeout_ms: 500,
        idempotency_key: \"real-op\"
    }};
    let res: Result<HttpResponse, NetworkError> = call network_request(req);
    assert (match res {{ Ok(r) => r.status == 200 and r.body == text_to_bytes(\"real\"), Err(_) => false }});
}}
",
            server.url
        ),
    );
    let out = axiom(&[
        "test",
        real.to_str().unwrap(),
        "--format=json",
        "--no-cache",
    ]);
    assert!(
        out.status.success(),
        "real evaluator network test failed: {}\n{}",
        stdout_text(&out),
        stderr_text(&out)
    );
    assert_eq!(server.connections(), 1);
}
