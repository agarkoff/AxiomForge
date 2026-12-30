#![cfg(windows)]
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-stage6b1-{}-{}",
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

fn compile_service(temp: &Temp, name: &str, source: &str, z3: &str) -> PathBuf {
    let src = temp.file(&format!("{name}.ax"));
    fs::write(&src, source).unwrap();
    let exe = temp.file(&format!("{name}.exe"));
    let out = axiom(&[
        "compile",
        src.to_str().unwrap(),
        "--z3",
        z3,
        "--time-ms",
        "60000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{name}: {}", stderr_text(&out));
    exe
}

fn check_source_error(temp: &Temp, name: &str, source: &str, z3: &str) -> String {
    let src = temp.file(&format!("{name}.ax"));
    fs::write(&src, source).unwrap();
    let out = axiom(&[
        "check",
        src.to_str().unwrap(),
        "--z3",
        z3,
        "--time-ms",
        "30000",
    ]);
    if out.status.success() {
        return String::new();
    }
    format!("{} {}", stdout_text(&out), stderr_text(&out))
}

struct Service {
    child: Child,
    addr: String,
}
impl Service {
    fn start(exe: &Path, data: &Path, mode: &str, env: &[(&str, &str)]) -> Self {
        let mut command = Command::new(exe);
        command
            .arg(mode)
            .env("AXIOM_SERVICE_DATA", data)
            .env("AXIOM_SERVICE_ADDR", "127.0.0.1:0")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for (key, value) in env {
            command.env(key, value);
        }
        let mut child = command.spawn().unwrap();
        let stdout = child.stdout.take().unwrap();
        let mut reader = BufReader::new(stdout);
        let mut line = String::new();
        reader.read_line(&mut line).unwrap();
        let addr = line
            .trim()
            .strip_prefix("listening ")
            .unwrap_or_else(|| panic!("service did not report listening address: {line:?}"))
            .to_string();
        Self { child, addr }
    }
    fn stop(mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
impl Drop for Service {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn http_request(addr: &str, method: &str, path: &str, body: Option<&str>) -> (u16, String) {
    let mut stream = TcpStream::connect(addr).unwrap();
    let body = body.unwrap_or("");
    let request = format!(
        "{method} {path} HTTP/1.1\r\nHost: {addr}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    );
    stream.write_all(request.as_bytes()).unwrap();
    let mut response = String::new();
    stream.read_to_string(&mut response).unwrap();
    let (headers, body) = response.split_once("\r\n\r\n").unwrap_or((&response, ""));
    let status = headers
        .split_whitespace()
        .nth(1)
        .and_then(|code| code.parse::<u16>().ok())
        .unwrap_or(0);
    (status, body.to_string())
}

fn invoke(addr: &str, key: &str, op_id: &str, event: &str) -> (u16, String) {
    let body = format!("{{\"key\":{key},\"op_id\":\"{op_id}\",\"event\":{event}}}");
    http_request(addr, "POST", "/invoke", Some(&body))
}

fn json_number(text: &str, key: &str) -> Option<i64> {
    let needle = format!("\"{key}\":");
    let start = text.find(&needle)? + needle.len();
    let rest = &text[start..];
    let digits: String = rest
        .trim_start_matches('"')
        .chars()
        .take_while(|ch| ch.is_ascii_digit() || *ch == '-')
        .collect();
    digits.parse().ok()
}

fn rich_service_source() -> &'static str {
    r#"
record State {
    items: List<Integer>,
    meta: Map<Text, Integer>,
    flag: Option<Bool>,
    outcome: Result<Integer, Text>,
    owner: Integer,
    invariant owner >= 0
}

enum Event {
    Put(Text, Integer),
    SetFlag(Option<Bool>),
    Check(Result<Integer, Text>)
}

enum Effect {
    Echo(Text),
    Notice(Integer)
}

record Transition {
    state: Option<State>,
    effects: List<Effect>
}

proc handle(state: Option<State>, event: Event) -> Transition
    ensure true
{
    return match state {
        None => Transition {
            state: Some(State {
                items: list_singleton(0),
                meta: map_put(map_empty(), "init", 1),
                flag: None,
                outcome: Ok(0),
                owner: 1
            }),
            effects: list_singleton(Effect::Echo("created"))
        },
        Some(s) => match event {
            Put(key, value) => Transition {
                state: Some(State {
                    items: list_append(s.items, list_singleton(value)),
                    meta: map_put(s.meta, key, value),
                    flag: s.flag,
                    outcome: s.outcome,
                    owner: s.owner
                }),
                effects: list_singleton(Effect::Echo(key))
            },
            SetFlag(flag) => Transition {
                state: Some(State {
                    items: s.items,
                    meta: s.meta,
                    flag: flag,
                    outcome: s.outcome,
                    owner: s.owner
                }),
                effects: list_singleton(Effect::Notice(1))
            },
            Check(outcome) => Transition {
                state: Some(State {
                    items: s.items,
                    meta: s.meta,
                    flag: s.flag,
                    outcome: outcome,
                    owner: s.owner
                }),
                effects: list_singleton(Effect::Notice(2))
            }
        }
    };
}

service RichService {
    handler: handle
    key: Text
}
"#
}

#[test]
fn service_abi_supports_records_enums_option_result_list_and_map() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_service(&temp, "rich", rich_service_source(), &z3);
    let data = temp.file("rich-store.json");
    let service = Service::start(&exe, &data, "api", &[]);
    let addr = service.addr.clone();

    let (status, body) = invoke(&addr, "\"acct-1\"", "op-create", "{\"Put\":[\"a\",5]}");
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"status\":\"applied\""), "{body}");
    assert!(body.contains("\"items\":[0]"), "{body}");
    assert!(body.contains("\"meta\":[[\"init\",1]]"), "{body}");
    assert!(body.contains("\"flag\":null"), "{body}");
    assert!(body.contains("\"outcome\":{\"Ok\":0}"), "{body}");
    assert!(body.contains("\"Echo\":[\"created\"]"), "{body}");

    let (status, body) = invoke(&addr, "\"acct-1\"", "op-put", "{\"Put\":[\"a\",5]}");
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"items\":[0,5]"), "{body}");
    assert!(body.contains("\"meta\":[[\"init\",1],[\"a\",5]]"), "{body}");

    let (status, body) = invoke(&addr, "\"acct-1\"", "op-flag", "{\"SetFlag\":[true]}");
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"flag\":true"), "{body}");

    let (status, body) = invoke(&addr, "\"acct-1\"", "op-flag-none", "{\"SetFlag\":[null]}");
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"flag\":null"), "{body}");

    let (status, body) = invoke(
        &addr,
        "\"acct-1\"",
        "op-check-err",
        "{\"Check\":[{\"Err\":\"bad\"}]}",
    );
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"outcome\":{\"Err\":\"bad\"}"), "{body}");

    let (status, body) = http_request(&addr, "GET", "/state/acct-1", None);
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"items\":[0,5]"), "{body}");

    let (status, body) = invoke(&addr, "\"acct-1\"", "op-bad", "{\"Put\":[\"a\"]}");
    assert_eq!(status, 400, "{body}");
    assert!(body.contains("invalid event"), "{body}");
}

#[test]
fn service_declaration_rejects_unsupported_types_and_bad_shapes() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let array_state = r#"
record State { xs: Array<Integer> }
enum Event { Go }
enum Effect { Done }
record Transition { state: Option<State>, effects: List<Effect> }
proc handle(state: Option<State>, event: Event) -> Transition
    ensure true
{
    return Transition { state: state, effects: list_empty() };
}
service Bad { handler: handle key: Integer }
"#;
    let error = check_source_error(&temp, "array_state", array_state, &z3);
    assert!(error.contains("unsupported service state type"), "{error}");

    let wrong_transition = r#"
record State { n: Integer, invariant n >= 0 }
enum Event { Go }
enum Effect { Done }
record Transition { state: State, effects: List<Effect> }
proc handle(state: Option<State>, event: Event) -> Transition
    ensure true
{
    return Transition { state: State { n: 0 }, effects: list_empty() };
}
service Bad { handler: handle key: Integer }
"#;
    let error = check_source_error(&temp, "wrong_transition", wrong_transition, &z3);
    assert!(error.contains("transition.state"), "{error}");

    let entry_and_service = r#"
record State { n: Integer, invariant n >= 0 }
enum Event { Go }
enum Effect { Done }
record Transition { state: Option<State>, effects: List<Effect> }
proc handle(state: Option<State>, event: Event) -> Transition
    ensure true
{
    return Transition { state: state, effects: list_empty() };
}
service Bad { handler: handle key: Integer }
entry fn main() -> Integer
    ensure result == 0
    body 0
"#;
    let error = check_source_error(&temp, "entry_conflict", entry_and_service, &z3);
    assert!(
        error.contains("service module cannot also declare entry"),
        "{error}"
    );

    let missing_handler = r#"
record State { n: Integer, invariant n >= 0 }
enum Event { Go }
enum Effect { Done }
record Transition { state: Option<State>, effects: List<Effect> }
service Bad { handler: nope key: Integer }
"#;
    let error = check_source_error(&temp, "missing_handler", missing_handler, &z3);
    assert!(error.contains("unknown handler nope"), "{error}");
}

#[test]
fn deposit_service_idempotency_concurrency_recovery_and_delivery() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("prototype/deposits/service.ax"),
    )
    .unwrap();
    let exe = compile_service(&temp, "deposit", &source, &z3);
    let data = temp.file("deposit-store.json");
    let effects = temp.file("effects.jsonl");

    let service = Service::start(&exe, &data, "api", &[]);
    let addr = service.addr.clone();

    let (status, body) = invoke(&addr, "1", "open-1", "{\"Open\":[7,1000]}");
    assert_eq!(status, 200, "{body}");
    assert!(
        body.contains("\"state\":{\"owner\":7,\"balance\":1000,\"status\":0}"),
        "{body}"
    );

    let (_, replay) = invoke(&addr, "1", "open-1", "{\"Open\":[7,1000]}");
    assert!(replay.contains("\"status\":\"replayed\""), "{replay}");
    assert!(replay.contains("\"replayed\":true"), "{replay}");
    assert!(replay.contains("\"balance\":1000"), "{replay}");

    let mut handles = vec![];
    for worker in 0..8u32 {
        let addr = addr.clone();
        handles.push(thread::spawn(move || {
            for step in 0..5u32 {
                let op = format!("topup-{worker}-{step}");
                let (status, body) = invoke(&addr, "1", &op, "{\"TopUp\":[5]}");
                assert_eq!(status, 200, "{body}");
                assert!(body.contains("\"status\":\"applied\""), "{body}");
            }
        }));
    }
    for handle in handles {
        handle.join().unwrap();
    }

    let mut handles = vec![];
    for _worker in 0..16u32 {
        let addr = addr.clone();
        handles.push(thread::spawn(move || {
            let (status, body) = invoke(&addr, "1", "same-withdraw", "{\"Withdraw\":[10]}");
            assert_eq!(status, 200, "{body}");
            body
        }));
    }
    let responses: Vec<String> = handles.into_iter().map(|h| h.join().unwrap()).collect();
    let applied = responses
        .iter()
        .filter(|body| body.contains("\"status\":\"applied\""))
        .count();
    let replayed = responses
        .iter()
        .filter(|body| body.contains("\"status\":\"replayed\""))
        .count();
    assert_eq!(applied, 1, "{responses:?}");
    assert_eq!(replayed, 15, "{responses:?}");

    // 1000 + 40 * 5 - 10 = 1190
    let (_, state) = http_request(&addr, "GET", "/state/1", None);
    assert!(state.contains("\"balance\":1190"), "{state}");

    let (status, body) = invoke(&addr, "1", "too-much", "{\"Withdraw\":[999999]}");
    assert_eq!(status, 200, "{body}");
    assert!(
        body.contains("\"Reply\":[\"insufficient_funds\"]"),
        "{body}"
    );
    assert!(body.contains("\"effect_ids\":[]"), "{body}");
    let (_, state) = http_request(&addr, "GET", "/state/1", None);
    assert!(state.contains("\"balance\":1190"), "{state}");

    let (status, body) = invoke(&addr, "1", "close-1", "{\"Close\":[]}");
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"Closed\":[1190]"), "{body}");
    let (_, body) = invoke(&addr, "1", "topup-closed", "{\"TopUp\":[5]}");
    assert!(body.contains("\"Reply\":[\"deposit_closed\"]"), "{body}");

    let (_, stats_before) = http_request(&addr, "GET", "/stats", None);
    let effects_total = json_number(&stats_before, "effects_total").unwrap();
    let pending_before = json_number(&stats_before, "effects_pending").unwrap();
    assert_eq!(effects_total, 1 + 40 + 1 + 1, "{stats_before}");
    assert_eq!(pending_before, effects_total, "{stats_before}");
    let operations_before = json_number(&stats_before, "operations").unwrap();
    service.stop();

    // Restart from the durable snapshot: state, idempotency record and pending
    // outbox must survive a process restart.
    let service = Service::start(&exe, &data, "api", &[]);
    let addr = service.addr.clone();
    let (_, state) = http_request(&addr, "GET", "/state/1", None);
    assert!(state.contains("\"balance\":0"), "{state}");
    assert!(state.contains("\"status\":1"), "{state}");
    let (_, replay) = invoke(&addr, "1", "open-1", "{\"Open\":[7,1000]}");
    assert!(replay.contains("\"status\":\"replayed\""), "{replay}");
    assert!(replay.contains("\"balance\":1000"), "{replay}");
    let (_, stats) = http_request(&addr, "GET", "/stats", None);
    assert_eq!(
        json_number(&stats, "operations").unwrap(),
        operations_before,
        "{stats}"
    );
    service.stop();

    let publish = Command::new(&exe)
        .args(["publisher", "--once"])
        .env("AXIOM_SERVICE_DATA", &data)
        .env("AXIOM_EFFECT_SINK", &effects)
        .output()
        .unwrap();
    assert!(
        publish.status.success(),
        "{} {}",
        stdout_text(&publish),
        stderr_text(&publish)
    );
    assert!(
        stdout_text(&publish).contains("\"delivered\":43"),
        "{publish:?}"
    );
    let log = fs::read_to_string(&effects).unwrap();
    let lines: Vec<&str> = log.lines().collect();
    assert_eq!(lines.len(), 43);
    assert!(
        lines[0].contains("\"effect_id\":\"effect-0\""),
        "{}",
        lines[0]
    );
    assert!(lines[0].contains("\"Opened\":[1000]"), "{}", lines[0]);
    assert!(
        lines.last().unwrap().contains("\"Closed\":[1190]"),
        "{:?}",
        lines.last()
    );

    let publish_again = Command::new(&exe)
        .args(["publisher", "--once"])
        .env("AXIOM_SERVICE_DATA", &data)
        .env("AXIOM_EFFECT_SINK", &effects)
        .output()
        .unwrap();
    assert!(publish_again.status.success());
    assert!(stdout_text(&publish_again).contains("\"delivered\":0"));
    assert_eq!(fs::read_to_string(&effects).unwrap().lines().count(), 43);
}

#[test]
fn service_abi_enforces_bounded_integer_domains_in_events_and_keys() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = r#"
record State {
    n: Integer,
    invariant n >= 0
}

enum Event {
    Add(Integer[1..10]),
    Ping
}

enum Effect {
    Reply(Text)
}

record Transition {
    state: Option<State>,
    effects: List<Effect>
}

proc handle(state: Option<State>, event: Event) -> Transition
    ensure true
{
    return Transition { state: state, effects: list_singleton(Effect::Reply("ok")) };
}

service Bounded {
    handler: handle
    key: Integer[1..2]
}
"#;
    let exe = compile_service(&temp, "bounded", source, &z3);
    let data = temp.file("bounded-store.json");
    let service = Service::start(&exe, &data, "api", &[]);
    let addr = service.addr.clone();

    let (status, body) = invoke(&addr, "1", "op-valid", "{\"Add\":[5]}");
    assert_eq!(status, 200, "{body}");

    let (status, body) = invoke(&addr, "3", "op-bad-key", "{\"Add\":[5]}");
    assert_eq!(status, 400, "{body}");
    assert!(body.contains("invalid key"), "{body}");

    let (status, body) = invoke(&addr, "1", "op-high", "{\"Add\":[11]}");
    assert_eq!(status, 400, "{body}");
    assert!(body.contains("invalid event"), "{body}");

    let (status, body) = invoke(&addr, "1", "op-low", "{\"Add\":[0]}");
    assert_eq!(status, 400, "{body}");
    assert!(body.contains("invalid event"), "{body}");

    let (status, body) = invoke(&addr, "1", "op-ping", "{\"Ping\":[]}");
    assert_eq!(status, 200, "{body}");
}

#[test]
fn service_rejects_wrong_payload_for_reserved_reply_effect() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = r#"
record State { n: Integer, invariant n >= 0 }
enum Event { Ping }
enum Effect { Reply(Integer) }
record Transition { state: Option<State>, effects: List<Effect> }
proc handle(state: Option<State>, event: Event) -> Transition
    ensure true
{
    return Transition { state: state, effects: list_singleton(Effect::Reply(1)) };
}
service Bad { handler: handle key: Integer }
"#;
    let error = check_source_error(&temp, "bad_reply", source, &z3);
    assert!(error.contains("reserved effect Reply"), "{error}");
}

#[test]
fn concurrent_api_and_publisher_processes_share_store_without_lost_updates() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("prototype/deposits/service.ax"),
    )
    .unwrap();
    let exe = compile_service(&temp, "deposit", &source, &z3);
    let data = temp.file("deposit-store.json");
    let effects = temp.file("effects.jsonl");
    let service = Service::start(&exe, &data, "api", &[]);
    let addr = service.addr.clone();

    let mut publisher = Command::new(&exe)
        .arg("publisher")
        .env("AXIOM_SERVICE_DATA", &data)
        .env("AXIOM_EFFECT_SINK", &effects)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    thread::sleep(Duration::from_millis(250));

    let (status, body) = invoke(&addr, "1", "open-pub", "{\"Open\":[7,500]}");
    assert_eq!(status, 200, "{body}");
    let deadline = Instant::now() + Duration::from_secs(8);
    loop {
        let delivered = fs::read_to_string(&effects)
            .map(|text| text.lines().count())
            .unwrap_or(0);
        if delivered >= 1 {
            break;
        }
        if Instant::now() > deadline {
            let _ = publisher.kill();
            let _ = publisher.wait();
            panic!("publisher did not deliver effect from concurrently running API");
        }
        thread::sleep(Duration::from_millis(50));
    }
    let _ = publisher.kill();
    let _ = publisher.wait();

    let (_, state) = http_request(&addr, "GET", "/state/1", None);
    assert!(state.contains("\"balance\":500"), "{state}");
    let (status, body) = invoke(&addr, "1", "topup-pub", "{\"TopUp\":[25]}");
    assert_eq!(status, 200, "{body}");
    let (_, state) = http_request(&addr, "GET", "/state/1", None);
    assert!(state.contains("\"balance\":525"), "{state}");
}

#[test]
fn service_consumer_role_reuses_idempotency() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_service(
        &temp,
        "deposit",
        &fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("prototype/deposits/service.ax"),
        )
        .unwrap(),
        &z3,
    );
    let data = temp.file("consumer-store.json");
    let input = "{\"key\":3,\"op_id\":\"evt-1\",\"event\":{\"Open\":[9,100]}}\n{\"key\":3,\"op_id\":\"evt-1\",\"event\":{\"Open\":[9,100]}}\n{\"key\":3,\"op_id\":\"evt-2\",\"event\":{\"TopUp\":[25]}}\n";
    let mut child = Command::new(&exe)
        .arg("consumer")
        .env("AXIOM_SERVICE_DATA", &data)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{}", stderr_text(&output));
    let lines: Vec<String> = stdout_text(&output).lines().map(str::to_string).collect();
    assert_eq!(lines.len(), 3);
    assert!(lines[0].contains("\"status\":\"applied\""), "{}", lines[0]);
    assert!(lines[1].contains("\"status\":\"replayed\""), "{}", lines[1]);
    assert!(lines[2].contains("\"balance\":125"), "{}", lines[2]);
}
