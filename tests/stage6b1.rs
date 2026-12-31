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
    assert!(body.contains("\"Closed\":[7,1190]"), "{body}");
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
        lines[0].contains("\"effect_id\":\"effect-DepositService-1-0\""),
        "{}",
        lines[0]
    );
    assert!(lines[0].contains("\"Opened\":[7,1000]"), "{}", lines[0]);
    assert!(
        lines.last().unwrap().contains("\"Closed\":[7,1190]"),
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

fn postgres_url() -> Option<String> {
    std::env::var("AXIOM_TEST_POSTGRES_URL")
        .ok()
        .filter(|url| !url.is_empty())
}

fn unique_namespace() -> String {
    format!(
        "t{}_{}",
        std::process::id(),
        COUNTER.fetch_add(1, Ordering::Relaxed)
    )
}

fn compile_deposit_service(temp: &Temp, z3: &str) -> PathBuf {
    let source = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("prototype/deposits/service.ax"),
    )
    .unwrap();
    compile_service(temp, "deposit_pg", &source, z3)
}

fn postgres_env<'a>(url: &'a str, namespace: &'a str) -> Vec<(&'static str, &'a str)> {
    vec![
        ("AXIOM_SERVICE_BACKEND", "postgres"),
        ("DATABASE_URL", url),
        ("AXIOM_SERVICE_NAMESPACE", namespace),
    ]
}

#[test]
#[ignore = "requires PostgreSQL: set AXIOM_TEST_POSTGRES_URL"]
fn postgres_backend_shared_by_replicas_is_durable_and_delivers_outbox() {
    let z3 = z3().expect("set AXIOM_Z3 to the solver executable");
    let url = postgres_url().expect("set AXIOM_TEST_POSTGRES_URL to a PostgreSQL URL");
    let temp = Temp::new();
    let exe = compile_deposit_service(&temp, &z3);
    let namespace = unique_namespace();
    let env = postgres_env(&url, &namespace);

    let first = Service::start(&exe, &temp.file("unused.json"), "api", &env);
    let second = Service::start(&exe, &temp.file("unused.json"), "api", &env);
    let addr1 = first.addr.clone();
    let addr2 = second.addr.clone();

    let (status, body) = invoke(&addr1, "1", "pg-open", "{\"Open\":[7,1000]}");
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"status\":\"applied\""), "{body}");

    let mut handles = vec![];
    for worker in 0..8u32 {
        for step in 0..5u32 {
            let addr = if (worker + step) % 2 == 0 {
                addr1.clone()
            } else {
                addr2.clone()
            };
            handles.push(thread::spawn(move || {
                let op = format!("pg-topup-{worker}-{step}");
                let (status, body) = invoke(&addr, "1", &op, "{\"TopUp\":[5]}");
                assert_eq!(status, 200, "{body}");
                assert!(body.contains("\"status\":\"applied\""), "{body}");
            }));
        }
    }
    for handle in handles {
        handle.join().unwrap();
    }

    let mut handles = vec![];
    for worker in 0..16u32 {
        let addr = if worker % 2 == 0 {
            addr1.clone()
        } else {
            addr2.clone()
        };
        handles.push(thread::spawn(move || {
            let (status, body) = invoke(&addr, "1", "pg-same-withdraw", "{\"Withdraw\":[10]}");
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

    for addr in [&addr1, &addr2] {
        let (status, state) = http_request(addr, "GET", "/state/1", None);
        assert_eq!(status, 200, "{state}");
        assert!(state.contains("\"balance\":1190"), "{state}");
    }
    let (status, conflict) = invoke(&addr2, "2", "pg-open", "{\"Open\":[9,50]}");
    assert_eq!(status, 409, "{conflict}");
    assert!(conflict.contains("op_id"), "{conflict}");
    let (_, state2) = http_request(&addr2, "GET", "/state/2", None);
    assert!(state2.contains("\"state\":null"), "{state2}");

    let (_, stats) = http_request(&addr1, "GET", "/stats", None);
    assert_eq!(json_number(&stats, "effects_total"), Some(42), "{stats}");
    assert_eq!(json_number(&stats, "effects_pending"), Some(42), "{stats}");
    assert_eq!(json_number(&stats, "operations"), Some(42), "{stats}");
    assert_eq!(json_number(&stats, "applied"), Some(42), "{stats}");
    assert_eq!(json_number(&stats, "replayed"), Some(15), "{stats}");
    first.stop();
    second.stop();

    // A new process sees the committed aggregate and idempotency record after
    // both replicas were killed, and pending effects survived in the outbox.
    let surviving = Service::start(&exe, &temp.file("unused.json"), "api", &env);
    let addr3 = surviving.addr.clone();
    let (_, state) = http_request(&addr3, "GET", "/state/1", None);
    assert!(state.contains("\"balance\":1190"), "{state}");
    let (status, replay) = invoke(&addr3, "1", "pg-open", "{\"Open\":[7,1000]}");
    assert_eq!(status, 200, "{replay}");
    assert!(replay.contains("\"status\":\"replayed\""), "{replay}");
    let (_, stats) = http_request(&addr3, "GET", "/stats", None);
    assert_eq!(json_number(&stats, "operations"), Some(42), "{stats}");
    surviving.stop();

    let effects = temp.file("pg-effects.jsonl");
    let publish = Command::new(&exe)
        .args(["publisher", "--once"])
        .env("AXIOM_SERVICE_BACKEND", "postgres")
        .env("DATABASE_URL", &url)
        .env("AXIOM_SERVICE_NAMESPACE", &namespace)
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
        stdout_text(&publish).contains("\"delivered\":42"),
        "{publish:?}"
    );
    let lines: Vec<String> = fs::read_to_string(&effects)
        .unwrap()
        .lines()
        .map(str::to_string)
        .collect();
    assert_eq!(lines.len(), 42);
    assert!(lines[0].contains("\"Opened\":[7,1000]"), "{}", lines[0]);
    assert!(lines[41].contains("\"Withdrawn\":[7,10]"), "{}", lines[41]);

    let publish_again = Command::new(&exe)
        .args(["publisher", "--once"])
        .env("AXIOM_SERVICE_BACKEND", "postgres")
        .env("DATABASE_URL", &url)
        .env("AXIOM_SERVICE_NAMESPACE", &namespace)
        .env("AXIOM_EFFECT_SINK", &effects)
        .output()
        .unwrap();
    assert!(
        publish_again.status.success(),
        "{}",
        stderr_text(&publish_again)
    );
    assert!(stdout_text(&publish_again).contains("\"delivered\":0"));
    assert_eq!(fs::read_to_string(&effects).unwrap().lines().count(), 42);
}

fn kafka_bootstrap() -> Option<String> {
    std::env::var("AXIOM_TEST_KAFKA_BOOTSTRAP")
        .ok()
        .filter(|url| !url.is_empty())
}

fn kafka_test_service_source() -> &'static str {
    r#"
record State {
    n: Integer,
    duplicates: Integer,
    invariant n >= 0
    invariant duplicates >= 0
}

enum Event {
    Add(Integer),
    Duplicate
}

enum Effect {
    Add(Integer)
}

record Transition {
    state: Option<State>,
    effects: List<Effect>
}

proc handle(state: Option<State>, event: Event) -> Transition
    ensure true
{
    return match event {
        Add(x) => if x < 0 then Transition {
            state: state,
            effects: list_empty()
        } else match state {
            None => Transition {
                state: Some(State { n: x, duplicates: 0 }),
                effects: list_singleton(Effect::Add(x))
            },
            Some(s) => Transition {
                state: Some(State { n: s.n + x, duplicates: s.duplicates }),
                effects: list_singleton(Effect::Add(x))
            }
        },
        Duplicate => match state {
            None => Transition { state: None, effects: list_empty() },
            Some(s) => Transition {
                state: Some(State { n: s.n, duplicates: s.duplicates + 1 }),
                effects: list_empty()
            }
        }
    };
}

service Counter {
    handler: handle
    key: Integer
}
"#
}

#[test]
#[ignore = "requires Kafka: set AXIOM_TEST_KAFKA_BOOTSTRAP"]
fn kafka_publisher_consumer_projection_and_duplicate_delivery() {
    let z3 = z3().expect("set AXIOM_Z3 to the solver executable");
    let bootstrap =
        kafka_bootstrap().expect("set AXIOM_TEST_KAFKA_BOOTSTRAP to a Kafka bootstrap address");
    let temp = Temp::new();
    let exe = compile_service(&temp, "kafka_counter", kafka_test_service_source(), &z3);
    let topic = format!(
        "axiom.test.{}.{}",
        std::process::id(),
        COUNTER.fetch_add(1, Ordering::Relaxed)
    );
    let source_data = temp.file("source.json");
    let projection_data = temp.file("projection.json");

    let source = Service::start(
        &exe,
        &source_data,
        "api",
        &[("KAFKA_BOOTSTRAP", &bootstrap), ("KAFKA_TOPIC", &topic)],
    );
    let source_addr = source.addr.clone();
    let (status, body) = invoke(&source_addr, "1", "op-add-5", "{\"Add\":[5]}");
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"n\":5"), "{body}");
    let (status, body) = invoke(&source_addr, "1", "op-add-3", "{\"Add\":[3]}");
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"n\":8"), "{body}");
    let (_, stats) = http_request(&source_addr, "GET", "/stats", None);
    assert_eq!(json_number(&stats, "effects_total"), Some(2), "{stats}");
    source.stop();

    let projection_api = Service::start(
        &exe,
        &projection_data,
        "api",
        &[("KAFKA_BOOTSTRAP", &bootstrap), ("KAFKA_TOPIC", &topic)],
    );
    let projection_addr = projection_api.addr.clone();
    let mut consumer = Command::new(&exe)
        .args(["consumer", "--kafka"])
        .env("AXIOM_SERVICE_DATA", &projection_data)
        .env("KAFKA_BOOTSTRAP", &bootstrap)
        .env("KAFKA_TOPIC", &topic)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();

    let effects_sink = format!("kafka://{topic}");
    let publish = Command::new(&exe)
        .args(["publisher", "--once"])
        .env("AXIOM_SERVICE_DATA", &source_data)
        .env("AXIOM_EFFECT_SINK", &effects_sink)
        .env("KAFKA_BOOTSTRAP", &bootstrap)
        .env("KAFKA_TOPIC", &topic)
        .output()
        .unwrap();
    assert!(
        publish.status.success(),
        "{} {}",
        stdout_text(&publish),
        stderr_text(&publish)
    );
    assert!(
        stdout_text(&publish).contains("\"delivered\":2"),
        "{publish:?}"
    );

    let deadline = Instant::now() + Duration::from_secs(20);
    loop {
        let (_, state) = http_request(&projection_addr, "GET", "/state/1", None);
        if state.contains("\"n\":8") {
            break;
        }
        if Instant::now() > deadline {
            let _ = consumer.kill();
            let _ = consumer.wait();
            panic!("kafka consumer did not project state: {state}");
        }
        thread::sleep(Duration::from_millis(100));
    }
    let (_, stats) = http_request(&projection_addr, "GET", "/stats", None);
    assert_eq!(json_number(&stats, "operations"), Some(2), "{stats}");
    assert_eq!(json_number(&stats, "applied"), Some(2), "{stats}");

    // Simulate a crash after Kafka accepted the effects but before the
    // publisher marked them SENT: replay the same envelopes.
    let mut source_text = fs::read_to_string(&source_data).unwrap();
    assert!(source_text.contains("\"sent\":true"), "{source_text}");
    source_text = source_text.replace("\"sent\":true", "\"sent\":false");
    fs::write(&source_data, source_text).unwrap();
    let republish = Command::new(&exe)
        .args(["publisher", "--once"])
        .env("AXIOM_SERVICE_DATA", &source_data)
        .env("AXIOM_EFFECT_SINK", &effects_sink)
        .env("KAFKA_BOOTSTRAP", &bootstrap)
        .env("KAFKA_TOPIC", &topic)
        .output()
        .unwrap();
    assert!(
        republish.status.success(),
        "{} {}",
        stdout_text(&republish),
        stderr_text(&republish)
    );
    assert!(
        stdout_text(&republish).contains("\"delivered\":2"),
        "{republish:?}"
    );

    let deadline = Instant::now() + Duration::from_secs(20);
    loop {
        let (_, stats) = http_request(&projection_addr, "GET", "/stats", None);
        if json_number(&stats, "replayed").unwrap_or(0) >= 2 {
            assert_eq!(json_number(&stats, "operations"), Some(4), "{stats}");
            assert_eq!(json_number(&stats, "applied"), Some(4), "{stats}");
            let (_, state) = http_request(&projection_addr, "GET", "/state/1", None);
            if state.contains("\"duplicates\":2") {
                break;
            }
        }
        if Instant::now() > deadline {
            let _ = consumer.kill();
            let _ = consumer.wait();
            panic!("kafka duplicate delivery was not deduplicated: {stats}");
        }
        thread::sleep(Duration::from_millis(100));
    }
    let (_, state) = http_request(&projection_addr, "GET", "/state/1", None);
    assert!(state.contains("\"n\":8"), "{state}");
    assert!(state.contains("\"duplicates\":2"), "{state}");

    let _ = consumer.kill();
    let _ = consumer.wait();
    projection_api.stop();
}

#[test]
#[ignore = "requires PostgreSQL and Kafka: set AXIOM_TEST_POSTGRES_URL and AXIOM_TEST_KAFKA_BOOTSTRAP"]
fn projection_service_matches_aggregate_through_postgres_and_kafka() {
    let z3 = z3().expect("set AXIOM_Z3 to the solver executable");
    let url = postgres_url().expect("set AXIOM_TEST_POSTGRES_URL to a PostgreSQL URL");
    let bootstrap =
        kafka_bootstrap().expect("set AXIOM_TEST_KAFKA_BOOTSTRAP to a Kafka bootstrap address");
    let temp = Temp::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let source = fs::read_to_string(root.join("prototype/deposits/service.ax")).unwrap();
    let projection = fs::read_to_string(root.join("prototype/deposits/projection.ax")).unwrap();
    let source_exe = compile_service(&temp, "deposit_aggregate", &source, &z3);
    let projection_exe = compile_service(&temp, "deposit_projection", &projection, &z3);
    let topic = format!(
        "axiom.deposits.{}.{}",
        std::process::id(),
        COUNTER.fetch_add(1, Ordering::Relaxed)
    );
    let source_ns = unique_namespace();
    let projection_ns = unique_namespace();

    let source_api = Service::start(
        &source_exe,
        &temp.file("unused-source.json"),
        "api",
        &[
            ("AXIOM_SERVICE_BACKEND", "postgres"),
            ("DATABASE_URL", &url),
            ("AXIOM_SERVICE_NAMESPACE", &source_ns),
            ("KAFKA_BOOTSTRAP", &bootstrap),
            ("KAFKA_TOPIC", &topic),
        ],
    );
    let projection_api = Service::start(
        &projection_exe,
        &temp.file("unused-projection.json"),
        "api",
        &[
            ("AXIOM_SERVICE_BACKEND", "postgres"),
            ("DATABASE_URL", &url),
            ("AXIOM_SERVICE_NAMESPACE", &projection_ns),
            ("AXIOM_KAFKA_TOPIC", &topic),
        ],
    );
    let mut consumer = Command::new(&projection_exe)
        .args(["consumer", "--kafka"])
        .env("AXIOM_SERVICE_BACKEND", "postgres")
        .env("DATABASE_URL", &url)
        .env("AXIOM_SERVICE_NAMESPACE", &projection_ns)
        .env("KAFKA_BOOTSTRAP", &bootstrap)
        .env("KAFKA_TOPIC", &topic)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();

    let source_addr = source_api.addr.clone();
    let (status, body) = invoke(&source_addr, "5", "proj-open", "{\"Open\":[7,1000]}");
    assert_eq!(status, 200, "{body}");
    let (status, body) = invoke(&source_addr, "5", "proj-topup", "{\"TopUp\":[250]}");
    assert_eq!(status, 200, "{body}");
    let (status, body) = invoke(&source_addr, "5", "proj-withdraw", "{\"Withdraw\":[100]}");
    assert_eq!(status, 200, "{body}");
    let (_, source_state) = http_request(&source_addr, "GET", "/state/5", None);
    assert!(source_state.contains("\"owner\":7"), "{source_state}");
    assert!(source_state.contains("\"balance\":1150"), "{source_state}");
    assert!(source_state.contains("\"status\":0"), "{source_state}");

    let publish = Command::new(&source_exe)
        .args(["publisher", "--once"])
        .env("AXIOM_SERVICE_BACKEND", "postgres")
        .env("DATABASE_URL", &url)
        .env("AXIOM_SERVICE_NAMESPACE", &source_ns)
        .env("AXIOM_EFFECT_SINK", format!("kafka://{topic}"))
        .env("KAFKA_BOOTSTRAP", &bootstrap)
        .env("KAFKA_TOPIC", &topic)
        .output()
        .unwrap();
    assert!(
        publish.status.success(),
        "{} {}",
        stdout_text(&publish),
        stderr_text(&publish)
    );
    assert!(
        stdout_text(&publish).contains("\"delivered\":3"),
        "{publish:?}"
    );

    let projection_addr = projection_api.addr.clone();
    let deadline = Instant::now() + Duration::from_secs(20);
    loop {
        let (_, projected) = http_request(&projection_addr, "GET", "/state/5", None);
        if projected == source_state {
            let (_, stats) = http_request(&projection_addr, "GET", "/stats", None);
            if json_number(&stats, "consumer_processed") == Some(3) {
                assert_eq!(
                    json_number(&stats, "consumer_deliveries"),
                    Some(3),
                    "{stats}"
                );
                assert_eq!(
                    json_number(&stats, "consumer_duplicates"),
                    Some(0),
                    "{stats}"
                );
                assert_eq!(json_number(&stats, "operations"), Some(3), "{stats}");
                break;
            }
        }
        if Instant::now() > deadline {
            let _ = consumer.kill();
            let _ = consumer.wait();
            let (_, stats) = http_request(&projection_addr, "GET", "/stats", None);
            panic!(
                "projection did not converge: source={source_state} projected={projected} stats={stats}"
            );
        }
        thread::sleep(Duration::from_millis(100));
    }
    let _ = consumer.kill();
    let _ = consumer.wait();
    projection_api.stop();
    source_api.stop();
}

fn platform_event_service_source() -> &'static str {
    r#"
record State {
    timeout: Integer,
    cancelled: Integer,
    retry: Integer,
    network_failure: Integer,
    duplicate: Integer,
    invariant timeout >= 0
    invariant cancelled >= 0
    invariant retry >= 0
    invariant network_failure >= 0
    invariant duplicate >= 0
}

enum Event {
    Timeout,
    Cancelled,
    Retry,
    NetworkFailure,
    Duplicate,
    Init
}

enum Effect {
    Ack
}

record Transition {
    state: Option<State>,
    effects: List<Effect>
}

proc handle(state: Option<State>, event: Event) -> Transition
    ensure match result.state {
        Some(s) => s.timeout >= 0 and s.cancelled >= 0 and s.retry >= 0 and s.network_failure >= 0 and s.duplicate >= 0,
        None => true
    }
{
    return match event {
        Init => Transition {
            state: Some(State {
                timeout: 0,
                cancelled: 0,
                retry: 0,
                network_failure: 0,
                duplicate: 0
            }),
            effects: list_empty()
        },
        Timeout => match state {
            None => Transition { state: None, effects: list_empty() },
            Some(s) => Transition {
                state: Some(State {
                    timeout: s.timeout + 1,
                    cancelled: s.cancelled,
                    retry: s.retry,
                    network_failure: s.network_failure,
                    duplicate: s.duplicate
                }),
                effects: list_empty()
            }
        },
        Cancelled => match state {
            None => Transition { state: None, effects: list_empty() },
            Some(s) => Transition {
                state: Some(State {
                    timeout: s.timeout,
                    cancelled: s.cancelled + 1,
                    retry: s.retry,
                    network_failure: s.network_failure,
                    duplicate: s.duplicate
                }),
                effects: list_empty()
            }
        },
        Retry => match state {
            None => Transition { state: None, effects: list_empty() },
            Some(s) => Transition {
                state: Some(State {
                    timeout: s.timeout,
                    cancelled: s.cancelled,
                    retry: s.retry + 1,
                    network_failure: s.network_failure,
                    duplicate: s.duplicate
                }),
                effects: list_empty()
            }
        },
        NetworkFailure => match state {
            None => Transition { state: None, effects: list_empty() },
            Some(s) => Transition {
                state: Some(State {
                    timeout: s.timeout,
                    cancelled: s.cancelled,
                    retry: s.retry,
                    network_failure: s.network_failure + 1,
                    duplicate: s.duplicate
                }),
                effects: list_empty()
            }
        },
        Duplicate => match state {
            None => Transition { state: None, effects: list_empty() },
            Some(s) => Transition {
                state: Some(State {
                    timeout: s.timeout,
                    cancelled: s.cancelled,
                    retry: s.retry,
                    network_failure: s.network_failure,
                    duplicate: s.duplicate + 1
                }),
                effects: list_empty()
            }
        }
    };
}

service PlatformProbe {
    handler: handle
    key: Integer
}
"#
}

#[test]
fn platform_events_are_typed_declared_and_can_be_delayed_by_timer() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_service(
        &temp,
        "platform_events",
        platform_event_service_source(),
        &z3,
    );
    let data = temp.file("platform.json");
    let service = Service::start(&exe, &data, "api", &[]);
    let addr = service.addr.clone();

    let (status, body) = invoke(&addr, "1", "platform-init", "{\"Init\":[]}");
    assert_eq!(status, 200, "{body}");
    assert!(body.contains("\"timeout\":0"), "{body}");
    let (_, health) = http_request(&addr, "GET", "/health", None);
    assert!(
        health.contains(
            "\"platform_events\":[\"Timeout\",\"Cancelled\",\"Retry\",\"NetworkFailure\",\"Duplicate\"]"
        ),
        "{health}"
    );

    for (kind, field) in [
        ("timeout", "timeout"),
        ("cancel", "cancelled"),
        ("retry", "retry"),
        ("network_failure", "network_failure"),
        ("duplicate", "duplicate"),
    ] {
        let request = format!("{{\"key\":1,\"kind\":\"{kind}\"}}");
        let (status, body) = http_request(&addr, "POST", "/platform", Some(&request));
        assert_eq!(status, 200, "{kind}: {body}");
        assert!(body.contains("\"status\":\"applied\""), "{kind}: {body}");
        let (_, state) = http_request(&addr, "GET", "/state/1", None);
        assert!(state.contains(&format!("\"{field}\":1")), "{kind}: {state}");
    }

    let (status, body) = http_request(
        &addr,
        "POST",
        "/platform",
        Some("{\"key\":1,\"kind\":\"timeout\",\"delay_ms\":150}"),
    );
    assert_eq!(status, 202, "{body}");
    assert!(body.contains("\"status\":\"scheduled\""), "{body}");
    assert!(body.contains("\"kind\":\"Timeout\""), "{body}");
    let (_, immediate) = http_request(&addr, "GET", "/state/1", None);
    assert!(immediate.contains("\"timeout\":1"), "{immediate}");

    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        let (_, state) = http_request(&addr, "GET", "/state/1", None);
        if state.contains("\"timeout\":2") {
            break;
        }
        if Instant::now() > deadline {
            panic!("delayed platform Timeout was not delivered: {state}");
        }
        thread::sleep(Duration::from_millis(25));
    }

    let (status, body) = http_request(
        &addr,
        "POST",
        "/platform",
        Some("{\"key\":1,\"kind\":\"unknown\"}"),
    );
    assert_eq!(status, 400, "{body}");
    assert!(body.contains("unknown platform event"), "{body}");
    service.stop();

    let no_platform_source = r#"
record State { n: Integer, invariant n >= 0 }
enum Event { Go }
enum Effect { Ack }
record Transition { state: Option<State>, effects: List<Effect> }
proc handle(state: Option<State>, event: Event) -> Transition
    ensure true
{
    return Transition { state: Some(State { n: 0 }), effects: list_empty() };
}
service NoPlatform { handler: handle key: Integer }
"#;
    let plain = compile_service(&temp, "no_platform", no_platform_source, &z3);
    let plain_service = Service::start(&plain, &temp.file("plain.json"), "api", &[]);
    let (status, body) = http_request(
        &plain_service.addr,
        "POST",
        "/platform",
        Some("{\"key\":1,\"kind\":\"timeout\"}"),
    );
    assert_eq!(status, 400, "{body}");
    assert!(body.contains("does not declare platform variant"), "{body}");
}

#[test]
fn long_service_trace_reports_bounded_arena_peak_and_observability_stats() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = r#"
record State { n: Integer }
enum Event { Add(Integer) }
enum Effect { Ack }
record Transition { state: Option<State>, effects: List<Effect> }
proc handle(state: Option<State>, event: Event) -> Transition
    ensure true
{
    return match event {
        Add(x) => match state {
            None => Transition { state: Some(State { n: x }), effects: list_empty() },
            Some(s) => Transition { state: Some(State { n: s.n + x }), effects: list_empty() }
        }
    };
}
service TraceProbe { handler: handle key: Integer }
"#;
    let exe = compile_service(&temp, "trace_probe", source, &z3);
    let data = temp.file("trace.json");
    let service = Service::start(&exe, &data, "api", &[]);
    let addr = service.addr.clone();
    let (status, _) = invoke(&addr, "1", "trace-0", "{\"Add\":[1]}");
    assert_eq!(status, 200);
    let (_, stats_after_one) = http_request(&addr, "GET", "/stats", None);
    let peak_after_one = json_number(&stats_after_one, "arena_peak_live").unwrap();
    assert!(
        peak_after_one > 0,
        "arena peak must be observed: {stats_after_one}"
    );

    for step in 1..=200u32 {
        let op_id = format!("trace-{step}");
        let (status, body) = invoke(&addr, "1", &op_id, "{\"Add\":[1]}");
        assert_eq!(status, 200, "{body}");
        assert!(body.contains(&format!("\"n\":{}", step + 1)), "{body}");
    }
    let (_, stats) = http_request(&addr, "GET", "/stats", None);
    let peak_after_many = json_number(&stats, "arena_peak_live").unwrap();
    let live = json_number(&stats, "arena_live").unwrap();
    assert!(
        peak_after_many <= peak_after_one + 128,
        "arena peak grew on a long trace: one={peak_after_one} many={peak_after_many} stats={stats}"
    );
    assert!(live <= peak_after_many, "{stats}");
    assert_eq!(json_number(&stats, "operations"), Some(201), "{stats}");
    assert_eq!(json_number(&stats, "effects_total"), Some(0), "{stats}");
    service.stop();
}

#[test]
fn service_support_library_contains_no_deposit_domain_logic() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for file in [
        "src/service_runtime.rs",
        "src/service_pg.rs",
        "src/service_kafka.rs",
    ] {
        let text = fs::read_to_string(root.join(file)).unwrap().to_lowercase();
        for forbidden in [
            "deposit",
            "topup",
            "withdraw",
            "insufficient_funds",
            "balance",
            "owner",
        ] {
            assert!(
                !text.contains(forbidden),
                "{file} contains domain identifier {forbidden}"
            );
        }
    }
}

#[test]
#[ignore = "requires PostgreSQL: set AXIOM_TEST_POSTGRES_URL"]
fn postgres_backend_consumer_role_is_idempotent_and_keeps_state() {
    let z3 = z3().expect("set AXIOM_Z3 to the solver executable");
    let url = postgres_url().expect("set AXIOM_TEST_POSTGRES_URL to a PostgreSQL URL");
    let temp = Temp::new();
    let exe = compile_deposit_service(&temp, &z3);
    let namespace = unique_namespace();
    let input = "{\"key\":3,\"op_id\":\"pg-evt-1\",\"event\":{\"Open\":[9,100]}}\n{\"key\":3,\"op_id\":\"pg-evt-1\",\"event\":{\"Open\":[9,100]}}\n{\"key\":3,\"op_id\":\"pg-evt-2\",\"event\":{\"TopUp\":[25]}}\n";
    let mut child = Command::new(&exe)
        .arg("consumer")
        .env("AXIOM_SERVICE_BACKEND", "postgres")
        .env("DATABASE_URL", &url)
        .env("AXIOM_SERVICE_NAMESPACE", &namespace)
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
    assert!(
        output.status.success(),
        "{} {}",
        stdout_text(&output),
        stderr_text(&output)
    );
    let lines: Vec<String> = stdout_text(&output).lines().map(str::to_string).collect();
    assert_eq!(lines.len(), 3);
    assert!(lines[0].contains("\"status\":\"applied\""), "{}", lines[0]);
    assert!(lines[1].contains("\"status\":\"replayed\""), "{}", lines[1]);
    assert!(lines[2].contains("\"balance\":125"), "{}", lines[2]);
}
