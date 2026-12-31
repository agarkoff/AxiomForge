use axiom::cache::Json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-effect-providers-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.0.join(name);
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

fn arr<'a>(value: &'a Json) -> &'a Vec<Json> {
    match value {
        Json::Array(items) => items,
        _ => panic!("expected array, got {value:?}"),
    }
}

fn json_str<'a>(value: &'a Json) -> &'a str {
    match value {
        Json::String(s) => s,
        _ => panic!("expected string, got {value:?}"),
    }
}

const PROVIDER_PROGRAM: &str = r#"
proc save_note(path: Text, text: Text) -> Integer
    effects console, file, clock
    require length(path) > 0
    ensure result >= 0
{
    let now: Integer = call now_ms();
    call write_file(path, text);
    call println("saved " + path);
    return now;
}

proc read_once() -> Text
    effects console
    ensure true
{
    let input: Option<Text> = call read_line();
    return match input { Some(line) => line, None => "" };
}

test "save_note with in-memory providers" effects console, file, clock {
    let fs: std.test.MemFs = std.test.MemFs.new();
    let con: std.test.CaptureConsole = std.test.CaptureConsole.new(list_empty());
    let clk: std.test.FixedClock = std.test.FixedClock.new(1000);
    provide {
        console => con,
        file => fs,
        clock => clk
    } {
        let now: Integer = call save_note("a.txt", "hi");
        assert now == 1000;
        assert clock_now(clk) == 1000;
        assert fs_read_text(fs, "a.txt") == "hi";
        assert console_text(con) == "saved a.txt\n";
        call write_file("b.txt", "second");
        assert length(fs_list(fs)) == 2;
        assert length(fs_writes(fs)) == 2;
    }
}

test "console isolation first" effects console {
    let con: std.test.CaptureConsole = std.test.CaptureConsole.new(list_singleton("alpha"));
    provide { console => con } {
        let line: Text = call read_once();
        assert line == "alpha";
        assert length(remaining_input(con)) == 0;
    }
}

test "console isolation second" effects console {
    let con: std.test.CaptureConsole = std.test.CaptureConsole.new(list_singleton("beta"));
    provide { console => con } {
        let line: Text = call read_once();
        assert line == "beta";
    }
}

test "nested provide overrides dynamically" effects clock {
    let outer_clk: std.test.FixedClock = std.test.FixedClock.new(100);
    let inner_clk: std.test.FixedClock = std.test.FixedClock.new(200);
    provide { clock => outer_clk } {
        let a: Integer = call now_ms();
        assert a == 100;
        provide { clock => inner_clk } {
            let b: Integer = call now_ms();
            assert b == 200;
        }
        let c: Integer = call now_ms();
        assert c == 100;
        call sleep_ms(7);
        assert clock_now(outer_clk) == 107;
        assert length(clock_sleeps(outer_clk)) == 1;
    }
}

test "seeded random has fixed reference vectors" effects random {
    let rnd: std.test.SeededRandom = std.test.SeededRandom.new(42);
    provide { random => rnd } {
        let a: Integer = call random_bounded(10);
        let b: Integer = call random_bounded(10);
        let c: Integer = call random_bounded(10);
        let d: Integer = call random_bounded(10);
        let e: Integer = call random_bounded(10);
        assert a == 3;
        assert b == 1;
        assert c == 8;
        assert d == 4;
        assert e == 0;
        assert length(random_draws(rnd)) == 5;
    }
}

test "memory scheduler state" effects scheduler {
    let sched: std.test.MemoryScheduler = std.test.MemoryScheduler.new();
    provide { scheduler => sched } {
        let h: Integer = call scheduler_new();
        let s1: Bool = call scheduler_schedule(h, 2, 10, "b");
        let s2: Bool = call scheduler_schedule(h, 1, 10, "a");
        let s3: Bool = call scheduler_schedule(h, 2, 11, "c");
        assert s1 and s2 and not s3;
        let due: Option<Integer> = call scheduler_next_due(h, 12);
        let ok: Bool = match due { Some(v) => v == 1, None => false };
        assert ok;
        let payload: Option<Text> = call scheduler_take(h, 1);
        let pok: Bool = match payload { Some(v) => v == "a", None => false };
        assert pok;
        let cancelled: Bool = call scheduler_cancel(h, 2);
        assert cancelled;
        assert length(scheduler_events(sched)) == 2;
    }
}

extern proc store_get(key: Text) -> Result<Text, Text>
    effects store

extern proc events_next(group: Text) -> Option<Text>
    effects events

test "scripted host Ok and Err branches" effects store, events {
    let responses: List<HostResponse> = list_append(
        list_singleton(HostResponse {
            op: "store_get",
            outcome: HostOutcome::Ok(Json::Text("value"))
        }),
        list_singleton(HostResponse {
            op: "store_get",
            outcome: HostOutcome::Err("missing")
        })
    );
    let host: std.test.ScriptedHost = std.test.ScriptedHost.new(responses);
    provide { store => host } {
        let first: Result<Text, Text> = call store_get("k");
        let first_ok: Bool = match first { Ok(v) => v == "value", Err(_) => false };
        assert first_ok;
        let second: Result<Text, Text> = call store_get("k");
        let second_ok: Bool = match second { Err(v) => v == "missing", Ok(_) => false };
        assert second_ok;
        assert host_remaining(host) == 0;
        assert length(host_calls(host)) == 2;
    }
}
"#;

#[test]
fn provider_program_passes_with_deterministic_report() {
    let temp = Temp::new();
    let path = temp.write("providers.ax", PROVIDER_PROGRAM);
    let p = path.to_str().unwrap();
    let first = axiom(&["test", p, "--format=json"]);
    assert!(
        first.status.success(),
        "{}\n{}",
        stdout_text(&first),
        stderr_text(&first)
    );
    let second = axiom(&["test", p, "--format=json"]);
    assert!(second.status.success(), "{}", stderr_text(&second));
    assert_eq!(
        stdout_text(&first),
        stdout_text(&second),
        "report must be byte-for-byte reproducible"
    );
    let doc = json(&first);
    assert_eq!(json_str(obj(&doc, "schema")), "axiom.test.v1");
    assert_eq!(json_str(obj(&doc, "status")), "passed");
    let tests = arr(obj(&doc, "tests"));
    assert_eq!(tests.len(), 7);
    let note = &tests[0];
    assert_eq!(
        json_str(obj(note, "name")),
        "save_note with in-memory providers"
    );
    let provided = obj(note, "provided");
    assert_eq!(json_str(obj(provided, "console")), "CaptureConsole");
    assert_eq!(json_str(obj(provided, "file")), "MemFs");
    assert_eq!(json_str(obj(provided, "clock")), "FixedClock");
    let observed = obj(note, "observed");
    assert_eq!(json_str(obj(observed, "console")), "saved a.txt\n");
    assert_eq!(json_str(obj(obj(observed, "files"), "a.txt")), "hi");
}

#[test]
fn provider_typechecking_rejects_invalid_declarations() {
    let temp = Temp::new();
    let cases = [
        (
            "provide_outside_test.ax",
            "\
proc bad() ensure true {
    let clk: std.test.FixedClock = std.test.FixedClock.new(1);
    provide { clock => clk } { }
}
",
            "provide is only allowed inside test",
        ),
        (
            "unknown_effect.ax",
            "\
test \"bad\" effects clock {
    let clk: std.test.FixedClock = std.test.FixedClock.new(1);
    provide { unknown => clk } { }
}
",
            "unknown effect unknown",
        ),
        (
            "wrong_provider_type.ax",
            "\
test \"bad\" effects file, clock {
    let clk: std.test.FixedClock = std.test.FixedClock.new(1);
    provide { file => clk } { }
}
",
            "provider for effect file has type",
        ),
        (
            "effect_not_declared.ax",
            "\
test \"bad\" {
    let clk: std.test.FixedClock = std.test.FixedClock.new(1);
    provide { clock => clk } { }
}
",
            "is not listed in test effects",
        ),
        (
            "effect_use_not_declared.ax",
            "\
proc noisy()
    effects console
    ensure true
{
    call println(\"x\");
}

test \"bad\" {
    call noisy();
}
",
            "used but not declared",
        ),
    ];
    for (name, source, expected) in cases {
        let path = temp.write(name, source);
        let out = axiom(&["test", path.to_str().unwrap(), "--format=json"]);
        assert_eq!(out.status.code(), Some(2), "{name}: {}", stderr_text(&out));
        let text = stdout_text(&out);
        assert!(text.contains(expected), "{name}: {text}");
        assert!(text.contains("AX2001"), "{name}: {text}");
    }
}

#[test]
fn compile_excludes_tests_from_executable() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let marker = "UNIQUE_TEST_MARKER_12345";
    let source = format!(
        r#"
entry fn add(a: Integer, b: Integer) -> Integer
    ensure result == a + b
    body a + b

test "{marker}" {{
    let x: Integer = 1;
    assert x + 1 == 2;
}}
"#
    );
    let path = temp.write("with_tests.ax", &source);
    let exe = temp.0.join("with_tests.exe");
    let out = axiom(&[
        "compile",
        path.to_str().unwrap(),
        "--z3",
        &z3,
        "--no-cache",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let bytes = fs::read(&exe).unwrap();
    assert!(
        !bytes.windows(marker.len()).any(|w| w == marker.as_bytes()),
        "test code leaked into executable"
    );
    let run = Command::new(&exe).args(["2", "3"]).output().unwrap();
    assert!(run.status.success(), "{}", stderr_text(&run));
    assert_eq!(stdout_text(&run), "5");
}

#[test]
fn provider_failures_report_positions_and_environment_codes() {
    let temp = Temp::new();
    let failure = temp.write(
        "failure.ax",
        r#"
test "assertion failure observes providers" effects console, file {
    let con: std.test.CaptureConsole = std.test.CaptureConsole.new(list_empty());
    let fs: std.test.MemFs = std.test.MemFs.new();
    provide { console => con, file => fs } {
        call println("before failure");
        call write_file("log.txt", "data");
        assert false;
    }
}
"#,
    );
    let out = axiom(&["test", failure.to_str().unwrap(), "--format=json"]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr_text(&out));
    let doc = json(&out);
    assert_eq!(json_str(obj(&doc, "status")), "failed");
    let test = &arr(obj(&doc, "tests"))[0];
    assert_eq!(json_str(obj(test, "status")), "failed");
    let diagnostic = &arr(obj(test, "diagnostics"))[0];
    assert_eq!(json_str(obj(diagnostic, "code")), "AX4101");
    let span = obj(diagnostic, "span");
    assert!(obj(span, "start").to_json().contains("\"line\":8"));
    let observed = obj(test, "observed");
    assert_eq!(json_str(obj(observed, "console")), "before failure\n");
    assert_eq!(json_str(obj(obj(observed, "files"), "log.txt")), "data");

    let fault = temp.write(
        "fault.ax",
        r#"
proc read_it(path: Text) -> Text
    effects file
    ensure true
{
    let text: Text = call read_file(path);
    return text;
}

test "memfs fault is environment failure" effects file {
    let fs: std.test.MemFs = std.test.MemFs.new();
    let faulty: std.test.MemFs = fs_fault(fs, "missing.txt", false, "not_found");
    provide { file => faulty } {
        let text: Text = call read_it("missing.txt");
        assert length(text) > 0;
    }
}
"#,
    );
    let out = axiom(&["test", fault.to_str().unwrap(), "--format=json"]);
    assert_eq!(out.status.code(), Some(4), "{}", stderr_text(&out));
    assert!(stdout_text(&out).contains("AX5000"));

    let host_io = temp.write(
        "host_io.ax",
        r#"
extern proc store_get(key: Text) -> Result<Text, Text>
    effects store

test "host IoError is environment failure" effects store {
    let responses: List<HostResponse> = list_singleton(HostResponse {
        op: "store_get",
        outcome: HostOutcome::IoError
    });
    let host: std.test.ScriptedHost = std.test.ScriptedHost.new(responses);
    provide { store => host } {
        let value: Result<Text, Text> = call store_get("k");
        assert match value { Ok(_) => true, Err(_) => false };
    }
}
"#,
    );
    let out = axiom(&["test", host_io.to_str().unwrap(), "--format=json"]);
    assert_eq!(out.status.code(), Some(4), "{}", stderr_text(&out));
    assert!(stdout_text(&out).contains("AX5000"));

    let host_mismatch = temp.write(
        "host_mismatch.ax",
        r#"
extern proc store_get(key: Text) -> Result<Text, Text>
    effects store

test "scripted host exhaustion is a test failure" effects store {
    let empty: List<HostResponse> = list_empty();
    let host: std.test.ScriptedHost = std.test.ScriptedHost.new(empty);
    provide { store => host } {
        let value: Result<Text, Text> = call store_get("k");
        assert match value { Ok(_) => true, Err(_) => false };
    }
}
"#,
    );
    let out = axiom(&["test", host_mismatch.to_str().unwrap(), "--format=json"]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr_text(&out));
    let doc = json(&out);
    let diagnostic = &arr(obj(&arr(obj(&doc, "tests"))[0], "diagnostics"))[0];
    assert_eq!(json_str(obj(diagnostic, "code")), "AX4101");
    assert!(json_str(obj(diagnostic, "message")).contains("ScriptedHost"));
}

const CHANGED_TEST_PROGRAM: &str = "\
proc leaf(x: Integer) -> Integer
    ensure result == x
{
    return x;
}

proc other(x: Integer) -> Integer
    ensure result == x
{
    return x;
}

test \"uses leaf\" {
    let v: Integer = call leaf(1);
    assert v == 1;
}

test \"uses other\" {
    let v: Integer = call other(2);
    assert v == 2;
}
";

#[test]
fn test_changed_selects_affected_effect_tests_and_lists() {
    let temp = Temp::new();
    let path = temp.write("changed_tests.ax", CHANGED_TEST_PROGRAM);
    let p = path.to_str().unwrap();
    let cache = temp.0.join("cache");
    let cache_text = cache.to_str().unwrap();
    let out = axiom(&[
        "test",
        p,
        "--cache",
        cache_text,
        "--format=json",
        "--seed",
        "1",
    ]);
    assert!(
        out.status.success(),
        "{}\n{}",
        stdout_text(&out),
        stderr_text(&out)
    );
    let doc = json(&out);
    assert_eq!(arr(obj(&doc, "tests")).len(), 2);

    let out = axiom(&[
        "test",
        p,
        "--cache",
        cache_text,
        "--changed",
        "--format=json",
        "--seed",
        "1",
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let doc = json(&out);
    assert_eq!(json_str(obj(&doc, "status")), "no-changed-tests");
    let selection = obj(&doc, "selection");
    assert!(matches!(obj(selection, "changed_only"), Json::Bool(true)));
    assert!(arr(obj(selection, "selected")).is_empty());
    assert_eq!(obj(selection, "skipped_unchanged").to_json(), "2");

    let edited = CHANGED_TEST_PROGRAM.replacen(
        "    return x;\n}\n\nproc other",
        "    return x + 0;\n}\n\nproc other",
        1,
    );
    fs::write(&path, edited).unwrap();
    let out = axiom(&[
        "test",
        p,
        "--cache",
        cache_text,
        "--changed",
        "--list",
        "--format=json",
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let doc = json(&out);
    assert_eq!(json_str(obj(&doc, "status")), "listed");
    let selection = obj(&doc, "selection");
    assert_eq!(
        arr(obj(selection, "selected"))
            .iter()
            .map(json_str)
            .collect::<Vec<_>>(),
        vec!["uses leaf"]
    );
    assert_eq!(obj(selection, "skipped_unchanged").to_json(), "1");
    let listed = arr(obj(&doc, "tests"));
    assert_eq!(listed.len(), 1);
    assert_eq!(json_str(obj(&listed[0], "name")), "uses leaf", "{doc:?}");

    let out = axiom(&[
        "test",
        p,
        "--cache",
        cache_text,
        "--changed",
        "--format=json",
        "--seed",
        "1",
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let doc = json(&out);
    assert_eq!(json_str(obj(&doc, "status")), "passed");
    let tests = arr(obj(&doc, "tests"));
    assert_eq!(tests.len(), 1);
    assert_eq!(json_str(obj(&tests[0], "name")), "uses leaf");
    assert_eq!(
        obj(obj(&doc, "selection"), "skipped_unchanged").to_json(),
        "1"
    );

    let out = axiom(&[
        "test",
        p,
        "--cache",
        cache_text,
        "--changed",
        "--format=json",
        "--seed",
        "1",
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(json_str(obj(&json(&out), "status")), "no-changed-tests");
}

#[test]
fn test_changed_selects_affected_contract_functions() {
    let temp = Temp::new();
    let source = "\
fn leaf(x: Integer) -> Integer
    ensure result == x
    body x

fn top(x: Integer) -> Integer
    ensure result == x
    body leaf(x)

fn other(x: Integer) -> Integer
    ensure result == x
    body x
";
    let path = temp.write("changed_contracts.ax", source);
    let p = path.to_str().unwrap();
    let cache = temp.0.join("contract-cache");
    let cache_text = cache.to_str().unwrap();
    let out = axiom(&[
        "test",
        p,
        "--cache",
        cache_text,
        "--trials",
        "0",
        "--format=json",
    ]);
    assert!(
        out.status.success(),
        "{}\n{}",
        stdout_text(&out),
        stderr_text(&out)
    );
    assert_eq!(arr(obj(&json(&out), "results")).len(), 3);

    let edited = source.replacen("    body x\n\nfn top", "    body x + 0\n\nfn top", 1);
    fs::write(&path, edited).unwrap();
    let out = axiom(&[
        "test",
        p,
        "--cache",
        cache_text,
        "--changed",
        "--list",
        "--format=json",
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let doc = json(&out);
    assert_eq!(json_str(obj(&doc, "status")), "listed");
    let selection = obj(&doc, "selection");
    assert_eq!(
        arr(obj(selection, "selected"))
            .iter()
            .map(json_str)
            .collect::<Vec<_>>(),
        vec!["leaf", "top"]
    );
    assert_eq!(obj(selection, "skipped_unchanged").to_json(), "1");

    let out = axiom(&[
        "test",
        p,
        "--cache",
        cache_text,
        "--changed",
        "--trials",
        "0",
        "--format=json",
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let doc = json(&out);
    assert_eq!(json_str(obj(&doc, "status")), "passed");
    let results = arr(obj(&doc, "results"));
    assert_eq!(results.len(), 2);
    assert_eq!(
        results
            .iter()
            .map(|result| json_str(obj(result, "symbol")))
            .collect::<Vec<_>>(),
        vec!["leaf", "top"]
    );
}
