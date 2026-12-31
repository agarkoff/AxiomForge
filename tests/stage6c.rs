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
fn combined(out: &Output) -> String {
    format!("{}\n{}", stdout_text(out), stderr_text(out))
}
fn run_with_env(path: &Path, args: &[&str], env: &[(&str, &str)]) -> Output {
    let mut command = Command::new(path);
    command.args(args);
    for (key, value) in env {
        command.env(key, value);
    }
    command.output().unwrap()
}
fn check_source(temp: &Temp, name: &str, source: &str, z3: &str) -> Output {
    let src = temp.file(&format!("{name}.ax"));
    fs::write(&src, source).unwrap();
    axiom(&[
        "check",
        src.to_str().unwrap(),
        "--z3",
        z3,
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
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "{name} compile failed: {}",
        combined(&out)
    );
    exe
}

const CANCELLATION_LOOP: &str = "\
proc blocker(ch: Channel<Integer>) -> Integer
    effects async
    ensure true
{
    let x: Option<Integer> = call channel_recv(ch);
    return 0;
}

entry proc main(n: Integer) -> Integer
    effects async
    require n >= 0
    ensure result == n
{
    var i: Integer := 0;
    let ch: Channel<Integer> = call channel_new();
    while i < n
        invariant i >= 0 and i <= n
        decreases n - i
    {
        let t: Task<Integer> = spawn blocker(ch);
        call cancel(t);
        let r: Option<Integer> = call await(t);
        i := i + 1;
    }
    return i;
}
";

const STRUCTURED_SCOPE: &str = "\
proc child(tag: Text) -> Integer
    effects async, console
    ensure true
{
    call println(tag);
    return 1;
}

proc spawn_and_return() -> Integer
    effects async, console
    ensure result == 5
{
    let t: Task<Integer> = spawn child(\"child-before-return\");
    spawn child(\"discarded-child\");
    return 5;
}

entry proc main() -> Integer
    effects async, console
    ensure result == 5
{
    let x: Integer = call spawn_and_return();
    call println(\"parent-continues\");
    return x;
}
";

const CANCEL_PROPAGATION: &str = "\
proc leaf(ch: Channel<Integer>) -> Integer
    effects async
    ensure true
{
    let x: Option<Integer> = call channel_recv(ch);
    return 0;
}

proc parent(ch: Channel<Integer>, signal: Channel<Integer>) -> Integer
    effects async
    ensure true
{
    let t: Task<Integer> = spawn leaf(ch);
    call channel_send(signal, 1);
    let x: Option<Integer> = call channel_recv(ch);
    return 0;
}

entry proc main() -> Integer
    effects async
    ensure result == 0
{
    let ch: Channel<Integer> = call channel_new();
    let sig: Channel<Integer> = call channel_new();
    let p: Task<Integer> = spawn parent(ch, sig);
    let s: Option<Integer> = call channel_recv(sig);
    call cancel(p);
    let r: Option<Integer> = call await(p);
    return 0;
}
";

#[test]
fn concurrency_example_is_verified_and_deterministic() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let checked = axiom(&[
        "check",
        "examples/stage6c_concurrency.ax",
        "--z3",
        &z3,
        "--time-ms",
        "30000",
    ]);
    assert!(checked.status.success(), "{}", combined(&checked));
    let summary = stdout_text(&checked);
    for expected in [
        "producer: verified proc",
        "cancelled_worker: verified proc",
        "job: verified proc",
        "spawn_and_return: verified proc",
        "main: verified proc",
    ] {
        assert!(summary.contains(expected), "missing {expected}: {summary}");
    }

    let exe = temp.file("stage6c.exe");
    let compiled = axiom(&[
        "compile",
        "examples/stage6c_concurrency.ax",
        "--z3",
        &z3,
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(compiled.status.success(), "{}", combined(&compiled));

    let expected = "\
0
1
2
3
-1
-1
-1
10
-1
5
-1
-1
true
child-before-return
discarded-child
parent-continues
5
42";
    let first = run_with_env(&exe, &[], &[("AXIOM_TASK_STATS", "1")]);
    assert!(first.status.success(), "{}", combined(&first));
    assert_eq!(stdout_text(&first), expected);
    assert!(
        stderr_text(&first).contains("live=0"),
        "tasks must be joined: {}",
        stderr_text(&first)
    );
    let second = run_with_env(&exe, &[], &[]);
    assert!(second.status.success());
    assert_eq!(stdout_text(&second), expected);
}

#[test]
fn cancellation_of_thousands_of_tasks_keeps_resources_bounded() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_source(&temp, "cancel_many", CANCELLATION_LOOP, &z3);
    let out = run_with_env(
        &exe,
        &["2000"],
        &[("AXIOM_TASK_STATS", "1"), ("AXIOM_ARENA_STATS", "1")],
    );
    assert!(out.status.success(), "{}", combined(&out));
    assert_eq!(stdout_text(&out), "2000");
    let err = stderr_text(&out);
    let tasks = err
        .lines()
        .find(|line| line.starts_with("tasks:"))
        .unwrap_or_else(|| panic!("missing task stats: {err}"));
    assert!(tasks.contains("created=2000"), "{tasks}");
    assert!(tasks.contains("finished=2000"), "{tasks}");
    assert!(tasks.contains("live=0"), "{tasks}");
    assert!(tasks.contains("peak_live=1"), "{tasks}");
    let arena = err
        .lines()
        .find(|line| line.starts_with("arena:"))
        .unwrap_or_else(|| panic!("missing arena stats: {err}"));
    assert!(arena.contains("peak_live=1"), "{arena}");
    assert!(arena.contains("live=0"), "{arena}");
}

#[test]
fn structured_scope_joins_children_before_return() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_source(&temp, "structured", STRUCTURED_SCOPE, &z3);
    let out = run_with_env(&exe, &[], &[]);
    assert!(out.status.success(), "{}", combined(&out));
    assert_eq!(
        stdout_text(&out),
        "child-before-return\ndiscarded-child\nparent-continues\n5"
    );
}

#[test]
fn cancellation_propagates_to_descendant_tasks() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_source(&temp, "cancel_tree", CANCEL_PROPAGATION, &z3);
    let out = run_with_env(&exe, &[], &[("AXIOM_TASK_STATS", "1")]);
    assert!(out.status.success(), "{}", combined(&out));
    let err = stderr_text(&out);
    let tasks = err
        .lines()
        .find(|line| line.starts_with("tasks:"))
        .unwrap_or_else(|| panic!("missing task stats: {err}"));
    assert!(tasks.contains("created=2"), "{tasks}");
    assert!(tasks.contains("finished=2"), "{tasks}");
    assert!(tasks.contains("live=0"), "{tasks}");
    assert!(tasks.contains("peak_live=2"), "{tasks}");
}

#[test]
fn concurrency_type_effect_and_precondition_checks_reject_unsafe_programs() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();

    let missing_effect = "\
entry proc main() -> Integer
    ensure true
{
    let ch: Channel<Integer> = call channel_new();
    return 0;
}
";
    let out = check_source(&temp, "missing_effect", missing_effect, &z3);
    assert!(!out.status.success());
    assert!(
        combined(&out).contains("effect async is used but not declared"),
        "{}",
        combined(&out)
    );

    let shared_mutation = "\
proc worker(a: Array<Integer>, x: Integer) -> Integer
    effects async
    modifies a
    ensure true
{
    a[0] := x;
    return 0;
}

entry proc main(a: Array<Integer>) -> Integer
    effects async
    ensure true
{
    let t: Task<Integer> = spawn worker(a, 1);
    return 0;
}
";
    let out = check_source(&temp, "shared_mutation", shared_mutation, &z3);
    assert!(!out.status.success());
    assert!(
        combined(&out).contains("must not declare reads or modifies"),
        "{}",
        combined(&out)
    );

    let channel_mismatch = "\
entry proc main() -> Integer
    effects async
    ensure true
{
    let ch: Channel<Integer> = call channel_new();
    call channel_send(ch, \"text\");
    return 0;
}
";
    let out = check_source(&temp, "channel_mismatch", channel_mismatch, &z3);
    assert!(!out.status.success());
    assert!(
        combined(&out).contains("channel_send value type mismatch"),
        "{}",
        combined(&out)
    );

    let task_mismatch = "\
proc worker() -> Integer
    effects async
    ensure true
{
    return 1;
}

entry proc main() -> Integer
    effects async
    ensure true
{
    let t: Task<Text> = spawn worker();
    return 0;
}
";
    let out = check_source(&temp, "task_mismatch", task_mismatch, &z3);
    assert!(!out.status.success());
    assert!(
        combined(&out).contains("spawn binding type must be Task<Integer>"),
        "{}",
        combined(&out)
    );

    let precondition = "\
proc worker(x: Integer) -> Integer
    effects async
    require x > 0
    ensure result == x
{
    return x;
}

entry proc main() -> Integer
    effects async
    ensure true
{
    let t: Task<Integer> = spawn worker(0);
    let r: Option<Integer> = call await(t);
    return 0;
}
";
    let out = check_source(&temp, "precondition", precondition, &z3);
    assert!(!out.status.success());
    assert!(
        combined(&out).contains("spawn callee precondition"),
        "{}",
        combined(&out)
    );
}
