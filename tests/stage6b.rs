#![cfg(windows)]
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-stage6b-{}-{}",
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
fn run(path: &Path, args: &[&str]) -> Output {
    Command::new(path).args(args).output().unwrap()
}
fn run_with_stdin_env(path: &Path, args: &[&str], input: &str, env: &[(&str, &str)]) -> Output {
    let mut command = Command::new(path);
    command
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (key, value) in env {
        command.env(key, value);
    }
    let mut child = command.spawn().unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}
fn array_zeros(n: usize) -> String {
    let mut out = String::from("[");
    for i in 0..n {
        if i > 0 {
            out.push(',');
        }
        out.push('0');
    }
    out.push(']');
    out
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
fn bank_arrays() -> (String, String) {
    (array_zeros(10), array_zeros(70))
}

#[test]
fn bank_events_verified_and_deterministic_loop() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let checked = axiom(&[
        "check",
        "examples/bank_events.ax",
        "--z3",
        &z3,
        "--time-ms",
        "30000",
    ]);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    for expected in [
        "BankState: verified record invariant",
        "Effect: verified record invariant",
        "Transition: verified record invariant",
        "balance_of: verified",
        "can_apply: verified",
        "apply_checked: verified proc",
        "step: verified proc",
        "emit: verified proc",
        "run_loop: verified proc",
    ] {
        assert!(summary.contains(expected), "missing {expected}: {summary}");
    }

    let exe = temp.file("bank_events.exe");
    let compiled = axiom(&[
        "compile",
        "examples/bank_events.ax",
        "--z3",
        &z3,
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));

    let trace = "\
deposit 00000001 00000000 000000000100
withdraw 00000002 00000000 000000000030
withdraw 00000002 00000000 000000000010
transfer 00000003 00000000 00000001 000000000020
schedule 000000000200 00000004 00000002 00000000 00000000 000000000050
schedule 000000000200 00000004 00000002 00000000 00000000 000000000050
schedule 000000000150 00000005 00000001 00000001 00000000 000000000040
schedule 000000000250 00000006 00000002 00000000 00000000 000000000020
cancel 00000006
timeout 00000005
tick 000000000100
status
tick 000000000250
status
deposit 00000001 00000000 000000000100
withdraw 00000007 00000000 000000000100
abort 00000009
";
    let (seen, timers) = bank_arrays();
    let first = run_with_stdin_env(&exe, &[&seen, &timers], trace, &[]);
    assert!(first.status.success(), "{}", stderr_text(&first));
    let expected = "\
OK deposit acct=0 amount=100
OK withdraw acct=0 amount=30
DUPLICATE op=2
OK transfer from=0 to=1 amount=20
SCHEDULED op=4 due=200
ALREADY_SCHEDULED op=4
SCHEDULED op=5 due=150
SCHEDULED op=6 due=250
CANCELLED op=6
TIMEOUT op=5
TICK now=100
STATUS main=50 reserve=20 processed=5 now=100
TICK now=250
OK withdraw acct=0 amount=50
STATUS main=0 reserve=20 processed=6 now=250
DUPLICATE op=1
REJECTED op=7 reason=2
REJECTED op=9 reason=4
BYE";
    assert_eq!(stdout_text(&first), expected);
    let second = run_with_stdin_env(&exe, &[&seen, &timers], trace, &[]);
    assert!(second.status.success());
    assert_eq!(stdout_text(&first), stdout_text(&second));
}

#[test]
fn timers_abort_cancel_timeout_and_retry_are_deterministic() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = temp.file("bank_events.exe");
    let compiled = axiom(&[
        "compile",
        "examples/bank_events.ax",
        "--z3",
        &z3,
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));

    let trace = "\
deposit 00000001 00000000 000000000100
schedule 000000000500 00000002 00000002 00000000 00000000 000000000040
schedule 000000000500 00000003 00000001 00000001 00000000 000000000025
tick 000000000499
abort 00000002
tick 000000000500
schedule 000000000600 00000004 00000002 00000001 00000000 000000000010
timeout 00000004
tick 000000000600
schedule 000000000700 00000005 00000002 00000001 00000000 000000000005
cancel 00000005
tick 000000000700
schedule 000000000800 00000005 00000002 00000001 00000000 000000000005
status
";
    let (seen, timers) = bank_arrays();
    let out = run_with_stdin_env(&exe, &[&seen, &timers], trace, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let expected = "\
OK deposit acct=0 amount=100
SCHEDULED op=2 due=500
SCHEDULED op=3 due=500
TICK now=499
ABORTED op=2
TICK now=500
OK deposit acct=1 amount=25
SCHEDULED op=4 due=600
TIMEOUT op=4
TICK now=600
SCHEDULED op=5 due=700
CANCELLED op=5
TICK now=700
DUPLICATE op=5
STATUS main=100 reserve=25 processed=5 now=700
BYE";
    assert_eq!(stdout_text(&out), expected);
}

#[test]
fn invalid_input_is_typed_and_does_not_abort_the_loop() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = temp.file("bank_events.exe");
    let compiled = axiom(&[
        "compile",
        "examples/bank_events.ax",
        "--z3",
        &z3,
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));

    let trace = "\
hello
deposit 00000000 00000000 000000000100
deposit 00000001 00000009 000000000100
deposit 00000001 00000000 000000000000
tick 000000000001
tick 000000000000
status
";
    let (seen, timers) = bank_arrays();
    let out = run_with_stdin_env(&exe, &[&seen, &timers], trace, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "\
ERR unknown command
ERR invalid deposit
ERR invalid deposit
ERR invalid deposit
TICK now=1
ERR invalid tick
STATUS main=0 reserve=0 processed=0 now=1
BYE"
    );
}

#[test]
fn bad_balance_or_lost_idempotency_is_rejected_before_build() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = fs::read_to_string("examples/bank_events.ax").unwrap();

    let bad_balance = source.replacen(
        "main_balance: s.main_balance - amount,",
        "main_balance: s.main_balance - amount - 1,",
        1,
    );
    assert_ne!(source, bad_balance);
    let out = check_source(&temp, "bad_balance", &bad_balance, &z3);
    assert!(!out.status.success(), "{}", stdout_text(&out));
    assert!(
        stderr_text(&out).contains("counterexample")
            || stdout_text(&out).contains("counterexample"),
        "{}/{}",
        stdout_text(&out),
        stderr_text(&out)
    );

    let lost_idempotency = source.replacen("if seen[op] == 1 {", "if false {", 1);
    assert_ne!(source, lost_idempotency);
    let out = check_source(&temp, "lost_idempotency", &lost_idempotency, &z3);
    assert!(!out.status.success(), "{}", stdout_text(&out));
    assert!(
        stderr_text(&out).contains("counterexample")
            || stdout_text(&out).contains("counterexample"),
        "{}/{}",
        stdout_text(&out),
        stderr_text(&out)
    );
}

#[test]
fn event_loop_uses_clock_effect_and_rejects_undeclared_clock() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
entry proc main() -> Integer
    effects clock
    ensure result >= 0
{
    let value: Integer = call now_ms();
    return value;
}
";
    let checked = check_source(&temp, "clock_ok", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = temp.file("clock_ok.exe");
    let compiled = axiom(&[
        "compile",
        temp.file("clock_ok.ax").to_str().unwrap(),
        "--z3",
        &z3,
        "--time-ms",
        "20000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert!(stdout_text(&out).parse::<u128>().is_ok());

    let undeclared = source.replace("effects clock\n", "");
    let out = check_source(&temp, "clock_bad", &undeclared, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("effect clock is used but not declared"),
        "{}",
        stderr_text(&out)
    );
}

#[test]
fn long_event_loop_keeps_arena_bounded() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = temp.file("bank_events.exe");
    let compiled = axiom(&[
        "compile",
        "examples/bank_events.ax",
        "--z3",
        &z3,
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));

    let (seen, timers) = bank_arrays();
    let short_trace = "status\n".repeat(50);
    let long_trace = "status\n".repeat(1000);
    let short = run_with_stdin_env(
        &exe,
        &[&seen, &timers],
        &short_trace,
        &[("AXIOM_ARENA_STATS", "1")],
    );
    assert!(short.status.success(), "{}", stderr_text(&short));
    let long = run_with_stdin_env(
        &exe,
        &[&seen, &timers],
        &long_trace,
        &[("AXIOM_ARENA_STATS", "1")],
    );
    assert!(long.status.success(), "{}", stderr_text(&long));

    fn peak_live(stderr: &str) -> Option<usize> {
        stderr
            .lines()
            .find(|line| line.contains("peak_live="))
            .and_then(|line| {
                line.split_whitespace()
                    .find_map(|part| part.strip_prefix("peak_live="))
            })
            .and_then(|value| value.parse().ok())
    }
    let short_peak = peak_live(&stderr_text(&short)).expect("short arena stats");
    let long_peak = peak_live(&stderr_text(&long)).expect("long arena stats");
    assert!(
        long_peak <= short_peak + 4,
        "long loop leaked: short={short_peak} long={long_peak}"
    );
    assert!(long_peak < 500, "unexpected arena peak {long_peak}");
    let long_out = stdout_text(&long);
    let lines: Vec<&str> = long_out.lines().collect();
    assert_eq!(lines.len(), 1001);
    assert_eq!(lines[999], "STATUS main=0 reserve=0 processed=0 now=0");
    assert_eq!(lines[1000], "BYE");
}
