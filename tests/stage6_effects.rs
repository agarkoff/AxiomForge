#![cfg(windows)]
use num_bigint::BigInt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-stage6-effects-{}-{}",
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
        "--no-synth",
        "--time-ms",
        "20000",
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
        "20000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{name}: {}", stderr_text(&out));
    exe
}

const CLOCK_RANDOM: &str = "\
entry proc main(bound: Integer) -> Integer
    effects clock, random
    require bound > 0
    ensure result >= 0 and result < bound
{
    let started: Integer = call now_ms();
    call sleep_ms(5);
    let finished: Integer = call now_ms();
    assert started >= 0;
    assert finished >= 0;
    let value: Integer = call random_bounded(bound);
    return value;
}
";

#[test]
fn typed_clock_and_random_contracts_are_enforced() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let checked = check_source(&temp, "clock_random", CLOCK_RANDOM, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    assert!(stdout_text(&checked).contains("main: verified proc"));

    let missing_clock = "\
entry proc main() -> Integer
    effects random
    ensure true
{
    let t: Integer = call now_ms();
    return t;
}
";
    let out = check_source(&temp, "missing_clock", missing_clock, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("effect clock is used but not declared"),
        "{}",
        stderr_text(&out)
    );

    let missing_random = "\
entry proc main() -> Integer
    effects clock
    ensure true
{
    let r: Integer = call random_bounded(10);
    return r;
}
";
    let out = check_source(&temp, "missing_random", missing_random, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("effect random is used but not declared"),
        "{}",
        stderr_text(&out)
    );

    let missing_bound = "\
entry proc main(bound: Integer) -> Integer
    effects random
    ensure true
{
    let r: Integer = call random_bounded(bound);
    return r;
}
";
    let out = check_source(&temp, "missing_bound", missing_bound, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("positive bound"),
        "{}",
        stderr_text(&out)
    );

    let negative_sleep = "\
entry proc main() -> Integer
    effects clock
    ensure true
{
    call sleep_ms(-1);
    return 0;
}
";
    let out = check_source(&temp, "negative_sleep", negative_sleep, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("non-negative duration"),
        "{}",
        stderr_text(&out)
    );

    let impossible_range = "\
entry proc main(bound: Integer) -> Integer
    effects random
    require bound > 0
    ensure result >= bound
{
    let r: Integer = call random_bounded(bound);
    return r;
}
";
    let out = check_source(&temp, "impossible_range", impossible_range, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("counterexample"),
        "{}",
        stderr_text(&out)
    );
}

#[test]
fn typed_effects_execute_natively_and_reproducibly() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_source(&temp, "clock_random", CLOCK_RANDOM, &z3);

    let first = run_with_env(&exe, &["100"], &[("AXIOM_RANDOM_SEED", "42")]);
    assert!(first.status.success(), "{}", stderr_text(&first));
    let second = run_with_env(&exe, &["100"], &[("AXIOM_RANDOM_SEED", "42")]);
    assert!(second.status.success(), "{}", stderr_text(&second));
    let other = run_with_env(&exe, &["100"], &[("AXIOM_RANDOM_SEED", "43")]);
    assert!(other.status.success(), "{}", stderr_text(&other));
    let value: i64 = stdout_text(&first).parse().unwrap();
    assert!((0..100).contains(&value));
    assert_eq!(stdout_text(&first), stdout_text(&second));
    let other_value: i64 = stdout_text(&other).parse().unwrap();
    assert!((0..100).contains(&other_value));

    let huge = "1000000000000000000000000000000";
    let out = run_with_env(&exe, &[huge], &[("AXIOM_RANDOM_SEED", "7")]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let produced = BigInt::parse_bytes(stdout_text(&out).as_bytes(), 10).unwrap();
    let bound = BigInt::parse_bytes(huge.as_bytes(), 10).unwrap();
    assert!(produced >= BigInt::from(0) && produced < bound);

    let clock = "\
entry proc main() -> Bool
    effects clock
    ensure true
{
    let before: Integer = call now_ms();
    call sleep_ms(10);
    let after: Integer = call now_ms();
    return before >= 0 and after >= before and after - before >= 5;
}
";
    let exe = compile_source(&temp, "clock_monotonic", clock, &z3);
    let out = run_with_env(&exe, &[], &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "true");
}
