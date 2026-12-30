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
            "axiom-scheduler-{}-{}",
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

#[test]
fn deterministic_scheduler_example_orders_dedups_and_cancels() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let checked = axiom(&[
        "check",
        "examples/deterministic_scheduler.ax",
        "--z3",
        &z3,
        "--no-synth",
        "--time-ms",
        "30000",
    ]);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(summary.contains("emit_due: verified proc"), "{summary}");
    assert!(summary.contains("main: verified proc"), "{summary}");

    let exe = temp.file("scheduler.exe");
    let compiled = axiom(&[
        "compile",
        "examples/deterministic_scheduler.ax",
        "--z3",
        &z3,
        "--no-synth",
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = Command::new(&exe).output().unwrap();
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "-\nD\nA\nB\n-\n0");
}

#[test]
fn scheduler_effect_contracts_are_enforced() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();

    let positive_handle = "\
entry proc main() -> Integer
    effects scheduler
    ensure result > 0
{
    let handle: Integer = call scheduler_new();
    return handle;
}
";
    let out = check_source(&temp, "positive_handle", positive_handle, &z3);
    assert!(out.status.success(), "{}", stderr_text(&out));

    let missing_effect = "\
entry proc main() -> Integer
    effects console
    ensure true
{
    let handle: Integer = call scheduler_new();
    return handle;
}
";
    let out = check_source(&temp, "missing_effect", missing_effect, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("effect scheduler is used but not declared"),
        "{}",
        stderr_text(&out)
    );

    let negative_due = "\
entry proc main() -> Integer
    effects scheduler
    ensure true
{
    let handle: Integer = call scheduler_new();
    let ok: Bool = call scheduler_schedule(handle, 1, -5, \"late\");
    return 0;
}
";
    let out = check_source(&temp, "negative_due", negative_due, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("non-negative due time"),
        "{}",
        stderr_text(&out)
    );

    let zero_id = "\
entry proc main() -> Integer
    effects scheduler
    ensure true
{
    let handle: Integer = call scheduler_new();
    let ok: Bool = call scheduler_schedule(handle, 0, 10, \"id\");
    return 0;
}
";
    let out = check_source(&temp, "zero_id", zero_id, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("positive event id"),
        "{}",
        stderr_text(&out)
    );

    let negative_now = "\
entry proc main() -> Integer
    effects scheduler
    ensure true
{
    let handle: Integer = call scheduler_new();
    let due: Option<Integer> = call scheduler_next_due(handle, -1);
    return 0;
}
";
    let out = check_source(&temp, "negative_now", negative_now, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("non-negative now"),
        "{}",
        stderr_text(&out)
    );
}
