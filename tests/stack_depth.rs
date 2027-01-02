use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);

impl Temp {
    fn new(name: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "axiom-stack-{name}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn file(&self, name: &str, source: &str) -> PathBuf {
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

fn axiom(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn compile_long_boolean_chain_does_not_overflow_stack() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new("compile-or");
    let source = r#"
fn is_known_status(s: Integer) -> Bool
    ensure true
    body s == 5 or s == 6 or s == 7 or s == 8 or s == 9 or s == 10 or s == 11 or s == 12 or s == 13 or s == 14 or s == 15 or s == 16 or s == 17 or s == 18 or s == 19 or s == 20 or s == 21 or s == 22 or s == 23 or s == 24

entry proc run_status(s: Integer) -> Integer
    require s >= 0
    ensure result >= 0
{
    if is_known_status(s) {
        return s;
    }
    return 0;
}
"#;
    let path = temp.file("long_or.ax", source);
    let exe = temp.0.join("long_or.exe");
    let out = axiom(&[
        "compile",
        path.to_str().unwrap(),
        "--z3",
        &z3,
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(exe.exists(), "compiled binary was not written");
}

#[test]
fn test_command_with_long_call_chain_does_not_overflow_stack() {
    let temp = Temp::new("test-and");
    let source = r#"
fn digit_at(s: Text, i: Integer) -> Bool
    require 0 <= i and i < length(s)
    ensure true
    body text_index_of("0123456789", slice(s, i, i + 1)) >= 0

fn snils_ok(s: Text) -> Bool
    ensure true
    body if length(s) != 11 then false
    else digit_at(s, 0) and digit_at(s, 1) and digit_at(s, 2) and digit_at(s, 3) and digit_at(s, 4) and
        digit_at(s, 5) and digit_at(s, 6) and digit_at(s, 7) and digit_at(s, 8) and digit_at(s, 9) and digit_at(s, 10)
"#;
    let path = temp.file("snils.ax", source);
    let out = axiom(&[
        "test",
        path.to_str().unwrap(),
        "--trials",
        "1",
        "--format=text",
    ]);
    assert!(
        out.status.success(),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("held"),
        "unexpected output:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
}
