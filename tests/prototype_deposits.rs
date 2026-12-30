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
            "axiom-deposits-{}-{}",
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

fn core_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("prototype/deposits/core.ax")
}

#[test]
fn verified_deposit_core_native_protocol() {
    let Some(z3) = z3() else {
        return;
    };
    let core = core_path();
    let checked = axiom(&[
        "check",
        core.to_str().unwrap(),
        "--z3",
        &z3,
        "--no-synth",
        "--time-ms",
        "20000",
    ]);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(
        summary.contains("Deposit: verified record invariant"),
        "{summary}"
    );
    assert!(summary.contains("open: verified proc"), "{summary}");
    assert!(summary.contains("apply: verified proc"), "{summary}");
    assert!(summary.contains("main: verified proc"), "{summary}");

    let temp = Temp::new();
    let exe = temp.file("deposit_core.exe");
    let compiled = axiom(&[
        "compile",
        core.to_str().unwrap(),
        "--z3",
        &z3,
        "--no-synth",
        "--time-ms",
        "20000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));

    for (args, expected) in [
        (["0", "7", "0", "0", "1000"], "APPLIED 1000 0 0 1000"),
        (["1", "7", "1000", "0", "250"], "APPLIED 1250 0 1 250"),
        (["2", "7", "1250", "0", "2000"], "REJECTED 2"),
        (["2", "7", "1250", "0", "250"], "APPLIED 1000 0 2 250"),
        (["3", "7", "1000", "0", "0"], "APPLIED 0 1 3 1000"),
        (["1", "7", "0", "1", "10"], "REJECTED 1"),
        (["1", "7", "1000", "0", "0"], "REJECTED 3"),
    ] {
        let out = run(&exe, &args);
        assert!(out.status.success(), "{args:?}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{args:?}");
    }

    let invalid = run(&exe, &["1", "7", "1000", "0", "-1"]);
    assert_eq!(invalid.status.code(), Some(3), "{}", stderr_text(&invalid));
}

#[test]
fn broken_balance_contract_is_rejected() {
    let Some(z3) = z3() else {
        return;
    };
    let source = fs::read_to_string(core_path()).unwrap();
    let broken = source.replacen(
        "nd.balance == d.balance + amount",
        "nd.balance == d.balance",
        1,
    );
    assert_ne!(source, broken);
    let temp = Temp::new();
    let src = temp.file("broken_deposit.ax");
    fs::write(&src, broken).unwrap();
    let out = axiom(&[
        "check",
        src.to_str().unwrap(),
        "--z3",
        &z3,
        "--no-synth",
        "--time-ms",
        "20000",
    ]);
    assert!(
        !out.status.success(),
        "broken balance contract must not verify: {}",
        stdout_text(&out)
    );
}
