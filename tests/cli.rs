#![cfg(windows)]
use std::path::Path;
use std::process::Command;

fn cli(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args(args)
        .output()
        .unwrap()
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

#[test]
fn cli_limits_are_fail_closed() {
    let Some(z3) = z3() else {
        return;
    };
    for flags in [
        ["--time-ms", "0"],
        ["--time-ms", "1"],
        ["--steps", "1"],
        ["--nodes", "1"],
    ] {
        let out = cli(&[
            "check",
            "examples/max.ax",
            "--z3",
            &z3,
            flags[0],
            flags[1],
            "--stats",
        ]);
        assert!(!out.status.success(), "{flags:?}");
        assert!(
            out.stdout.is_empty(),
            "partial success escaped supervisor: {flags:?}"
        );
        assert!(!out.stderr.is_empty());
    }
}

#[test]
fn module_does_not_publish_partial_success() {
    let Some(z3) = z3() else {
        return;
    };
    let out = cli(&[
        "check",
        "examples/bugs/binary_search_oob.ax",
        "--z3",
        &z3,
        "--stats",
    ]);
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        error.contains("counterexample") || error.contains("error"),
        "{error}"
    );
}

#[test]
fn supervised_success_and_statistics() {
    let Some(z3) = z3() else {
        return;
    };
    let out = cli(&["check", "examples/delivery.ax", "--z3", &z3, "--stats"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("delivery: verified"));
    assert!(String::from_utf8_lossy(&out.stderr).contains("steps="));
}

#[test]
#[ignore = "set AXIOM_Z3 to the solver executable"]
fn supervised_solver() {
    let path = std::env::var("AXIOM_Z3").unwrap();
    let out = cli(&["check", "examples/max.ax", "--z3", &path, "--stats"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("max: verified"));
}
