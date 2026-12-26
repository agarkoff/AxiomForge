#![cfg(windows)]
use std::process::Command;
fn cli(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args(args)
        .output()
        .unwrap()
}
#[test]
fn cli_limits_are_fail_closed() {
    for flags in [
        ["--time-ms", "0"],
        ["--memory-mb", "1"],
        ["--candidates", "0"],
        ["--steps", "1"],
        ["--nodes", "1"],
    ] {
        let out = cli(&["check", "examples/max.ax", flags[0], flags[1], "--stats"]);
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
    let out = cli(&[
        "check",
        "examples/domain.ax",
        "--candidates",
        "1",
        "--stats",
    ]);
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(error.contains("BUDGET_EXHAUSTED: candidates"), "{error}");
    assert!(error.contains("candidates=2"), "{error}");
}
#[test]
fn supervised_success_and_statistics() {
    let out = cli(&["synthesize", "examples/delivery.ax", "--stats"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("if member"));
    assert!(String::from_utf8_lossy(&out.stderr).contains("candidates=1"));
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
}
