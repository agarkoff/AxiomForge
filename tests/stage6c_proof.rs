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
            "axiom-stage6c-proof-{}-{}",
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
        "compile failed: {}",
        stderr_text(&out)
    );
    exe
}

const RACE_SOURCE: &str = r#"
record Counter {
    x: Integer,
    tmp1: Integer,
    tmp2: Integer,
    done1: Bool,
    done2: Bool
}

fn fresh() -> Counter
    ensure result.x == 0 and result.tmp1 == 0 and result.tmp2 == 0 and result.done1 == false and result.done2 == false
    body Counter { x: 0, tmp1: 0, tmp2: 0, done1: false, done2: false }

fn load1(s: Counter) -> Counter
    require not s.done1
    ensure result.x == s.x and result.tmp1 == s.x and result.tmp2 == s.tmp2 and result.done1 == s.done1 and result.done2 == s.done2
    body s { tmp1: s.x }

fn store1(s: Counter) -> Counter
    require not s.done1
    ensure result.x == s.tmp1 + 1 and result.tmp1 == s.tmp1 and result.tmp2 == s.tmp2 and result.done1 == true and result.done2 == s.done2
    body s { x: s.tmp1 + 1, done1: true }

fn load2(s: Counter) -> Counter
    require not s.done2
    ensure result.x == s.x and result.tmp1 == s.tmp1 and result.tmp2 == s.x and result.done1 == s.done1 and result.done2 == s.done2
    body s { tmp2: s.x }

fn store2(s: Counter) -> Counter
    require not s.done2
    ensure result.x == s.tmp2 + 1 and result.tmp1 == s.tmp1 and result.tmp2 == s.tmp2 and result.done1 == s.done1 and result.done2 == true
    body s { x: s.tmp2 + 1, done2: true }

concurrent LostUpdate {
    state: Counter
    init: fresh
    terminal: state.done1 and state.done2
    invariant: state.x == 0 or state.x == 1 or state.x == 2
    invariant: (state.done1 and state.done2) ==> state.x == 2

    task First {
        action: load1
        action: store1
    }
    task Second {
        action: load2
        action: store2
    }
}
"#;

const ATOMIC_SOURCE: &str = r#"
record Counter {
    x: Integer,
    done1: Bool,
    done2: Bool
}

fn fresh() -> Counter
    ensure result.x == 0 and result.done1 == false and result.done2 == false
    body Counter { x: 0, done1: false, done2: false }

fn step1(s: Counter) -> Counter
    require not s.done1
    ensure result.x == s.x + 1 and result.done1 == true and result.done2 == s.done2
    body s { x: s.x + 1, done1: true }

fn step2(s: Counter) -> Counter
    require not s.done2
    ensure result.x == s.x + 1 and result.done1 == s.done1 and result.done2 == true
    body s { x: s.x + 1, done2: true }

concurrent AtomicCounter {
    state: Counter
    init: fresh
    terminal: state.done1 and state.done2
    invariant: state.x >= 0 and state.x <= 2
    invariant: state.x == (if state.done1 then 1 else 0) + (if state.done2 then 1 else 0)

    task First {
        action: step1
    }
    task Second {
        action: step2
    }
}
"#;

const RG_SOURCE: &str = r#"
record Balance {
    amount: Integer
}

fn zero() -> Balance
    ensure result.amount == 0
    body Balance { amount: 0 }

fn add_one(s: Balance) -> Balance
    ensure result.amount == s.amount + 1
    body s { amount: s.amount + 1 }

fn sub_one(s: Balance) -> Balance
    require s.amount > 0
    ensure result.amount == s.amount - 1
    body s { amount: s.amount - 1 }

concurrent RgBalance {
    state: Balance
    init: zero
    invariant: state.amount >= 0

    task Up {
        action: add_one
        guarantee: state.amount == old(state).amount + 1
        rely: state.amount == old(state).amount + 1 or (state.amount == old(state).amount - 1 and old(state).amount > 0)
    }
    task Down {
        action: sub_one
        guarantee: state.amount == old(state).amount - 1 and old(state).amount > 0
        rely: state.amount == old(state).amount + 1 or (state.amount == old(state).amount - 1 and old(state).amount > 0)
    }
}
"#;

const LINEAR_SOURCE: &str = r#"
record PCounter {
    a: Integer,
    b: Integer
}

record ACounter {
    total: Integer
}

fn pc_zero() -> PCounter
    ensure result.a == 0 and result.b == 0
    body PCounter { a: 0, b: 0 }

fn ac_zero() -> ACounter
    ensure result.total == 0
    body ACounter { total: 0 }

fn inc_a(c: PCounter) -> PCounter
    ensure result.a == c.a + 1 and result.b == c.b
    body c { a: c.a + 1 }

fn inc_b(c: PCounter) -> PCounter
    ensure result.a == c.a and result.b == c.b + 1
    body c { b: c.b + 1 }

fn abs_inc(s: ACounter) -> ACounter
    ensure result.total == s.total + 1
    body s { total: s.total + 1 }

fn relates(c: PCounter, ab: ACounter) -> Bool
    ensure result == (ab.total == c.a + c.b)
    body ab.total == c.a + c.b

concurrent PCounterSpec {
    state: PCounter
    init: pc_zero
    invariant: state.a >= 0 and state.b >= 0
    abstract: ACounter
    abstract_init: ac_zero
    relation: relates

    task A {
        action: inc_a maps abs_inc
    }
    task B {
        action: inc_b maps abs_inc
    }
}
"#;

const LIVE_SOURCE: &str = r#"
record Job {
    remaining: Integer,
    done: Bool
}

fn job_new() -> Job
    ensure result.remaining == 3 and result.done == false
    body Job { remaining: 3, done: false }

fn work(s: Job) -> Job
    require s.remaining > 0 and not s.done
    ensure result.remaining == s.remaining - 1 and result.done == (s.remaining == 1)
    body Job { remaining: s.remaining - 1, done: s.remaining == 1 }

concurrent JobCompletion {
    state: Job
    init: job_new
    terminal: state.done
    invariant: state.remaining >= 0
    invariant: state.done == (state.remaining == 0)

    task Worker {
        action: work
    }

    liveness Finish {
        from: state.remaining > 0
        to: state.done
        measure: state.remaining
        fairness: task Worker
    }
}
"#;

const PAYMENT_SOURCE: &str = r#"
record Payment {
    applied: Integer,
    timed_out: Bool,
    observed: Integer
}

fn pay_new() -> Payment
    ensure result.applied == 0 and result.timed_out == false and result.observed == 0
    body Payment { applied: 0, timed_out: false, observed: 0 }

fn pay_commit(s: Payment) -> Payment
    require s.applied == 0
    ensure result.applied == s.applied + 1 and result.observed == 1 and result.timed_out == false
    body s { applied: s.applied + 1, observed: 1, timed_out: false }

fn pay_timeout(s: Payment) -> Payment
    require s.observed == 0
    ensure result.observed == 2 and result.timed_out == true and result.applied == s.applied
    body s { observed: 2, timed_out: true }

fn pay_retry(s: Payment) -> Payment
    require s.observed == 2 and s.applied == 0
    ensure result.observed == 0 and result.applied == s.applied and result.timed_out == false
    body s { observed: 0, timed_out: false }

fn pay_late_commit(s: Payment) -> Payment
    require s.observed == 2 and s.applied == 0
    ensure result.applied == s.applied + 1 and result.observed == s.observed and result.timed_out == s.timed_out
    body s { applied: s.applied + 1 }

concurrent IdempotentPayment {
    state: Payment
    init: pay_new
    terminal: (state.observed == 1 and state.applied == 1) or (state.observed == 2 and state.applied == 1)
    invariant: state.applied >= 0 and state.applied <= 1
    invariant: state.observed >= 0 and state.observed <= 2
    invariant: state.observed == 0 ==> state.applied == 0
    invariant: state.observed == 1 ==> state.applied == 1
    invariant: state.timed_out == (state.observed == 2)

    task Client {
        action: pay_retry
    }
    task Server {
        action: pay_commit
    }
    task Environment {
        environment: true
        action: pay_timeout
        action: pay_late_commit
    }
}
"#;

#[test]
fn concurrent_example_verified() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = include_str!("../examples/concurrent_contracts.ax");
    let out = check_source(&temp, "example", source, &z3);
    let stdout = stdout_text(&out);
    assert!(out.status.success(), "{}", stderr_text(&out));
    for name in [
        "RgBalance",
        "ShardCounterSpec",
        "JobCompletion",
        "IdempotentPayment",
    ] {
        assert!(
            stdout.contains(&format!("{name}: verified concurrent contract")),
            "{stdout}"
        );
    }
}

#[test]
fn atomic_counter_proved_and_lost_update_rejected() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let ok = check_source(&temp, "atomic", ATOMIC_SOURCE, &z3);
    assert!(ok.status.success(), "{}", stderr_text(&ok));
    assert!(stdout_text(&ok).contains("AtomicCounter: verified concurrent contract"));

    let race = check_source(&temp, "race", RACE_SOURCE, &z3);
    assert!(!race.status.success(), "lost update must be rejected");
    let err = stderr_text(&race);
    assert!(err.contains("counterexample"), "{err}");
    assert!(
        err.contains("concurrent invariant preservation LostUpdate First.store1"),
        "{err}"
    );
}

#[test]
fn rely_guarantee_checks_guarantees_and_adequacy() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let ok = check_source(&temp, "rg", RG_SOURCE, &z3);
    assert!(ok.status.success(), "{}", stderr_text(&ok));

    let bad_guarantee = RG_SOURCE.replace(
        "guarantee: state.amount == old(state).amount + 1",
        "guarantee: state.amount == old(state).amount + 2",
    );
    let out = check_source(&temp, "rg-bad-guarantee", &bad_guarantee, &z3);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("concurrent guarantee RgBalance Up.add_one"),
        "{err}"
    );
    assert!(err.contains("counterexample"), "{err}");

    let optimistic_rely = RG_SOURCE.replace(
        "rely: state.amount == old(state).amount + 1 or (state.amount == old(state).amount - 1 and old(state).amount > 0)",
        "rely: state.amount >= old(state).amount",
    );
    let out = check_source(&temp, "rg-optimistic", &optimistic_rely, &z3);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("concurrent rely adequacy RgBalance Up"),
        "{err}"
    );
}

#[test]
fn linearizability_accepts_refinement_and_rejects_bad_mapping() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let ok = check_source(&temp, "linear", LINEAR_SOURCE, &z3);
    assert!(ok.status.success(), "{}", stderr_text(&ok));
    assert!(stdout_text(&ok).contains("PCounterSpec: verified concurrent contract"));

    let bad = LINEAR_SOURCE.replace("action: inc_a maps abs_inc", "action: inc_a maps stutter");
    let out = check_source(&temp, "linear-bad", &bad, &z3);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("concurrent linearizability PCounterSpec A.inc_a"),
        "{err}"
    );
    assert!(err.contains("counterexample"), "{err}");
}

#[test]
fn deadlock_freedom_reports_unreachable_enabled_set() {
    let Some(z3) = z3() else {
        return;
    };
    let deadlock = r#"
record Turn {
    turn: Integer
}

fn turn_zero() -> Turn
    ensure result.turn == 0
    body Turn { turn: 0 }

fn step_a(s: Turn) -> Turn
    require s.turn == 1
    ensure result.turn == 2
    body Turn { turn: 2 }

fn step_b(s: Turn) -> Turn
    require s.turn == 2
    ensure result.turn == 1
    body Turn { turn: 1 }

concurrent DeadlockSpec {
    state: Turn
    init: turn_zero
    invariant: state.turn >= 0
    terminal: state.turn == 3

    task A {
        action: step_a
    }
    task B {
        action: step_b
    }
}
"#;
    let temp = Temp::new();
    let out = check_source(&temp, "deadlock", deadlock, &z3);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("concurrent deadlock freedom DeadlockSpec"),
        "{err}"
    );
    assert!(err.contains("counterexample"), "{err}");

    let fixed = deadlock
        .replace("terminal: state.turn == 3", "terminal: state.turn == 0")
        .replace(
            "invariant: state.turn >= 0",
            "invariant: state.turn >= 0 and state.turn <= 2",
        );
    let out = check_source(&temp, "deadlock-fixed", &fixed, &z3);
    assert!(out.status.success(), "{}", stderr_text(&out));
}

#[test]
fn liveness_requires_rank_and_weak_fairness_assumptions() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let ok = check_source(&temp, "live", LIVE_SOURCE, &z3);
    assert!(ok.status.success(), "{}", stderr_text(&ok));
    assert!(stdout_text(&ok).contains("JobCompletion: verified concurrent contract"));

    let stagnant = LIVE_SOURCE.replace("measure: state.remaining", "measure: 0");
    let out = check_source(&temp, "live-stagnant", &stagnant, &z3);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("concurrent liveness JobCompletion Finish measure decreases"),
        "{err}"
    );
    assert!(err.contains("counterexample"), "{err}");

    let env_source = LIVE_SOURCE.replace(
        "    task Worker {\n        action: work\n    }",
        "    task Worker {\n        environment: true\n        action: work\n    }",
    );
    let out = check_source(&temp, "live-env", &env_source, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("cannot rely on fairness of environment task"),
        "{}",
        stderr_text(&out)
    );
}

#[test]
fn partial_effect_invariant_quantifies_over_environment_outcomes() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let ok = check_source(&temp, "payment", PAYMENT_SOURCE, &z3);
    assert!(ok.status.success(), "{}", stderr_text(&ok));

    let duplicate = PAYMENT_SOURCE.replace(
        "fn pay_commit(s: Payment) -> Payment\n    require s.applied == 0\n",
        "fn pay_commit(s: Payment) -> Payment\n",
    );
    let out = check_source(&temp, "payment-dup", &duplicate, &z3);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("concurrent invariant preservation IdempotentPayment Server.pay_commit"),
        "{err}"
    );
}

#[test]
fn malformed_concurrent_contracts_are_rejected_by_typecheck() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let base = r#"
record S {
    x: Integer
}

fn init_s() -> S
    ensure result.x == 0
    body S { x: 0 }

fn inc(s: S) -> S
    ensure result.x == s.x + 1
    body s { x: s.x + 1 }

concurrent Bad {
    state: S
    init: init_s
    invariant: state.x >= 0
    task T {
        action: inc
    }
}
"#;
    let ok = check_source(&temp, "bad-ok", base, &z3);
    assert!(ok.status.success(), "{}", stderr_text(&ok));

    let unknown_action = base.replace("action: inc", "action: missing_action");
    let out = check_source(&temp, "bad-action", &unknown_action, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("unknown action function missing_action"),
        "{}",
        stderr_text(&out)
    );

    let missing_init = base.replace("init: init_s", "init: missing_init");
    let out = check_source(&temp, "bad-init", &missing_init, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("unknown init function missing_init"),
        "{}",
        stderr_text(&out)
    );

    let bad_signature = base.replace(
        "fn inc(s: S) -> S\n    ensure result.x == s.x + 1\n    body s { x: s.x + 1 }",
        "fn inc(s: S, n: Integer) -> S\n    ensure result.x == s.x + n\n    body s { x: s.x + n }",
    );
    let out = check_source(&temp, "bad-sig", &bad_signature, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("action inc must have signature (state) -> state"),
        "{}",
        stderr_text(&out)
    );

    let abstract_no_relation = base.replace(
        "    invariant: state.x >= 0",
        "    invariant: state.x >= 0\n    abstract: S\n    abstract_init: init_s\n    task T2 {\n        action: inc maps inc\n    }",
    );
    let out = check_source(&temp, "bad-abstract", &abstract_no_relation, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out)
            .contains("abstract, abstract_init and relation must be declared together"),
        "{}",
        stderr_text(&out)
    );

    let missing_maps = base
        .replace(
            "    invariant: state.x >= 0",
            "    invariant: state.x >= 0\n    abstract: S\n    abstract_init: init_s\n    relation: rel_eq",
        )
        .replace(
            "concurrent Bad {",
            "fn rel_eq(c: S, ab: S) -> Bool\n    ensure result == (ab.x == c.x)\n    body ab.x == c.x\n\nconcurrent Bad {",
        );
    let out = check_source(&temp, "bad-maps", &missing_maps, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("must declare maps abstract_action or maps stutter"),
        "{}",
        stderr_text(&out)
    );

    let unknown_fairness = base.replace(
        "    task T {\n        action: inc\n    }",
        "    task T {\n        action: inc\n    }\n    liveness L {\n        from: state.x >= 0\n        to: state.x > 0\n        measure: state.x\n        fairness: task Ghost\n    }",
    );
    let out = check_source(&temp, "bad-fairness", &unknown_fairness, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("unknown fairness task Ghost"),
        "{}",
        stderr_text(&out)
    );
}

#[test]
fn concurrent_declaration_is_root_only() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let lib = r#"
record S {
    x: Integer
}

fn init_s() -> S
    ensure result.x == 0
    body S { x: 0 }

fn inc(s: S) -> S
    ensure result.x == s.x + 1
    body s { x: s.x + 1 }

concurrent LibSpec {
    state: S
    init: init_s
    invariant: state.x >= 0
    task T {
        action: inc
    }
}
"#;
    let main = "import lib\n\nfn one() -> Integer\n    ensure result == 1\n    body 1\n";
    fs::write(temp.file("lib.ax"), lib).unwrap();
    let main_path = temp.file("main.ax");
    fs::write(&main_path, main).unwrap();
    let out = axiom(&[
        "check",
        main_path.to_str().unwrap(),
        "--z3",
        &z3,
        "--time-ms",
        "30000",
    ]);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("concurrent is only allowed in the root module"),
        "{}",
        stderr_text(&out)
    );
}

#[test]
fn concurrent_spec_compiles_away_into_native_binary() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = format!(
        "entry fn answer() -> Integer\n    ensure result == 42\n    body 42\n\n{}",
        ATOMIC_SOURCE
    );
    let exe = compile_source(&temp, "concurrent-bin", &source, &z3);
    let out = Command::new(exe).output().unwrap();
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "42");
}
