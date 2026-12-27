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
            "axiom-stage5-{}-{}",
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
fn stderr_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).trim().to_string()
}
fn stdout_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}
fn run(path: &Path, args: &[&str]) -> Output {
    Command::new(path).args(args).output().unwrap()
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
        "--time-ms",
        "20000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{name}: {}", stderr_text(&out));
    exe
}

#[test]
fn native_accounts_example() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let checked = axiom(&[
        "check",
        "examples/accounts.ax",
        "--z3",
        &z3,
        "--time-ms",
        "20000",
    ]);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(
        summary.contains("Account: verified record invariant"),
        "{summary}"
    );
    assert!(summary.contains("apply: verified proc"), "{summary}");
    assert!(summary.contains("run: verified proc"), "{summary}");

    let exe = temp.file("accounts.exe");
    let out = axiom(&[
        "compile",
        "examples/accounts.ax",
        "--z3",
        &z3,
        "--time-ms",
        "20000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    for (args, expected) in [
        (["100", "7", "0", "25"], "125"),
        (["100", "7", "1", "40"], "60"),
        (["100", "7", "1", "100"], "0"),
        (["0", "7", "0", "5"], "5"),
        (["0", "7", "1", "0"], "0"),
        (
            [
                "1000000000000000000000000000000",
                "7",
                "1",
                "999999999999999999999999999999",
            ],
            "1",
        ),
    ] {
        let run_out = run(&exe, &args);
        assert!(
            run_out.status.success(),
            "{args:?}: {}",
            stderr_text(&run_out)
        );
        assert_eq!(stdout_text(&run_out), expected, "{args:?}");
    }
    for args in [
        vec!["100", "7", "1", "101"],
        vec!["-1", "7", "0", "5"],
        vec!["100", "7", "2", "5"],
        vec!["100", "7", "0", "-1"],
    ] {
        let run_out = run(&exe, &args);
        assert_eq!(run_out.status.code(), Some(3), "{args:?}");
        assert!(
            stderr_text(&run_out).contains("precondition violated"),
            "{args:?}: {}",
            stderr_text(&run_out)
        );
    }
    for args in [
        vec!["100", "7", "0"],
        vec!["100", "7", "0", "5", "1"],
        vec!["100", "7", "0", "not-an-int"],
    ] {
        let run_out = run(&exe, &args);
        assert_eq!(run_out.status.code(), Some(2), "{args:?}");
        assert!(run_out.stdout.is_empty(), "{args:?}");
    }
}

#[test]
fn record_invariant_domain_flow() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
record Account {
    balance: Integer,
    owner: Integer,
    invariant balance >= 0
}

proc read_balance(acc: Account) -> Integer
    ensure result >= 0
    ensure result == acc.balance
{
    return acc.balance;
}

entry proc run(balance: Integer, delta: Integer) -> Integer
    require balance >= 0
    require delta >= 0
    ensure result >= 0
{
    var acc: Account := Account { balance: balance, owner: 1 };
    acc := Account { balance: acc.balance + delta, owner: acc.owner };
    let r: Integer = call read_balance(acc);
    return r;
}
";
    let checked = check_source(&temp, "domain_flow", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = compile_source(&temp, "domain_flow", source, &z3);
    let out = run(&exe, &["10", "5"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "15");
    let out = run(&exe, &["10", "-1"]);
    assert_eq!(out.status.code(), Some(3));
}

#[test]
fn pure_functions_with_records_enums_and_nullary_variants() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
record Point {
    x: Integer,
    y: Integer,
    invariant x >= 0 and y >= 0
}

enum Shape {
    Dot,
    Segment(Integer),
    Box(Integer, Integer)
}

fn area(shape: Shape) -> Integer
    ensure match shape {
        Dot => result == 0,
        Segment(w) => result == w,
        Box(w, h) => result == w * h
    }
    body match shape {
        Dot => 0,
        Segment(w) => w,
        Box(w, h) => w * h
    }

fn move_x(p: Point, d: Integer) -> Point
    require d >= 0
    ensure result.x == p.x + d
    ensure result.y == p.y
    body Point { x: p.x + d, y: p.y }

entry fn calc(kind: Integer, a: Integer, b: Integer) -> Integer
    require kind == 0 or kind == 1 or kind == 2
    require a >= 0
    require b >= 0
    ensure result == (match (if kind == 0 then Shape::Dot else (if kind == 1 then Shape::Segment(a) else Shape::Box(a, b))) {
        Dot => 0,
        Segment(w) => w,
        Box(w, h) => w * h
    })
    body match (if kind == 0 then Shape::Dot else (if kind == 1 then Shape::Segment(a) else Shape::Box(a, b))) {
        Dot => 0,
        Segment(w) => w,
        Box(w, h) => w * h
    }
";
    let exe = compile_source(&temp, "shapes", source, &z3);
    for (args, expected) in [
        (["0", "3", "4"], "0"),
        (["1", "3", "4"], "3"),
        (["2", "3", "4"], "12"),
    ] {
        let out = run(&exe, &args);
        assert!(out.status.success(), "{args:?}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{args:?}");
    }
}

#[test]
fn rejects_invariant_violations_with_counterexamples() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "invariant_bad",
            "record Account {
    balance: Integer,
    invariant balance >= 0
}
entry proc bad(balance: Integer) -> Integer
    ensure true
{
    let acc: Account = Account { balance: balance };
    return acc.balance;
}
",
            "counterexample",
        ),
        (
            "withdraw_unchecked",
            "record Account {
    balance: Integer,
    invariant balance >= 0
}
enum Operation {
    Deposit(Integer),
    Withdraw(Integer)
}
entry proc bad(balance: Integer, amount: Integer) -> Integer
    require balance >= 0
    ensure result >= 0
{
    let op: Operation = Operation::Withdraw(amount);
    let next: Account = match op {
        Deposit(a) => Account { balance: balance + a },
        Withdraw(a) => Account { balance: balance - a }
    };
    return next.balance;
}
",
            "counterexample",
        ),
        (
            "invariant_undefined",
            "record Ratio {
    numerator: Integer,
    denominator: Integer,
    invariant 10 / denominator >= 0
}
entry proc bad(n: Integer, d: Integer) -> Integer
    ensure true
{
    return n;
}
",
            "counterexample",
        ),
    ];
    for (name, source, needle) in cases {
        let out = check_source(&temp, name, source, &z3);
        assert!(!out.status.success(), "{name}: unexpectedly accepted");
        let err = stderr_text(&out);
        assert!(err.contains(needle), "{name}: {err}");
    }
}

#[test]
fn rejects_invalid_record_enum_and_match_programs() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let prelude = "\
record Account {
    balance: Integer,
    owner: Integer,
    invariant balance >= 0
}
enum Operation {
    Deposit(Integer),
    Withdraw(Integer)
}
entry proc test_case(x: Integer) -> Integer
    ensure true
{
";
    let cases = [
        (
            "non_exhaustive",
            "    let op: Operation = Operation::Deposit(x);
    let r: Integer = match op {
        Deposit(a) => a
    };
    return r;
",
            "not exhaustive",
        ),
        (
            "unknown_variant_constructor",
            "    let op: Operation = Operation::Transfer(x);
    return x;
",
            "unknown variant Transfer",
        ),
        (
            "unknown_variant_arm",
            "    let op: Operation = Operation::Deposit(x);
    let r: Integer = match op {
        Deposit(a) => a,
        Transfer(a) => a,
        Withdraw(a) => a
    };
    return r;
",
            "does not belong to Operation",
        ),
        (
            "wrong_payload_arity",
            "    let op: Operation = Operation::Deposit(x, x);
    return x;
",
            "wrong payload arity",
        ),
        (
            "wrong_payload_type",
            "    let op: Operation = Operation::Deposit(true);
    return x;
",
            "type mismatch in Operation::Deposit",
        ),
        (
            "missing_field",
            "    let acc: Account = Account { balance: x };
    return acc.balance;
",
            "missing fields in constructor Account",
        ),
        (
            "unknown_field",
            "    let acc: Account = Account { balance: x, owner: x, extra: x };
    return acc.balance;
",
            "unknown field extra in Account",
        ),
        (
            "duplicate_field_constructor",
            "    let acc: Account = Account { balance: x, balance: x, owner: x };
    return acc.balance;
",
            "duplicate field balance in Account",
        ),
        (
            "wrong_field_type",
            "    let acc: Account = Account { balance: true, owner: x };
    return x;
",
            "type mismatch for field balance in Account",
        ),
        (
            "record_equality",
            "    let a: Account = Account { balance: x, owner: x };
    let b: Account = Account { balance: x, owner: x };
    let same: Bool = a == b;
    return x;
",
            "equality expects matching scalar types",
        ),
        (
            "enum_equality",
            "    let a: Operation = Operation::Deposit(x);
    let b: Operation = Operation::Deposit(x);
    let same: Bool = a != b;
    return x;
",
            "equality expects matching scalar types",
        ),
        (
            "duplicate_arm",
            "    let op: Operation = Operation::Deposit(x);
    let r: Integer = match op {
        Deposit(a) => a,
        Deposit(a) => a,
        Withdraw(a) => a
    };
    return r;
",
            "duplicate match arm Deposit",
        ),
        (
            "wrong_pattern_arity",
            "    let op: Operation = Operation::Deposit(x);
    let r: Integer = match op {
        Deposit(a, b) => a,
        Withdraw(a) => a
    };
    return r;
",
            "wrong pattern arity for Deposit",
        ),
        (
            "match_arms_different_types",
            "    let op: Operation = Operation::Deposit(x);
    let r: Integer = match op {
        Deposit(a) => true,
        Withdraw(a) => a
    };
    return r;
",
            "match arms have different types",
        ),
        (
            "match_non_enum",
            "    let r: Integer = match x {
        Deposit(a) => a,
        Withdraw(a) => a
    };
    return r;
",
            "match expects an enum value",
        ),
        (
            "field_on_integer",
            "    let y: Integer = x.balance;
    return y;
",
            "field access expects a record",
        ),
    ];
    for (name, body, needle) in cases {
        let source = format!("{prelude}{body}}}\n");
        let out = check_source(&temp, name, &source, &z3);
        assert!(!out.status.success(), "{name}: unexpectedly accepted");
        let err = stderr_text(&out);
        assert!(err.contains(needle), "{name}: {err}");
    }
    let declaration_cases = [
        (
            "entry_record_param",
            "record A { value: Integer }\nentry proc f(a: A) -> Integer\n    ensure true\n{\n    return a.value;\n}\n",
            "record/enum entry parameters and results are not supported in this slice",
        ),
        (
            "entry_enum_result",
            "enum E { One }\nentry fn f() -> E\n    ensure true\n    body E::One\n",
            "record/enum entry parameters and results are not supported in this slice",
        ),
        (
            "non_bool_invariant",
            "record A { value: Integer, invariant value }\nentry fn f() -> Integer\n    ensure result == 0\n    body 0\n",
            "record invariant must be Bool",
        ),
        (
            "field_bool",
            "record A { flag: Bool }\nentry fn f() -> Integer\n    ensure result == 0\n    body 0\n",
            "field flag must be Integer in this slice",
        ),
        (
            "payload_bool",
            "enum E { Flag(Bool) }\nentry fn f() -> Integer\n    ensure result == 0\n    body 0\n",
            "payload of Flag must be Integer in this slice",
        ),
        (
            "duplicate_field_across_records",
            "record A { value: Integer }\nrecord B { value: Integer }\nentry fn f() -> Integer\n    ensure result == 0\n    body 0\n",
            "duplicate field name value across records",
        ),
        (
            "duplicate_variant_across_enums",
            "enum A { None }\nenum B { None }\nentry fn f() -> Integer\n    ensure result == 0\n    body 0\n",
            "duplicate variant name None across enums",
        ),
        (
            "empty_record",
            "record A { }\nentry fn f() -> Integer\n    ensure result == 0\n    body 0\n",
            "record must have at least one field",
        ),
        (
            "empty_enum",
            "enum E { }\nentry fn f() -> Integer\n    ensure result == 0\n    body 0\n",
            "enum must have at least one variant",
        ),
        (
            "recursive_invariant",
            "record A { x: Integer, invariant (A { x: 0 }).x >= 0 }\nentry proc f() -> Integer\n    ensure result == 0\n{\n    return 0;\n}\n",
            "recursive record invariant A",
        ),
    ];
    for (name, source, needle) in declaration_cases {
        let out = check_source(&temp, name, source, &z3);
        assert!(!out.status.success(), "{name}: unexpectedly accepted");
        let err = stderr_text(&out);
        assert!(err.contains(needle), "{name}: {err}");
    }
}
