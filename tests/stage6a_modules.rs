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
            "axiom-modules-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
    fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.file(name);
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
fn check_with_z3(path: &Path, z3: &str) -> Output {
    axiom(&[
        "check",
        path.to_str().unwrap(),
        "--z3",
        z3,
        "--no-synth",
        "--time-ms",
        "20000",
    ])
}
fn compile_with_z3(path: &Path, z3: &str, out: &Path) -> Output {
    axiom(&[
        "compile",
        path.to_str().unwrap(),
        "--z3",
        z3,
        "--no-synth",
        "--time-ms",
        "20000",
        "--out",
        out.to_str().unwrap(),
    ])
}

const LIB: &str = "\
record Point {
    x: Integer,
    y: Integer,
    invariant x >= 0
    invariant y >= 0
}

type Small = Integer[0..20]

const LIMIT: Integer = 10

fn add(a: Integer, b: Integer) -> Integer
    ensure result == a + b
    body a + b

proc bump(p: Point, amount: Integer) -> Point
    require amount >= 0
    require p.x + amount <= LIMIT
    ensure result.x == p.x + amount
    ensure result.y == p.y
{
    return Point { x: p.x + amount, y: p.y };
}
";

const MAIN: &str = "\
import lib as l

const DOUBLE_LIMIT: Integer = l.LIMIT * 2
const K: l.Small = l.LIMIT + 2

entry proc main(x: Integer, y: Integer) -> Integer
    require x >= 0 and y >= 0
    require x + 5 <= l.LIMIT
    ensure result == x + 29
{
    let p: l.Point = l.Point { x: x, y: y };
    let q: l.Point = call l.bump(p, 5);
    let k: l.Small = K;
    let n: Integer = l.add(q.x, 3);
    return n + DOUBLE_LIMIT + 1 + k - K;
}
";

#[test]
fn qualified_multi_module_program_checks_compiles_and_runs() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    temp.write("lib.ax", LIB);
    let main = temp.write("main.ax", MAIN);
    let checked = check_with_z3(&main, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(
        summary.contains("lib$Point: verified record invariant"),
        "{summary}"
    );
    assert!(summary.contains("lib$add: verified"), "{summary}");
    assert!(summary.contains("lib$bump: verified proc"), "{summary}");
    assert!(summary.contains("main: verified proc"), "{summary}");

    let exe = temp.file("main.exe");
    let compiled = compile_with_z3(&main, &z3, &exe);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = run(&exe, &["4", "2"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "33");
    let invalid = run(&exe, &["6", "2"]);
    assert_eq!(invalid.status.code(), Some(3), "{}", stderr_text(&invalid));
}

#[test]
fn transitive_imports_and_constants_work() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    temp.write(
        "c.ax",
        "\
const C: Integer = 7

fn triple(x: Integer) -> Integer
    ensure result == x * 3
    body x * 3
",
    );
    temp.write(
        "b.ax",
        "\
import c as cc

const B: Integer = cc.C + 1

fn compute(x: Integer) -> Integer
    ensure result == cc.triple(x) + B
    body cc.triple(x) + B
",
    );
    let main = temp.write(
        "a.ax",
        "\
import b as bb

const A: Integer = 2

entry fn main(x: Integer) -> Integer
    require x >= 0
    ensure result == bb.compute(x) + A
    body bb.compute(x) + A
",
    );
    let checked = check_with_z3(&main, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = temp.file("a.exe");
    let compiled = compile_with_z3(&main, &z3, &exe);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = run(&exe, &["5"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "25");
}

#[test]
fn imported_pure_function_can_be_used_in_body_and_contract() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    temp.write(
        "lib.ax",
        "\
fn double(x: Integer) -> Integer
    ensure result == x * 2
    body x * 2
",
    );
    let main = temp.write(
        "main.ax",
        "\
import lib as l

entry fn main(x: Integer) -> Integer
    ensure result == l.double(x)
    body l.double(x)
",
    );
    let checked = check_with_z3(&main, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = temp.file("main.exe");
    let compiled = compile_with_z3(&main, &z3, &exe);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = run(&exe, &["21"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "42");
}

#[test]
fn text_bool_and_composite_constants_work() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    temp.write(
        "lib.ax",
        "\
enum Mode {
    Fast,
    Slow(Integer)
}

record Boxed {
    label: Text,
    amount: Integer,
    invariant amount >= 0
}

const GREETING: Text = \"hello\"
const ENABLED: Bool = true
const AMOUNT: Integer = 40
const BOX: Boxed = Boxed { label: GREETING, amount: AMOUNT }
const MODE: Mode = Mode::Slow(3)
const MAYBE: Option<Integer> = Some(5)
const NOTHING: Option<Integer> = None
const RESULT: Result<Integer, Text> = Ok(7)
",
    );
    let main = temp.write(
        "main.ax",
        "\
import lib as l

entry proc main() -> Text
    ensure result == l.GREETING
{
    let b: l.Boxed = l.BOX;
    let m: l.Mode = l.MODE;
    let m2: l.Mode = l.Mode::Fast;
    let n: Option<Integer> = l.MAYBE;
    let r: Result<Integer, Text> = l.RESULT;
    let sum: Integer = match n {
        Some(v) => v,
        None => 0
    } + match r {
        Ok(v) => v,
        Err(e) => 0
    } + match m {
        Fast => 0,
        Slow(x) => x
    } + match m2 {
        Fast => 0,
        Slow(x) => x
    } + b.amount;
    if l.ENABLED and sum == 55 and match l.NOTHING {
        Some(v) => false,
        None => true
    } {
        return b.label;
    } else {
        return \"bad\";
    }
}
",
    );
    let checked = check_with_z3(&main, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = temp.file("main.exe");
    let compiled = compile_with_z3(&main, &z3, &exe);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "hello");
}

#[test]
fn duplicate_field_and_variant_names_across_types_work() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    temp.write(
        "lib.ax",
        "\
record First {
    value: Integer,
    status: Integer,
    invariant value >= 0
}

enum KindA {
    Active,
    Closed(Integer)
}

const DEFAULT: First = First { value: 3, status: 0 }

fn read_first(f: First) -> Integer
    ensure result == f.value
    body f.value
",
    );
    let main = temp.write(
        "main.ax",
        "\
import lib as l

record Second {
    value: Integer,
    status: Integer,
    invariant value >= 1
}

record Third {
    value: Integer,
    other: Integer
}

enum KindB {
    Active(Integer),
    Closed
}

enum KindC {
    Active,
    Closed
}

entry proc main() -> Integer
    ensure result == 15
{
    let a: l.First = l.DEFAULT;
    let b: Second = Second { value: 2, status: 1 };
    let c: Third = Third { value: 1, other: 0 };
    let ka: l.KindA = l.KindA::Closed(4);
    let kb: KindB = KindB::Active(5);
    let kc: KindC = KindC::Closed;
    let x: Integer = l.read_first(a) + b.value + c.value;
    let y: Integer = match ka {
        Active => 0,
        Closed(v) => v
    } + match kb {
        Active(v) => v,
        Closed => 0
    } + match kc {
        Active => 0,
        Closed => 0
    };
    return x + y;
}
",
    );
    let checked = check_with_z3(&main, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = temp.file("main.exe");
    let compiled = compile_with_z3(&main, &z3, &exe);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "15");
}

#[test]
fn cycle_missing_alias_and_entry_errors() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    temp.write(
        "a.ax",
        "\
import b as bb

entry fn main() -> Integer
    ensure result == 1
    body 1
",
    );
    temp.write(
        "b.ax",
        "\
import a as aa

fn helper() -> Integer
    ensure result == 1
    body 1
",
    );
    let cyclic = check_with_z3(&temp.file("a.ax"), &z3);
    assert!(!cyclic.status.success());
    let err = stderr_text(&cyclic);
    assert!(err.contains("import cycle"), "{err}");
    assert!(err.contains("a -> b -> a"), "{err}");

    let missing = temp.write(
        "missing_main.ax",
        "import nope\n\nentry fn main() -> Integer\n    ensure result == 1\n    body 1\n",
    );
    let out = check_with_z3(&missing, &z3);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(err.contains("cannot import 'nope'"), "{err}");
    assert!(err.contains("file not found"), "{err}");

    let twice = temp.write(
        "twice.ax",
        "\
import b
import b as bb

entry fn main() -> Integer
    ensure result == 1
    body 1
",
    );
    let out = check_with_z3(&twice, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("duplicate import"),
        "{}",
        stderr_text(&out)
    );

    let conflict = temp.write(
        "conflict.ax",
        "\
import b as x

const x: Integer = 1

entry fn main() -> Integer
    ensure result == 1
    body 1
",
    );
    let out = check_with_z3(&conflict, &z3);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(err.contains("x"), "{err}");
    assert!(
        err.contains("conflict") || err.contains("duplicate"),
        "{err}"
    );

    let _entry_lib = temp.write(
        "entry_lib.ax",
        "\
entry fn helper() -> Integer
    ensure result == 1
    body 1
",
    );
    let main = temp.write(
        "entry_main.ax",
        "\
import entry_lib

entry fn main() -> Integer
    ensure result == 1
    body 1
",
    );
    let out = check_with_z3(&main, &z3);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(
        err.contains("entry is only allowed in the root module"),
        "{err}"
    );
    assert!(err.contains("entry_lib.ax"), "{err}");
}

#[test]
fn constant_errors_are_rejected() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "bad_type.ax",
            "const X: Integer = true\n\nentry fn main() -> Integer\n    ensure result == 0\n    body 0\n",
            "type mismatch",
        ),
        (
            "bad_range.ax",
            "const X: Integer[0..5] = 7\n\nentry fn main() -> Integer\n    ensure result == 0\n    body 0\n",
            "domain",
        ),
        (
            "bad_div.ax",
            "const X: Integer = 1 / 0\n\nentry fn main() -> Integer\n    ensure result == 0\n    body 0\n",
            "counterexample",
        ),
        (
            "forward.ax",
            "const A: Integer = B\nconst B: Integer = 1\n\nentry fn main() -> Integer\n    ensure result == 0\n    body 0\n",
            "references later constant B",
        ),
        (
            "cycle.ax",
            "const A: Integer = B\nconst B: Integer = A\n\nentry fn main() -> Integer\n    ensure result == 0\n    body 0\n",
            "constant dependency cycle: A -> B -> A",
        ),
        (
            "record_inv.ax",
            "record R {\n    x: Integer,\n    invariant x > 0\n}\n\nconst R0: R = R { x: 0 }\n\nentry fn main() -> Integer\n    ensure result == 0\n    body 0\n",
            "counterexample",
        ),
    ];
    for (name, source, needle) in cases {
        let path = temp.write(name, source);
        let out = check_with_z3(&path, &z3);
        assert!(!out.status.success(), "{name}: unexpectedly accepted");
        let err = stderr_text(&out);
        assert!(err.contains(needle), "{name}: expected {needle:?} in {err}");
    }
}

#[test]
fn imported_constant_error_reports_module_and_import_path() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let lib = temp.write(
        "lib.ax",
        "\
const BAD: Integer[0..5] = 7
",
    );
    let main = temp.write(
        "main.ax",
        "\
import lib

entry fn main() -> Integer
    ensure result == 0
    body 0
",
    );
    let out = check_with_z3(&main, &z3);
    assert!(!out.status.success());
    let err = stderr_text(&out);
    assert!(err.contains("module lib"), "{err}");
    assert!(err.contains("main.ax"), "{err}");
    assert!(err.contains("lib.ax"), "{err}");
    let _ = lib;
}

#[test]
fn missing_entry_is_rejected_by_compile() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let main = temp.write(
        "lib.ax",
        "\
fn helper(x: Integer) -> Integer
    ensure result == x
    body x
",
    );
    let exe = temp.file("lib.exe");
    let out = compile_with_z3(&main, &z3, &exe);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("no entry function"),
        "{}",
        stderr_text(&out)
    );
}
