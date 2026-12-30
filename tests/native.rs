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
            "axiom-test-{}-{}",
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

fn compile(src: &Path, out: &Path, z3: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_axiom"))
        .arg("compile")
        .arg(src)
        .arg("--z3")
        .arg(z3)
        .arg("--out")
        .arg(out)
        .output()
        .unwrap()
}
fn compile_ok(src: &Path, out: &Path, z3: &str) {
    let result = compile(src, out, z3);
    assert!(
        result.status.success(),
        "compile failed: stdout={} stderr={}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}
fn with_entry(source: &str, function: &str) -> String {
    let needle = format!("fn {function}(");
    let pos = source
        .find(&needle)
        .unwrap_or_else(|| panic!("missing function {function}"));
    format!("{}entry {}", &source[..pos], &source[pos..])
}
fn write_module(temp: &Temp, name: &str, source: &str) -> PathBuf {
    let path = temp.file(name);
    fs::write(&path, source).unwrap();
    path
}
fn compile_function(temp: &Temp, example_name: &str, function: &str, out: &Path, z3: &str) {
    let base = fs::read_to_string(example(example_name)).unwrap();
    let src = write_module(
        temp,
        &format!("{function}.ax"),
        &with_entry(&base, function),
    );
    compile_ok(&src, out, z3);
}
fn run(path: &Path, args: &[&str]) -> Output {
    Command::new(path).args(args).output().unwrap()
}
fn stdout_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}
fn stderr_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).trim().to_string()
}
fn big(text: &str) -> BigInt {
    BigInt::parse_bytes(text.as_bytes(), 10).unwrap()
}
fn example(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join(name)
}

#[test]
fn native_max_matches_exact_reference() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = temp.file("max.exe");
    compile_ok(&example("max.ax"), &exe, &z3);
    for a in 1..=12 {
        for b in 1..=12 {
            let sa = a.to_string();
            let sb = b.to_string();
            let out = run(&exe, &[&sa, &sb]);
            assert!(out.status.success(), "{}", stderr_text(&out));
            assert_eq!(stdout_text(&out), a.max(b).to_string(), "{a} {b}");
        }
    }
    for (a, b) in [
        ("0", "0"),
        ("-1", "-2"),
        ("4611686018427387903", "4611686018427387904"),
        ("-4611686018427387905", "-4611686018427387904"),
        (
            "99999999999999999999999999999999999999999999999999",
            "100000000000000000000000000000000000000000000000000",
        ),
        (
            "-99999999999999999999999999999999999999999999999999",
            "-100000000000000000000000000000000000000000000000000",
        ),
    ] {
        let out = run(&exe, &[a, b]);
        assert!(out.status.success(), "{}", stderr_text(&out));
        let expected = big(a).max(big(b));
        assert_eq!(big(&stdout_text(&out)), expected, "{a} {b}");
    }
}

#[test]
fn native_increment_average_and_invalid_input() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let inc = temp.file("increment.exe");
    let avg = temp.file("average.exe");
    compile_function(&temp, "domain.ax", "increment", &inc, &z3);
    compile_function(&temp, "domain.ax", "average", &avg, &z3);
    for (input, expected) in [
        ("0", "1"),
        ("-1", "0"),
        ("9223372036854775807", "9223372036854775808"),
        ("-9223372036854775808", "-9223372036854775807"),
        (
            "99999999999999999999999999999999999999",
            "100000000000000000000000000000000000000",
        ),
        (
            "-99999999999999999999999999999999999999",
            "-99999999999999999999999999999999999998",
        ),
    ] {
        let out = run(&inc, &[input]);
        assert!(out.status.success(), "{input}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{input}");
    }
    for (a, b, expected) in [
        ("150", "150", "150"),
        ("149", "150", "149"),
        ("0", "1", "0"),
        ("0", "0", "0"),
    ] {
        let out = run(&avg, &[a, b]);
        assert!(out.status.success(), "{a} {b}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{a} {b}");
    }
    for (args, fragment) in [
        (vec!["12abc", "1"], "invalid integer"),
        (vec!["1"], "expected 2 argument"),
        (vec!["1", "2", "3"], "expected 2 argument"),
        (vec!["-1", "150"], "input out of domain"),
        (vec!["0", "151"], "input out of domain"),
        (vec!["", "1"], "invalid integer"),
    ] {
        let out = run(&avg, &args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(
            stderr_text(&out).contains(fragment),
            "{args:?}: {}",
            stderr_text(&out)
        );
        assert!(out.stdout.is_empty(), "{args:?}");
    }
}

#[test]
fn native_boolean_arguments_and_delivery() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = temp.file("delivery.exe");
    compile_ok(&example("delivery.ax"), &exe, &z3);
    for (args, expected) in [
        (["5", "false", "false"], "15"),
        (["5", "true", "false"], "30"),
        (["5", "true", "true"], "0"),
        (["30", "false", "false"], "40"),
    ] {
        let out = run(&exe, &args);
        assert!(out.status.success(), "{args:?}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{args:?}");
    }
    let out = run(&exe, &["5", "maybe", "true"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_text(&out).contains("expected true or false"));
    let out = run(&exe, &["0", "false", "false"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_text(&out).contains("input out of domain"));
}

#[test]
fn native_big_division_and_remainder() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let base = "type Around = Integer[1000000000000000000000000000000..1000000000000000000000000000005]\n\
         type NegativeAround = Integer[-1000000000000000000000000000005..-1000000000000000000000000000000]\n\
         type ThreeAround = Integer[3000000000000000000000000000000..3000000000000000000000000000005]\n\
         fn div_half(a: Around) -> Integer[500000000000000000000000000000..500000000000000000000000000002]\n\
             ensure result == a / 2\n\
             body a / 2\n\
         fn div_three(a: ThreeAround) -> Integer[3..3]\n\
             ensure result == a / 1000000000000000000000000000000\n\
             body a / 1000000000000000000000000000000\n\
         fn rem_neg(a: NegativeAround) -> Integer[-5..0]\n\
             ensure result == a % 1000000000000000000000000000000\n\
             body a % 1000000000000000000000000000000\n";
    let half = temp.file("half.exe");
    let three = temp.file("three.exe");
    let rem = temp.file("rem.exe");
    let src_div_half = write_module(&temp, "div_half.ax", &with_entry(base, "div_half"));
    compile_ok(&src_div_half, &half, &z3);
    let src_div_three = write_module(&temp, "div_three.ax", &with_entry(base, "div_three"));
    compile_ok(&src_div_three, &three, &z3);
    let src_rem_neg = write_module(&temp, "rem_neg.ax", &with_entry(base, "rem_neg"));
    compile_ok(&src_rem_neg, &rem, &z3);
    for (exe, input, expected) in [
        (
            &half,
            "1000000000000000000000000000005",
            "500000000000000000000000000002",
        ),
        (&three, "3000000000000000000000000000005", "3"),
        (&rem, "-1000000000000000000000000000005", "-5"),
    ] {
        let out = run(exe, &[input]);
        assert!(out.status.success(), "{input}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{input}");
    }
}

#[test]
fn native_precondition_and_entry_selection() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = temp.file("earlier.exe");
    let missing = compile(&example("order.ax"), &exe, &z3);
    assert!(!missing.status.success());
    assert!(
        stderr_text(&missing).contains("no entry function"),
        "{}",
        stderr_text(&missing)
    );
    assert!(!exe.exists());
    compile_function(&temp, "order.ax", "earlier", &exe, &z3);
    let out = run(&exe, &["3", "5"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "3");
    let out = run(&exe, &["5", "5"]);
    assert_eq!(out.status.code(), Some(3));
    assert!(stderr_text(&out).contains("precondition violated"));
}

#[test]
fn native_shop_pricing_and_fee() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let total = temp.file("order_total.exe");
    let fee = temp.file("processing_fee.exe");
    compile_ok(&example("shop.ax"), &total, &z3);
    compile_ok(&example("fee.ax"), &fee, &z3);
    for (args, expected) in [
        (["10", "25", "false", "true"], "203"),
        (["30", "19", "true", "false"], "689"),
        (["20", "30", "true", "true"], "527"),
        (["1", "1", "false", "false"], "129"),
        (["750", "999999", "true", "false"], "911470"),
        (["750", "999999", "false", "true"], "806100"),
        (["10", "1000001", "false", "false"], "900201"),
    ] {
        let out = run(&total, &args);
        assert!(out.status.success(), "{args:?}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{args:?}");
    }
    let invalid: [&[&str]; 5] = [
        &["0", "25", "false", "true"],
        &["10", "0", "false", "true"],
        &["10", "-1", "false", "true"],
        &["10", "25", "maybe", "true"],
        &["10", "25", "false"],
    ];
    for args in invalid {
        let out = run(&total, args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
    }
    for (input, expected) in [
        ("101", "3"),
        (
            "1000000000000000000000000000000",
            "30000000000000000000000000000",
        ),
    ] {
        let out = run(&fee, &[input]);
        assert!(out.status.success(), "{input}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{input}");
    }
    let out = run(&fee, &["-1"]);
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn native_car_purchase_policy() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = temp.file("can_buy.exe");
    compile_ok(&example("car_policy.ax"), &exe, &z3);
    for (args, expected) in [
        (["1173681", "41927", "3417", "19024", "1200000"], "false"),
        (["1173681", "41927", "3417", "19024", "1200001"], "true"),
        (["1000000", "0", "0", "1500000", "0"], "true"),
        (["500000", "50000", "10000", "100000", "459999"], "false"),
        (["500000", "50000", "10000", "100000", "460000"], "true"),
    ] {
        let out = run(&exe, &args);
        assert!(out.status.success(), "{args:?}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{args:?}");
    }
    let price = "1000000000000000000000000000000";
    let tax = "100000000000000000000000000000";
    let fees = "10000000000000000000000000000";
    let discount = "1000000000000000000000000000";
    let budget = big(price) + big(tax) + big(fees) - big(discount);
    let budget = budget.to_string();
    let args = [price, tax, fees, discount, budget.as_str()];
    let out = run(&exe, &args);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "true");
    let invalid: [&[&str]; 3] = [
        &["-1", "0", "0", "0", "0"],
        &["0", "0", "0", "0"],
        &["0", "0", "0", "0", "0", "0"],
    ];
    for args in invalid {
        let out = run(&exe, args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
    }
}

#[test]
fn native_compilation_rejects_wrong_body_before_emitting() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let max = fs::read_to_string(example("max.ax")).unwrap();
    let src = temp.file("min.ax");
    fs::write(
        &src,
        max.replace(
            "body if a >= b then a else b",
            "body if a < b then a else b",
        ),
    )
    .unwrap();
    let exe = temp.file("rejected.exe");
    let out = compile(&src, &exe, &z3);
    assert!(!out.status.success());
    assert!(!exe.exists());
    assert!(out.stdout.is_empty());
    assert!(
        stderr_text(&out).contains("counterexample"),
        "{}",
        stderr_text(&out)
    );
}
