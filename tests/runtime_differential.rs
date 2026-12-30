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
            "axiom-diff-{}-{}",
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

fn big(text: &str) -> BigInt {
    BigInt::parse_bytes(text.as_bytes(), 10).unwrap()
}
fn dec(value: &BigInt) -> String {
    value.to_string()
}
fn pow10(n: u32) -> BigInt {
    BigInt::from(10u8).pow(n)
}

fn module_source() -> String {
    let smax = BigInt::parse_bytes(b"4611686018427387903", 10).unwrap();
    let smin = -(BigInt::from(1u8) << 62u32);
    let bpos_lo = &smax - 7u8;
    let bpos_hi = &smax + 8u8;
    let bneg_lo = &smin - 8u8;
    let bneg_hi = &smin + 8u8;
    let h50 = pow10(50);
    let n50_lo = -&h50 - 7u8;
    let n50_hi = -&h50;
    let h20 = pow10(20);
    let n20_lo = -&h20 - 7u8;
    let n20_hi = -&h20;
    let lit_pos = format!("{}123456789", pow10(100));
    let lit_neg = format!("-{}987654321", pow10(90));
    let small_expr = "(if op == 0 then a + b else if op == 1 then a - b else if op == 2 then a * b else if op == 3 then -a else if op == 4 then (if a >= b then a - b else b - a) else (if a < b then 1 else 0))";
    let edge_expr =
        "(if op == 0 then a + b else if op == 1 then a - b else if op == 2 then a * b else -a + b)";
    let div_expr = "(if op == 0 then a / b else a % b)";
    let guard_expr = "(if mode == 0 then (x == 0 or 10 / x > 1) else (x != 0 and 10 / x > 1))";
    let const_expr = format!("(if which == 0 then {lit_pos} else {lit_neg})");
    let mut s = String::new();
    s.push_str("type Small = Integer[-6..6]\n");
    s.push_str("type Op6 = Integer[0..5]\n");
    s.push_str("type Op4 = Integer[0..3]\n");
    s.push_str("type Op2 = Integer[0..1]\n");
    s.push_str(&format!("type BoundPos = Integer[{bpos_lo}..{bpos_hi}]\n"));
    s.push_str(&format!("type BoundNeg = Integer[{bneg_lo}..{bneg_hi}]\n"));
    s.push_str(&format!("type H50 = Integer[{h50}..{}]\n", &h50 + 7u8));
    s.push_str(&format!("type N50 = Integer[{n50_lo}..{n50_hi}]\n"));
    s.push_str(&format!("type H20 = Integer[{h20}..{}]\n", &h20 + 7u8));
    s.push_str(&format!("type N20 = Integer[{n20_lo}..{n20_hi}]\n"));
    s.push_str(&format!(
        "fn guards(mode: Op2, x: Small) -> Bool\n    ensure result == {guard_expr}\n    body {guard_expr}\n"
    ));
    let mut int_fun = |name: &str, sig: &str, require: Option<&str>, contract: &str, body: &str| {
        s.push_str(&format!("fn {name}({sig}) -> Integer\n"));
        if let Some(require) = require {
            s.push_str(&format!("    require {require}\n"));
        }
        s.push_str(&format!("    ensure result == {contract}\n"));
        s.push_str(&format!("    body {body}\n"));
    };
    int_fun(
        "eval_small",
        "op: Op6, a: Small, b: Small",
        None,
        small_expr,
        small_expr,
    );
    int_fun(
        "eval_edge",
        "op: Op4, a: BoundPos, b: BoundNeg",
        None,
        edge_expr,
        edge_expr,
    );
    int_fun(
        "pick_huge",
        "a: H50, b: H50",
        None,
        "(if a >= b then a else b - a)",
        "(if a >= b then a else b - a)",
    );
    for (name, sig) in [
        ("div_rem_small", "op: Op2, a: Small, b: Small"),
        ("div_rem_big", "op: Op2, a: H50, b: H20"),
        ("div_rem_pos_neg", "op: Op2, a: H50, b: N20"),
        ("div_rem_neg_pos", "op: Op2, a: N50, b: H20"),
        ("div_rem_neg_neg", "op: Op2, a: N50, b: N20"),
    ] {
        int_fun(name, sig, Some("b != 0"), div_expr, div_expr);
    }
    int_fun("inc", "x: Integer", None, "x + 1", "x + 1");
    int_fun("inc_twice", "x: H50", None, "x + 2", "inc(inc(x))");
    int_fun("consts", "which: Op2", None, &const_expr, &const_expr);
    s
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

fn compile_entry(src: &Path, entry: &str, out: &Path, z3: &str) {
    let text = fs::read_to_string(src).unwrap();
    let needle = format!("fn {entry}(");
    let pos = text
        .find(&needle)
        .unwrap_or_else(|| panic!("missing function {entry}"));
    let marked = format!("{}entry {}", &text[..pos], &text[pos..]);
    let marked_path = src.with_file_name(format!("entry_{entry}.ax"));
    fs::write(&marked_path, marked).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_axiom"))
        .arg("compile")
        .arg(&marked_path)
        .arg("--z3")
        .arg(z3)
        .arg("--out")
        .arg(out)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "compile {entry} failed: {}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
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
fn expect_output(exe: &Path, args: &[&str], expected: &str) {
    let out = run(exe, args);
    assert!(
        out.status.success(),
        "{args:?}: exit {:?}, {}",
        out.status.code(),
        stderr_text(&out)
    );
    assert_eq!(stdout_text(&out), expected, "{args:?}");
}

fn eval_small_ref(op: u32, a: &BigInt, b: &BigInt) -> BigInt {
    match op {
        0 => a + b,
        1 => a - b,
        2 => a * b,
        3 => -a,
        4 => {
            if a >= b {
                a - b
            } else {
                b - a
            }
        }
        5 => {
            if a < b {
                BigInt::from(1)
            } else {
                BigInt::from(0)
            }
        }
        _ => unreachable!(),
    }
}
fn eval_edge_ref(op: u32, a: &BigInt, b: &BigInt) -> BigInt {
    match op {
        0 => a + b,
        1 => a - b,
        2 => a * b,
        3 => -a + b,
        _ => unreachable!(),
    }
}
fn div_rem_ref(op: u32, a: &BigInt, b: &BigInt) -> BigInt {
    match op {
        0 => a / b,
        1 => a % b,
        _ => unreachable!(),
    }
}
fn pick_ref(a: &BigInt, b: &BigInt) -> BigInt {
    if a >= b { a.clone() } else { b - a }
}
fn guard_ref(mode: u32, x: &BigInt) -> bool {
    let nonzero = x != &BigInt::from(0);
    let division = if nonzero {
        &BigInt::from(10) / x > BigInt::from(1)
    } else {
        false
    };
    if mode == 0 {
        !nonzero || division
    } else {
        nonzero && division
    }
}
fn next(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *seed >> 32
}
fn pick_index(seed: &mut u64, len: usize) -> usize {
    (next(seed) as usize) % len
}

fn compile_module(temp: &Temp) -> PathBuf {
    let src = temp.file("module.ax");
    fs::write(&src, module_source()).unwrap();
    src
}

#[test]
fn native_arithmetic_matches_bigint_reference() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let src = compile_module(&temp);
    let eval_small = temp.file("eval_small.exe");
    let eval_edge = temp.file("eval_edge.exe");
    let pick = temp.file("pick.exe");
    compile_entry(&src, "eval_small", &eval_small, &z3);
    compile_entry(&src, "eval_edge", &eval_edge, &z3);
    compile_entry(&src, "pick_huge", &pick, &z3);
    let small_values: Vec<BigInt> = (-6..=6).map(BigInt::from).collect();
    let curated = [-6i8, -4, -1, 0, 1, 3, 6];
    let mut seed = 0x1234_5678_9abc_def0u64;
    for op in 0..6u32 {
        for a in curated {
            for b in curated {
                let a = BigInt::from(a);
                let b = BigInt::from(b);
                let expected = dec(&eval_small_ref(op, &a, &b));
                expect_output(
                    &eval_small,
                    &[&op.to_string(), &dec(&a), &dec(&b)],
                    &expected,
                );
            }
        }
        for _ in 0..12 {
            let a = &small_values[pick_index(&mut seed, small_values.len())];
            let b = &small_values[pick_index(&mut seed, small_values.len())];
            let expected = dec(&eval_small_ref(op, a, b));
            expect_output(&eval_small, &[&op.to_string(), &dec(a), &dec(b)], &expected);
        }
    }
    let bpos_lo = smax_for_test() - 7u8;
    let bneg_lo = smin_for_test() - 8u8;
    let pos_values: Vec<BigInt> = [0u8, 7, 8, 9, 15]
        .into_iter()
        .map(|i| &bpos_lo + i)
        .collect();
    let neg_values: Vec<BigInt> = [0u8, 7, 8, 9, 15]
        .into_iter()
        .map(|i| &bneg_lo + i)
        .collect();
    for op in 0..4u32 {
        for a in &pos_values {
            for b in &neg_values {
                let expected = dec(&eval_edge_ref(op, a, b));
                expect_output(&eval_edge, &[&op.to_string(), &dec(a), &dec(b)], &expected);
            }
        }
        for _ in 0..5 {
            let a = &pos_values[pick_index(&mut seed, pos_values.len())];
            let b = &neg_values[pick_index(&mut seed, neg_values.len())];
            let expected = dec(&eval_edge_ref(op, a, b));
            expect_output(&eval_edge, &[&op.to_string(), &dec(a), &dec(b)], &expected);
        }
    }
    let h50 = pow10(50);
    let huge: Vec<BigInt> = (0..8u8).map(|i| &h50 + i).collect();
    for a in &huge {
        for b in &huge {
            let expected = dec(&pick_ref(a, b));
            expect_output(&pick, &[&dec(a), &dec(b)], &expected);
        }
    }
}

fn smax_for_test() -> BigInt {
    BigInt::parse_bytes(b"4611686018427387903", 10).unwrap()
}
fn smin_for_test() -> BigInt {
    -(BigInt::from(1u8) << 62u32)
}

#[test]
fn native_division_and_remainder_match_bigint_reference() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let src = compile_module(&temp);
    let names = [
        "div_rem_small",
        "div_rem_big",
        "div_rem_pos_neg",
        "div_rem_neg_pos",
        "div_rem_neg_neg",
    ];
    let mut exes = vec![];
    for name in names {
        let exe = temp.file(&format!("{name}.exe"));
        compile_entry(&src, name, &exe, &z3);
        exes.push(exe);
    }
    let small: Vec<BigInt> = (-6..=6).map(BigInt::from).collect();
    for a in &small {
        for b in &small {
            for op in 0..2u32 {
                let args = [op.to_string(), dec(a), dec(b)];
                if b == &BigInt::from(0) {
                    let out = run(&exes[0], &[&args[0], &args[1], &args[2]]);
                    assert_eq!(out.status.code(), Some(3), "{args:?}");
                    assert!(stderr_text(&out).contains("precondition violated"));
                    assert!(out.stdout.is_empty());
                } else {
                    expect_output(
                        &exes[0],
                        &[&args[0], &args[1], &args[2]],
                        &dec(&div_rem_ref(op, a, b)),
                    );
                }
            }
        }
    }
    let h50 = pow10(50);
    let n50_lo = -&h50 - 7u8;
    let h20 = pow10(20);
    let n20_lo = -&h20 - 7u8;
    let h50_vals: Vec<BigInt> = (0..8u8).map(|i| &h50 + i).collect();
    let n50_vals: Vec<BigInt> = (0..8u8).map(|i| &n50_lo + i).collect();
    let h20_vals: Vec<BigInt> = (0..8u8).map(|i| &h20 + i).collect();
    let n20_vals: Vec<BigInt> = (0..8u8).map(|i| &n20_lo + i).collect();
    let grids = [
        (&h50_vals, &h20_vals),
        (&h50_vals, &n20_vals),
        (&n50_vals, &h20_vals),
        (&n50_vals, &n20_vals),
    ];
    let mut seed = 0x0fed_cba9_8765_4321u64;
    for (grid_index, (left, right)) in grids.iter().enumerate() {
        let exe = &exes[grid_index + 1];
        let mut cases = vec![];
        for i in [0usize, 3, 7] {
            for j in [0usize, 3, 7] {
                cases.push((i, j));
            }
        }
        for _ in 0..8 {
            cases.push((
                pick_index(&mut seed, left.len()),
                pick_index(&mut seed, right.len()),
            ));
        }
        for (i, j) in cases {
            for op in 0..2u32 {
                let a = &left[i];
                let b = &right[j];
                let expected = dec(&div_rem_ref(op, a, b));
                expect_output(exe, &[&op.to_string(), &dec(a), &dec(b)], &expected);
            }
        }
    }
}

#[test]
fn native_guards_calls_and_literals_match_reference() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let src = compile_module(&temp);
    let guards = temp.file("guards.exe");
    let calls = temp.file("calls.exe");
    let consts = temp.file("consts.exe");
    compile_entry(&src, "guards", &guards, &z3);
    compile_entry(&src, "inc_twice", &calls, &z3);
    compile_entry(&src, "consts", &consts, &z3);
    for mode in 0..2u32 {
        for x in -6..=6i8 {
            let x = BigInt::from(x);
            let expected = if guard_ref(mode, &x) { "true" } else { "false" };
            expect_output(&guards, &[&mode.to_string(), &dec(&x)], expected);
        }
    }
    let h50 = pow10(50);
    for i in 0..8u8 {
        let x = &h50 + i;
        expect_output(&calls, &[&dec(&x)], &dec(&(&x + 2u8)));
    }
    let lit_pos = big(&format!("{}123456789", pow10(100)));
    let lit_neg = big(&format!("-{}987654321", pow10(90)));
    expect_output(&consts, &["0"], &dec(&lit_pos));
    expect_output(&consts, &["1"], &dec(&lit_neg));
}

#[test]
fn native_input_parsing_and_size_limit() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = temp.file("max.exe");
    let src = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("max.ax");
    let result = Command::new(env!("CARGO_BIN_EXE_axiom"))
        .arg("compile")
        .arg(&src)
        .arg("--z3")
        .arg(z3)
        .arg("--out")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(result.status.success());
    let hundred_nines = "9".repeat(100);
    for (args, expected) in [
        (vec!["-0", "0"], "0".to_string()),
        (
            vec!["000000000000000000000000000000000000000000000005", "3"],
            "5".to_string(),
        ),
        (vec!["-0005", "-0002"], "-2".to_string()),
        (vec!["+5", "3"], "5".to_string()),
        (vec!["+0005", "7"], "7".to_string()),
        (vec!["0000", "-0000"], "0".to_string()),
        (vec![hundred_nines.as_str(), "0"], hundred_nines.clone()),
    ] {
        expect_output(&exe, &args, &expected);
    }
    for arg in [
        " 5", "5 ", "1 0", "+", "-", "1_000", "--1", "++1", "0x10", ".", "5.", "5,0",
    ] {
        let out = run(&exe, &[arg, "0"]);
        assert_eq!(out.status.code(), Some(2), "{arg:?}: {}", stderr_text(&out));
        assert!(
            stderr_text(&out).contains("invalid integer"),
            "{arg:?}: {}",
            stderr_text(&out)
        );
        assert!(out.stdout.is_empty(), "{arg:?}");
    }
    let max_digits = "9".repeat(19_728);
    expect_output(&exe, &[&max_digits, "0"], &max_digits);
    let too_long = format!("1{}", "0".repeat(19_728));
    let out = run(&exe, &[&too_long, "0"]);
    assert_eq!(out.status.code(), Some(4), "{}", stderr_text(&out));
    assert!(stderr_text(&out).contains("integer limit exceeded"));
    assert!(out.stdout.is_empty());
    for args in [vec![], vec!["1"], vec!["1", "2", "3"]] {
        let out = run(&exe, &args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(stderr_text(&out).contains("expected 2 argument"));
        assert!(out.stdout.is_empty());
    }
}
