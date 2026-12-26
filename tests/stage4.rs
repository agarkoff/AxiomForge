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
            "axiom-stage4-{}-{}",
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

#[test]
fn native_binary_search() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = temp.file("binary_search.exe");
    let out = axiom(&[
        "compile",
        "examples/binary_search.ax",
        "--z3",
        &z3,
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    for (array, key, expected) in [
        ("[1,3,5,8,13]", "1", "0"),
        ("[1,3,5,8,13]", "8", "3"),
        ("[1,3,5,8,13]", "13", "4"),
        ("[1,3,5,8,13]", "4", "-1"),
        ("[]", "1", "-1"),
        ("[-5,-1,0,2]", "0", "2"),
        (
            "[999999999999999999999999999999,1000000000000000000000000000000,1000000000000000000000000000001]",
            "1000000000000000000000000000000",
            "1",
        ),
    ] {
        let out = run(&exe, &[array, key]);
        assert!(out.status.success(), "{array} {key}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{array} {key}");
    }
    let out = run(&exe, &["[1,2,2,2,3]", "2"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let index: usize = stdout_text(&out).parse().unwrap();
    assert!((1..=3).contains(&index));
    let out = run(&exe, &["[3,1,2]", "1"]);
    assert_eq!(out.status.code(), Some(3));
    assert!(stderr_text(&out).contains("precondition violated"));
    for args in [
        vec!["[1,2", "1"],
        vec!["1,2,3", "1"],
        vec!["[1,2,3]"],
        vec!["[1,2,3]", "1", "2"],
    ] {
        let out = run(&exe, &args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
    }
}

#[test]
fn native_array_write_modifies() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let src = temp.file("write.ax");
    fs::write(
        &src,
        "entry proc set_and_read(a: Array<Integer>, i: Integer, key: Integer) -> Integer\n\
             require 0 <= i and i < length(a)\n\
             ensure result == key\n\
             modifies a\n\
         {\n\
             a[i] := key;\n\
             return a[i];\n\
         }\n",
    )
    .unwrap();
    let exe = temp.file("write.exe");
    let out = axiom(&[
        "compile",
        src.to_str().unwrap(),
        "--z3",
        &z3,
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let out = run(&exe, &["[1,2,3]", "1", "99"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "99");
    let out = run(&exe, &["[1,2,3]", "3", "4"]);
    assert_eq!(out.status.code(), Some(3));
    let out = run(&exe, &["[1,2,3]", "-1", "4"]);
    assert_eq!(out.status.code(), Some(3));
}

#[test]
fn rejects_bad_array_programs_with_counterexamples() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "bounds.ax",
            "entry proc bad(a: Array<Integer>) -> Integer\n\
                 ensure result == a[0]\n\
                 reads a\n\
             {\n\
                 return a[1];\n\
             }\n",
            "counterexample",
        ),
        (
            "post.ax",
            "entry proc wrong() -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 return 1;\n\
             }\n",
            "counterexample",
        ),
        (
            "invariant.ax",
            "entry proc bad_loop() -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 var i: Integer := 1;\n\
                 while i > 0\n\
                     invariant i >= 0\n\
                     decreases i\n\
                 {\n\
                     i := i - 2;\n\
                 }\n\
                 return 0;\n\
             }\n",
            "counterexample",
        ),
        (
            "decreases.ax",
            "entry proc spin() -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 var i: Integer := 1;\n\
                 while i > 0\n\
                     invariant i >= 0\n\
                     decreases i\n\
                 {\n\
                     i := i;\n\
                 }\n\
                 return 0;\n\
             }\n",
            "counterexample",
        ),
        (
            "modifies.ax",
            "entry proc edit(a: Array<Integer>) -> Integer\n\
                 ensure result == 0\n\
                 reads a\n\
             {\n\
                 a[0] := 1;\n\
                 return 0;\n\
             }\n",
            "modifying array a requires modifies a",
        ),
        (
            "uniqueness.ax",
            "fn amb(x: Integer) -> Integer\n\
                 ensure result >= x\n\
                 body x + 1\n\
             entry proc dummy() -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 return 0;\n\
             }\n",
            "counterexample",
        ),
    ];
    for (name, source, needle) in cases {
        let src = temp.file(name);
        fs::write(&src, source).unwrap();
        let out = axiom(&[
            "check",
            src.to_str().unwrap(),
            "--z3",
            &z3,
            "--time-ms",
            "20000",
        ]);
        assert!(!out.status.success(), "{name}");
        let err = stderr_text(&out);
        assert!(err.contains(needle), "{name}: {err}");
    }
}

#[test]
fn mutated_binary_search_is_rejected() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let original =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/binary_search.ax"))
            .unwrap()
            .replace("\r\n", "\n");
    let mutations = [
        (
            "no_sorted_precondition",
            original.replace("    require sorted(a)\n", ""),
        ),
        (
            "wrong_not_found",
            original.replace("return -1;", "return 0;"),
        ),
        (
            "non_terminating_update",
            original.replace("lo := mid + 1;", "lo := mid;"),
        ),
        (
            "skips_equal_key",
            original.replace("if a[mid] < key {", "if a[mid] <= key {"),
        ),
    ];
    for (name, source) in mutations {
        let src = temp.file(&format!("{name}.ax"));
        fs::write(&src, source).unwrap();
        let out = axiom(&[
            "check",
            src.to_str().unwrap(),
            "--z3",
            &z3,
            "--time-ms",
            "20000",
        ]);
        assert!(!out.status.success(), "{name}: unexpectedly accepted");
        let err = stderr_text(&out);
        assert!(err.contains("counterexample"), "{name}: {err}");
    }
}

#[test]
fn native_procedure_calls_and_frame() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let call_src = temp.file("call.ax");
    fs::write(
        &call_src,
        "proc clear_at(a: Array<Integer>, i: Integer)\n\
             require 0 <= i and i < length(a)\n\
             ensure a[i] == 0\n\
             ensure forall j in 0..length(a) - 1 :: j != i ==> a[j] == old(a[j])\n\
             modifies a\n\
         {\n\
             a[i] := 0;\n\
         }\n\
         entry proc test_call(a: Array<Integer>, b: Array<Integer>, i: Integer) -> Integer\n\
             require 0 <= i and i < length(a) and i < length(b)\n\
             ensure a[i] == 0\n\
             ensure forall j in 0..length(a) - 1 :: j != i ==> a[j] == old(a[j])\n\
             ensure forall j in 0..length(b) - 1 :: b[j] == old(b[j])\n\
             modifies a\n\
             reads b\n\
         {\n\
             call clear_at(a, i);\n\
             return a[i];\n\
         }\n",
    )
    .unwrap();
    let call_exe = temp.file("call.exe");
    let out = axiom(&[
        "compile",
        call_src.to_str().unwrap(),
        "--z3",
        &z3,
        "--out",
        call_exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let out = run(&call_exe, &["[1,2,3]", "[4,5,6]", "1"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "0");
    let out = run(&call_exe, &["[1,2,3]", "[4,5,6]", "3"]);
    assert_eq!(out.status.code(), Some(3));

    let inc_src = temp.file("inc.ax");
    fs::write(
        &inc_src,
        "proc inc(x: Integer) -> Integer\n\
             ensure result == x + 1\n\
         {\n\
             return x + 1;\n\
         }\n\
         entry proc use_inc(x: Integer) -> Integer\n\
             ensure result == x + 2\n\
         {\n\
             var y: Integer := call inc(x);\n\
             y := call inc(y);\n\
             return y;\n\
         }\n",
    )
    .unwrap();
    let inc_exe = temp.file("inc.exe");
    let out = axiom(&[
        "compile",
        inc_src.to_str().unwrap(),
        "--z3",
        &z3,
        "--out",
        inc_exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let out = run(&inc_exe, &["5"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "7");
}

#[test]
fn rejects_bad_calls_and_range_arguments() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "range_bad.ax",
            "fn positive(x: Integer[1..]) -> Integer\n\
                 ensure result == x\n\
                 body x\n\
             entry proc bad(x: Integer) -> Integer\n\
                 ensure result == x\n\
             {\n\
                 return positive(x);\n\
             }\n",
            "counterexample",
        ),
        (
            "missing_modifies.ax",
            "proc clear_at(a: Array<Integer>, i: Integer)\n\
                 require 0 <= i and i < length(a)\n\
                 ensure a[i] == 0\n\
                 modifies a\n\
             {\n\
                 a[i] := 0;\n\
             }\n\
             entry proc bad(a: Array<Integer>, i: Integer) -> Integer\n\
                 require 0 <= i and i < length(a)\n\
                 ensure result == 0\n\
                 reads a\n\
             {\n\
                 call clear_at(a, i);\n\
                 return 0;\n\
             }\n",
            "add modifies a",
        ),
        (
            "precondition.ax",
            "proc clear_at(a: Array<Integer>, i: Integer)\n\
                 require 0 <= i and i < length(a)\n\
                 ensure a[i] == 0\n\
                 modifies a\n\
             {\n\
                 a[i] := 0;\n\
             }\n\
             entry proc bad(a: Array<Integer>, i: Integer) -> Integer\n\
                 ensure result == 0\n\
                 modifies a\n\
             {\n\
                 call clear_at(a, i);\n\
                 return 0;\n\
             }\n",
            "counterexample",
        ),
        (
            "frame_bad.ax",
            "proc clear_at(a: Array<Integer>, i: Integer)\n\
                 require 0 <= i and i < length(a)\n\
                 ensure a[i] == 0\n\
                 modifies a\n\
             {\n\
                 a[i] := 0;\n\
             }\n\
             entry proc bad(a: Array<Integer>, b: Array<Integer>, i: Integer) -> Integer\n\
                 require 0 <= i and i < length(a) and 0 < length(b)\n\
                 ensure result == 0\n\
                 ensure b[0] == old(b[0]) + 1\n\
                 modifies a\n\
                 reads b\n\
             {\n\
                 call clear_at(a, i);\n\
                 return 0;\n\
             }\n",
            "counterexample",
        ),
    ];
    for (name, source, needle) in cases {
        let src = temp.file(name);
        fs::write(&src, source).unwrap();
        let out = axiom(&[
            "check",
            src.to_str().unwrap(),
            "--z3",
            &z3,
            "--time-ms",
            "20000",
        ]);
        assert!(!out.status.success(), "{name}");
        let err = stderr_text(&out);
        assert!(err.contains(needle), "{name}: {err}");
    }
    let ok = temp.file("range_ok.ax");
    fs::write(
        &ok,
        "fn positive(x: Integer[1..]) -> Integer\n\
             ensure result == x\n\
             body x\n\
         entry proc good(x: Integer) -> Integer\n\
             require x >= 1\n\
             ensure result == x\n\
         {\n\
             return positive(x);\n\
         }\n",
    )
    .unwrap();
    let out = axiom(&[
        "check",
        ok.to_str().unwrap(),
        "--z3",
        &z3,
        "--time-ms",
        "20000",
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));

    // Recursive procedure calls are rejected before SMT.
    let cycle = temp.file("cycle.ax");
    fs::write(
        &cycle,
        "proc a(x: Integer) -> Integer\n\
             ensure result == x\n\
         {\n\
             let y: Integer = call b(x);\n\
             return y;\n\
         }\n\
         proc b(x: Integer) -> Integer\n\
             ensure result == x\n\
         {\n\
             let y: Integer = call a(x);\n\
             return y;\n\
         }\n",
    )
    .unwrap();
    let out = axiom(&[
        "check",
        cycle.to_str().unwrap(),
        "--z3",
        &z3,
        "--time-ms",
        "20000",
    ]);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("recursive call cycle"),
        "{}",
        stderr_text(&out)
    );
}

#[test]
fn native_recursion_and_unbounded_quantifiers() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let add = compile_source(
        &temp,
        "add",
        "entry fn add(a: Integer, b: Integer) -> Integer\n\
             require b >= 0\n\
             ensure result == a + b\n\
             decreases b\n\
             body if b == 0 then a else add(a + 1, b - 1)\n",
        &z3,
    );
    let out = run(&add, &["5", "3"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "8");
    let out = run(&add, &["5", "-1"]);
    assert_eq!(out.status.code(), Some(3));

    let count = compile_source(
        &temp,
        "count",
        "entry proc count(n: Integer) -> Integer\n\
             require n >= 0\n\
             decreases n\n\
             ensure result == 0\n\
         {\n\
             if n == 0 {\n\
                 return 0;\n\
             } else {\n\
                 let r: Integer = call count(n - 1);\n\
                 return r;\n\
             }\n\
         }\n",
        &z3,
    );
    let out = run(&count, &["5"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "0");

    let out = check_source(
        &temp,
        "unbounded_ok",
        "entry proc p(x: Integer) -> Integer\n\
             ensure forall y: Integer :: y + 0 == y\n\
             ensure result == x\n\
         {\n\
             return x;\n\
         }\n",
        &z3,
    );
    assert!(out.status.success(), "{}", stderr_text(&out));
}

#[test]
fn native_break_continue_and_array_element_ranges() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let find = compile_source(
        &temp,
        "find",
        "entry proc find_first(a: Array<Integer>, key: Integer) -> Integer\n\
             ensure result == -1 or (0 <= result and result < length(a) and a[result] == key)\n\
             ensure result == -1 ==> forall i in 0..length(a) - 1 :: a[i] != key\n\
             reads a\n\
         {\n\
             var i: Integer := 0;\n\
             var found: Integer := -1;\n\
             while i < length(a)\n\
                 invariant 0 <= i and i <= length(a)\n\
                 invariant found == -1 or (0 <= found and found < length(a) and a[found] == key)\n\
                 invariant found == -1 ==> forall j in 0..i - 1 :: a[j] != key\n\
                 decreases length(a) - i\n\
             {\n\
                 if a[i] == key {\n\
                     found := i;\n\
                     break;\n\
                 }\n\
                 i := i + 1;\n\
             }\n\
             return found;\n\
         }\n",
        &z3,
    );
    let out = run(&find, &["[1,2,3]", "2"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "1");
    let out = run(&find, &["[1,2,3]", "9"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "-1");

    let skip = compile_source(
        &temp,
        "skip",
        "entry proc skip_loop(a: Array<Integer>) -> Integer\n\
             ensure result == 0\n\
             reads a\n\
         {\n\
             var i: Integer := 0;\n\
             while i < length(a)\n\
                 invariant 0 <= i and i <= length(a)\n\
                 decreases length(a) - i\n\
             {\n\
                 i := i + 1;\n\
                 if i < length(a) {\n\
                     continue;\n\
                 }\n\
             }\n\
             return 0;\n\
         }\n",
        &z3,
    );
    let out = run(&skip, &["[1,2,3]"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "0");

    let set = compile_source(
        &temp,
        "set_positive",
        "entry proc set_positive(a: Array<Integer[1..10]>, i: Integer, v: Integer) -> Integer\n\
             require 0 <= i and i < length(a)\n\
             require 1 <= v and v <= 10\n\
             ensure result == v\n\
             ensure a[i] == v\n\
             modifies a\n\
         {\n\
             a[i] := v;\n\
             return v;\n\
         }\n",
        &z3,
    );
    let out = run(&set, &["[1,2,3]", "1", "5"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "5");
    let out = run(&set, &["[0,2]", "1", "5"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_text(&out).contains("below 1"));
    let out = run(&set, &["[1,2]", "1", "11"]);
    assert_eq!(out.status.code(), Some(3));
}

#[test]
fn rejects_bad_recursion_quantifiers_break_and_ranges() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "rec_no_decreases",
            "fn bad(n: Integer) -> Integer\n\
                 ensure result == 0\n\
                 body if n == 0 then 0 else bad(n - 1)\n\
             entry proc dummy() -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 return 0;\n\
             }\n",
            "recursive call requires decreases",
        ),
        (
            "rec_not_decreasing",
            "entry fn bad(n: Integer) -> Integer\n\
                 require n >= 0\n\
                 ensure result == 0\n\
                 decreases n\n\
                 body if n == 0 then 0 else bad(n)\n",
            "counterexample",
        ),
        (
            "proc_rec_no_decreases",
            "entry proc bad(n: Integer) -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 let r: Integer = call bad(n - 1);\n\
                 return r;\n\
             }\n",
            "recursive call requires decreases",
        ),
        (
            "unbounded_false",
            "entry proc p(x: Integer) -> Integer\n\
                 ensure forall y: Integer :: y >= 0\n\
                 ensure result == x\n\
             {\n\
                 return x;\n\
             }\n",
            "counterexample",
        ),
        (
            "unbounded_in_body",
            "entry proc p(x: Integer) -> Integer\n\
                 ensure result == x\n\
             {\n\
                 var b: Bool := forall y: Integer :: y == y;\n\
                 return x;\n\
             }\n",
            "unbounded quantifiers are only allowed in specifications",
        ),
        (
            "break_outside",
            "entry proc p() -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 break;\n\
                 return 0;\n\
             }\n",
            "break/continue outside loop",
        ),
        (
            "array_range_write",
            "entry proc bad(a: Array<Integer[1..10]>, i: Integer, v: Integer) -> Integer\n\
                 require 0 <= i and i < length(a)\n\
                 ensure result == v\n\
                 modifies a\n\
             {\n\
                 a[i] := v;\n\
                 return v;\n\
             }\n",
            "counterexample",
        ),
        (
            "array_range_call",
            "proc need(a: Array<Integer[1..10]>) -> Integer\n\
                 ensure result == 0\n\
                 reads a\n\
             {\n\
                 return 0;\n\
             }\n\
             entry proc bad(a: Array<Integer>) -> Integer\n\
                 ensure result == 0\n\
                 reads a\n\
             {\n\
                 let r: Integer = call need(a);\n\
                 return r;\n\
             }\n",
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
fn native_swap_old_and_countdown_loop() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let swap = temp.file("swap.ax");
    fs::write(
        &swap,
        "entry proc swap(a: Array<Integer>, i: Integer, j: Integer) -> Integer\n\
             require 0 <= i and i < length(a) and 0 <= j and j < length(a) and i != j\n\
             ensure result == old(a[i])\n\
             ensure a[i] == old(a[j])\n\
             ensure a[j] == old(a[i])\n\
             modifies a\n\
         {\n\
             var t: Integer := a[i];\n\
             a[i] := a[j];\n\
             a[j] := t;\n\
             return t;\n\
         }\n",
    )
    .unwrap();
    let swap_exe = temp.file("swap.exe");
    let out = axiom(&[
        "compile",
        swap.to_str().unwrap(),
        "--z3",
        &z3,
        "--out",
        swap_exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let out = run(&swap_exe, &["[10,20,30]", "0", "2"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "10");
    let out = run(&swap_exe, &["[10,20,30]", "0", "0"]);
    assert_eq!(out.status.code(), Some(3));

    let countdown = temp.file("countdown.ax");
    fs::write(
        &countdown,
        "entry proc countdown(n: Integer) -> Integer\n\
             require n >= 0\n\
             ensure result == 0\n\
         {\n\
             var i: Integer := n;\n\
             while i > 0\n\
                 invariant 0 <= i\n\
                 decreases i\n\
             {\n\
                 i := i - 1;\n\
             }\n\
             return 0;\n\
         }\n",
    )
    .unwrap();
    let countdown_exe = temp.file("countdown.exe");
    let out = axiom(&[
        "compile",
        countdown.to_str().unwrap(),
        "--z3",
        &z3,
        "--out",
        countdown_exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let out = run(&countdown_exe, &["100"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "0");
}
