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
            "axiom-stage6c-{}-{}",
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
        "--no-synth",
        "--time-ms",
        "30000",
    ])
}
fn compile_source(temp: &Temp, name: &str, source: &str, z3: &str) -> (Output, PathBuf) {
    let src = temp.file(&format!("{name}.ax"));
    fs::write(&src, source).unwrap();
    let exe = temp.file(&format!("{name}.exe"));
    let out = axiom(&[
        "compile",
        src.to_str().unwrap(),
        "--z3",
        z3,
        "--no-synth",
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    (out, exe)
}
fn run_exe(path: &Path) -> Output {
    Command::new(path).output().unwrap()
}

#[ignore = "old ownership task API; replaced by Task<T>/async"]
#[test]
fn ownership_tasks_example_checks_compiles_and_is_deterministic() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let checked = axiom(&[
        "check",
        "examples/ownership_tasks.ax",
        "--z3",
        &z3,
        "--no-synth",
        "--time-ms",
        "30000",
    ]);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(summary.contains("longest: verified"), "{summary}");
    assert!(summary.contains("worker: verified proc"), "{summary}");
    assert!(summary.contains("main: verified proc"), "{summary}");

    let exe = temp.file("ownership_tasks.exe");
    let compiled = axiom(&[
        "compile",
        "examples/ownership_tasks.ax",
        "--z3",
        &z3,
        "--no-synth",
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let expected = "alpha\nworker-a\nworker-b\nworker-a\ndone\n0";
    for _ in 0..5 {
        let out = run_exe(&exe);
        assert!(out.status.success(), "{}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected);
    }
}

#[test]
fn ownership_rejects_dangling_views_moves_and_unsafe_task_transfers() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases: &[(&str, &str, &str)] = &[
        (
            "use_after_move",
            "entry proc main() -> Integer\n\
                 effects console\n\
                 ensure true\n\
             {\n\
                 let a: Text = \"hi\";\n\
                 let b: Text = move a;\n\
                 call println(a);\n\
                 return 0;\n\
             }\n",
            "ownership: use of moved value a",
        ),
        (
            "double_move",
            "entry proc main() -> Integer\n\
                 ensure true\n\
             {\n\
                 let a: Text = \"hi\";\n\
                 let b: Text = move a;\n\
                 let c: Text = move a;\n\
                 return 0;\n\
             }\n",
            "ownership: use of moved value a",
        ),
        (
            "stale_view_after_reassign",
            "entry proc main() -> Integer\n\
                 effects console\n\
                 ensure true\n\
             {\n\
                 var a: Text := \"x\";\n\
                 let v: view Text = a;\n\
                 a := \"y\";\n\
                 call println(to_owned(v));\n\
                 return 0;\n\
             }\n",
            "ownership: view v borrows a, which was reassigned",
        ),
        (
            "stale_view_after_owner_move",
            "entry proc main() -> Integer\n\
                 effects console\n\
                 ensure true\n\
             {\n\
                 let a: Text = \"hi\";\n\
                 let v: view Text = a;\n\
                 let b: Text = move a;\n\
                 call println(to_owned(v));\n\
                 return 0;\n\
             }\n",
            "ownership: view v borrows a, which was moved",
        ),
        (
            "return_view_of_owned_param",
            "proc bad(t: Text) -> view Text\n\
                 ensure true\n\
             {\n\
                 return t;\n\
             }\n\
             entry proc main() -> Integer\n\
                 ensure true\n\
             {\n\
                 return 0;\n\
             }\n",
            "ownership: cannot return a view of local or owned value t",
        ),
        (
            "return_view_of_literal",
            "fn bad() -> view Text\n\
                 ensure true\n\
                 body \"x\"\n\
             entry proc main() -> Integer\n\
                 ensure true\n\
             {\n\
                 return 0;\n\
             }\n",
            "ownership: a view must borrow a named variable",
        ),
        (
            "bind_view_to_owned_call",
            "fn mk() -> Text\n\
                 ensure true\n\
                 body \"x\"\n\
             entry proc main() -> Integer\n\
                 ensure true\n\
             {\n\
                 let v: view Text = mk();\n\
                 return 0;\n\
             }\n",
            "returns an owned value, not a view",
        ),
        (
            "nested_view_in_record",
            "record R { items: List<view Text> }\n\
             entry proc main() -> Integer\n\
                 ensure true\n\
             {\n\
                 return 0;\n\
             }\n",
            "cannot have view type",
        ),
        (
            "move_borrowed_array_param",
            "proc p(a: Array<Integer>)\n\
                 modifies a\n\
                 ensure true\n\
             {\n\
                 let b: Array<Integer> = move a;\n\
             }\n\
             entry proc main() -> Integer\n\
                 ensure true\n\
             {\n\
                 return 0;\n\
             }\n",
            "cannot move borrowed array parameter a",
        ),
        (
            "move_copy_integer",
            "entry proc main() -> Integer\n\
                 ensure true\n\
             {\n\
                 let n: Integer = 1;\n\
                 let m: Integer = move n;\n\
                 return 0;\n\
             }\n",
            "is Copy; move applies to owned heap values",
        ),
        (
            "move_view",
            "entry proc main() -> Integer\n\
                 ensure true\n\
             {\n\
                 let a: Text = \"x\";\n\
                 let v: view Text = a;\n\
                 let b: Text = move v;\n\
                 return 0;\n\
             }\n",
            "cannot move view v; use to_owned(v)",
        ),
        (
            "move_into_view_parameter",
            "fn use_view(x: view Text) -> Integer\n\
                 ensure true\n\
                 body length(x)\n\
             entry proc main() -> Integer\n\
                 ensure true\n\
             {\n\
                 let a: Text = \"x\";\n\
                 let n: Integer = use_view(move a);\n\
                 return 0;\n\
             }\n",
            "view parameter x of use_view borrows its argument; move is not allowed",
        ),
    ];
    for (name, source, expected) in cases {
        let out = check_source(&temp, name, source, &z3);
        assert!(!out.status.success(), "{name}: unexpectedly accepted");
        let combined = format!("{}\n{}", stderr_text(&out), stdout_text(&out));
        assert!(
            combined.contains(expected),
            "{name}: expected {expected:?}, got {combined}"
        );
    }
}

#[ignore = "old ownership task API; replaced by Task<T>/async"]
#[test]
fn task_join_orders_work_and_to_owned_crosses_the_task_boundary() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
proc show(label: Text)
    effects console, task
    ensure true
{
    call println(label);
    call task_yield();
    call println(label);
}

entry proc main() -> Integer
    effects task, console
    ensure true
{
    let base: Text = \"value\";
    let borrowed: view Text = base;
    let fresh: Text = to_owned(borrowed);
    let t: Integer = spawn show(move fresh);
    call println(to_owned(borrowed));
    call task_join(t);
    call println(\"joined\");
    return 0;
}
";
    let (compiled, exe) = compile_source(&temp, "task_boundary", source, &z3);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = run_exe(&exe);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "value\nvalue\nvalue\njoined\n0");
}

#[test]
fn views_of_records_and_arrays_are_read_only_borrows() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
record Pair { left: Integer, right: Text }

fn label(p: view Pair) -> view Text
    ensure true
    body p.right

proc first(a: view Array<Integer>) -> Integer
    require length(a) > 0
    ensure result == a[0]
{
    return a[0];
}

entry proc main(arr: Array<Integer>) -> Integer
    effects console
    reads arr
    require length(arr) > 0
    ensure result == arr[0]
{
    let p: Pair = Pair { left: 1, right: \"x\" };
    let l: view Text = label(p);
    call println(to_owned(l));
    let r: Integer = call first(arr);
    return r;
}
";
    let (compiled, exe) = compile_source(&temp, "view_records_arrays", source, &z3);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = Command::new(&exe).arg("[7,8]").output().unwrap();
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "x\n7");
}

#[ignore = "old ownership task API; replaced by Task<T>/async"]
#[test]
fn many_spawned_tasks_run_and_free_their_arenas() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
proc noop(x: Integer)
    require x >= 0
    ensure true
{
    let doubled: Integer = x + x;
    let text: Text = int_to_text(doubled);
}

entry proc main() -> Integer
    effects task
    ensure true
{
    var i: Integer := 0;
    while i < 64
        invariant 0 <= i and i <= 64
        decreases 64 - i
    {
        let t: Integer = spawn noop(i);
        call task_join(t);
        i := i + 1;
    }
    return 0;
}
";
    let (compiled, exe) = compile_source(&temp, "many_tasks", source, &z3);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = run_exe(&exe);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "0");
}

#[ignore = "old ownership task API; replaced by Task<T>/async"]
#[test]
fn task_join_requires_positive_handle_and_declared_effect() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let bad_handle = "\
entry proc main() -> Integer
    effects task
    ensure true
{
    let zero: Integer = 0;
    call task_join(zero);
    return 0;
}
";
    let out = check_source(&temp, "bad_handle", bad_handle, &z3);
    assert!(!out.status.success());
    let combined = format!("{}\n{}", stderr_text(&out), stdout_text(&out));
    assert!(
        combined.contains("task_join") || combined.contains("precondition"),
        "{combined}"
    );

    let bad_effect = "\
entry proc main() -> Integer
    effects console
    ensure true
{
    call task_yield();
    return 0;
}
";
    let out = check_source(&temp, "bad_effect", bad_effect, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("effect task is used but not declared"),
        "{}",
        stderr_text(&out)
    );
}
