#![cfg(windows)]
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-stage6a-{}-{}",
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
fn run_with_stdin_env(path: &Path, args: &[&str], input: &str, env: &[(&str, &str)]) -> Output {
    let mut command = Command::new(path);
    command
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (key, value) in env {
        command.env(key, value);
    }
    let mut child = command.spawn().unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn run_with_stdin(path: &Path, args: &[&str], input: &str) -> Output {
    let mut child = Command::new(path)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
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
fn text_literals_length_slicing_comparison_and_utf8() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
entry fn text_ops(s: Text, lo: Integer, hi: Integer) -> Integer
    require 0 <= lo and lo <= hi and hi <= length(s)
    ensure result == length(slice(s, lo, hi))
    body length(slice(s, lo, hi))
";
    let checked = check_source(&temp, "text_ops", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = compile_source(&temp, "text_ops", source, &z3);
    let out = run(&exe, &["héllo", "1", "4"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "3");
    let out = run(&exe, &["héllo", "4", "2"]);
    assert_eq!(out.status.code(), Some(3));
    let out = run(&exe, &["héllo", "1"]);
    assert_eq!(out.status.code(), Some(2));

    let text_result = "\
entry fn first_two() -> Text
    ensure result == \"hé\"
    body slice(\"héllo\", 0, 2)
";
    let checked = check_source(&temp, "text_result", text_result, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = compile_source(&temp, "text_result", text_result, &z3);
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "hé");

    let comparison = "\
entry fn text_cmp() -> Bool
    ensure result == (starts_with(\"abcd\", \"ab\") and \"a\" < \"b\" and (\"ab\" + \"cd\") == \"abcd\")
    body starts_with(\"abcd\", \"ab\") and \"a\" < \"b\" and (\"ab\" + \"cd\") == \"abcd\"
";
    let checked = check_source(&temp, "text_cmp", comparison, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = compile_source(&temp, "text_cmp", comparison, &z3);
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "true");
}

#[test]
fn option_result_general_fields_arrays_and_record_update() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
record Meta {
    tag: Text,
    active: Bool,
    invariant length(tag) > 0
}

record State {
    count: Integer,
    meta: Meta,
    items: Array<Integer>,
    invariant count >= 0
    invariant length(items) >= 1
}

enum Event {
    Added(Text, Integer),
    Removed(Bool, Text),
    Samples(Array<Integer>)
}

fn event_size(e: Event) -> Integer
    ensure result == match e {
        Added(t, n) => length(t),
        Removed(b, t) => length(t) + (if b then 1 else 0),
        Samples(a) => length(a)
    }
    body match e {
        Added(t, n) => length(t),
        Removed(b, t) => length(t) + (if b then 1 else 0),
        Samples(a) => length(a)
    }

fn state_count(s: State) -> Integer
    ensure result == s.count
    ensure result >= 0
    body s.count

fn maybe_count(s: State) -> Option<Integer>
    ensure match result {
        Some(v) => v == s.count,
        None => false
    }
    body Some(s.count)

fn checked(s: State) -> Result<Integer, Text>
    ensure match result {
        Ok(v) => v == s.count and s.count >= 0,
        Err(msg) => s.count < 0
    }
    body if s.count >= 0 then Ok(s.count) else Err(\"negative\")

entry proc run(a: Array<Integer>, flag: Bool) -> Integer
    require length(a) >= 1
    require a[0] >= 0
    ensure true
    reads a
{
    let meta: Meta = Meta { tag: \"job\", active: flag };
    var state: State := State { count: 1, meta: meta, items: a };
    let tail: Slice<Integer> = slice(a, 0, length(a));
    let e1: Event = Event::Added(state.meta.tag, state.count);
    let e2: Event = Event::Samples(state.items);
    let e3: Event = Event::Removed(state.meta.active, \"x\");
    let opt: Option<Integer> = maybe_count(state);
    let n: Integer = match opt { Some(v) => v, None => 0 };
    let res: Result<Integer, Text> = checked(state);
    let m: Integer = match res { Ok(v) => v, Err(msg) => 0 };
    let total: Integer = event_size(e1) + event_size(e2) + event_size(e3)
        + n + m + state.items[0] + length(tail) - length(tail) + state_count(state) - 1;
    state := state {
        count: state.count + event_size(e1),
        meta: state.meta { active: not state.meta.active }
    };
    return total + state.count;
}
";
    let checked = check_source(&temp, "general", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = compile_source(&temp, "general", source, &z3);
    let out = run(&exe, &["[5,6]", "true"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    // total = 3 + 2 + 2 + 1 + 1 + 5 + 0 + 0 = 14; count becomes 1 + 3 = 4.
    assert_eq!(stdout_text(&out), "18");
    let out = run(&exe, &["[0]", "false"]);
    assert!(out.status.success(), "{}", stderr_text(&out));

    let bad_update = "\
record Account {
    balance: Integer,
    invariant balance >= 0
}
entry proc bad(b: Integer, d: Integer) -> Integer
    require b >= 0
    ensure true
{
    var acc: Account := Account { balance: b };
    acc := acc { balance: acc.balance - d };
    return 0;
}
";
    let out = check_source(&temp, "bad_update", bad_update, &z3);
    assert!(!out.status.success());
    assert!(stderr_text(&out).contains("counterexample"));
}

#[test]
fn streaming_command_processor_handles_multiline_crlf_and_eof() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let checked = axiom(&[
        "check",
        "examples/stream_commands.ax",
        "--z3",
        &z3,
        "--time-ms",
        "20000",
    ]);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(
        summary.contains("Counter: verified record invariant"),
        "{summary}"
    );
    assert!(summary.contains("main: verified proc"), "{summary}");

    let exe = temp.file("stream_commands.exe");
    let out = axiom(&[
        "compile",
        "examples/stream_commands.ax",
        "--z3",
        &z3,
        "--time-ms",
        "20000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));

    let input =
        "add 10\r\nadd 5\r\nsub 7\r\nsub 20\r\nadd -1\r\nadd x\r\nshow\r\nquiet\r\nunknown\r\nshow";
    let out = run_with_stdin(&exe, &[], input);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "OK 10\nOK 15\nOK 8\nERR underflow\nERR negative amount\nERR invalid integer\ncounter=8\nOK quiet\nERR unknown command\ncounter=8\nBYE"
    );
    assert!(out.stderr.is_empty(), "{}", stderr_text(&out));

    let empty = run_with_stdin(&exe, &[], "");
    assert!(empty.status.success(), "{}", stderr_text(&empty));
    assert_eq!(stdout_text(&empty), "BYE");
    let big = "add 123456789012345678901234567890\nshow";
    let out = run_with_stdin(&exe, &[], big);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "OK 123456789012345678901234567890\ncounter=123456789012345678901234567890\nBYE"
    );
    let wrong_args = run(&exe, &["extra"]);
    assert_eq!(wrong_args.status.code(), Some(2));
}

#[test]
fn explicit_console_and_file_effects_files_and_errors() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
proc save(path: Text, content: Text)
    effects file
    ensure true
{
    call write_file(path, content);
}

entry proc main(path: Text, content: Text)
    effects file, console
    ensure true
{
    call save(path, content);
    let text: Text = call read_file(path);
    call println(text);
}
";
    let checked = check_source(&temp, "io_effects", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let exe = compile_source(&temp, "io_effects", source, &z3);
    let data = temp.file("data.txt");
    let out = run(&exe, &[data.to_str().unwrap(), "hello from AxiomForge"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "hello from AxiomForge");
    assert_eq!(fs::read_to_string(&data).unwrap(), "hello from AxiomForge");

    let reader = "\
entry proc main(path: Text)
    effects file
    ensure true
{
    let text: Text = call read_file(path);
    call write_file(path, text);
}
";
    let exe = compile_source(&temp, "io_reader", reader, &z3);
    let missing = temp.file("does-not-exist.txt");
    let out = run(&exe, &[missing.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(4));
    assert!(out.stdout.is_empty());

    let undeclared = "\
entry proc main() -> Integer
    ensure result == 0
{
    call println(\"hi\");
    return 0;
}
";
    let out = check_source(&temp, "undeclared_effect", undeclared, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("effect console is used but not declared"),
        "{}",
        stderr_text(&out)
    );
    let propagated = "\
proc helper(path: Text)
    effects file
    ensure true
{
    call write_file(path, \"x\");
}
entry proc main(path: Text) -> Integer
    ensure result == 0
{
    call helper(path);
    return 0;
}
";
    let out = check_source(&temp, "propagated_effect", propagated, &z3);
    assert!(!out.status.success());
    assert!(
        stderr_text(&out).contains("effect file is used but not declared"),
        "{}",
        stderr_text(&out)
    );
}

#[test]
fn rejects_bad_slices_generic_constructors_and_updates() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "slice_bounds",
            "entry fn bad(s: Text) -> Text\n\
                 ensure result == slice(s, 0, length(s))\n\
                 body slice(s, 0, length(s) + 1)\n",
            "counterexample",
        ),
        (
            "none_without_context",
            "entry proc bad() -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 let x: Integer = None;\n\
                 return 0;\n\
             }\n",
            "Option type annotation required for None",
        ),
        (
            "some_type_mismatch",
            "entry proc bad() -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 let x: Option<Text> = Some(1);\n\
                 return 0;\n\
             }\n",
            "type mismatch in Some",
        ),
        (
            "nonexhaustive_option",
            "entry proc bad(x: Integer) -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 let opt: Option<Integer> = Some(x);\n\
                 let v: Integer = match opt { Some(n) => n };\n\
                 return v;\n\
             }\n",
            "not exhaustive",
        ),
        (
            "update_non_record",
            "entry proc bad(x: Integer) -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 let y: Integer = x { value: 1 };\n\
                 return y;\n\
             }\n",
            "record update expects a record",
        ),
        (
            "update_unknown_field",
            "record A { x: Integer }\n\
             entry proc bad() -> Integer\n\
                 ensure result == 0\n\
             {\n\
                 let a: A = A { x: 1 };\n\
                 let b: A = a { y: 2 };\n\
                 return b.x;\n\
             }\n",
            "unknown field y in A",
        ),
        (
            "record_array_field_invariant",
            "record Bag {\n\
                 items: Array<Integer>,\n\
                 invariant length(items) >= 1\n\
             }\n\
             entry proc bad(a: Array<Integer>) -> Integer\n\
                 ensure result == 0\n\
                 reads a\n\
             {\n\
                 let b: Bag = Bag { items: a };\n\
                 return length(b.items);\n\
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

fn arena_peak(stderr: &str) -> usize {
    stderr
        .lines()
        .find_map(|line| {
            line.split_whitespace()
                .find_map(|part| part.strip_prefix("peak_live="))
        })
        .and_then(|v| v.parse().ok())
        .unwrap_or_else(|| panic!("missing arena stats in {stderr:?}"))
}

#[test]
fn long_streaming_input_keeps_arena_bounded() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = temp.file("stream_commands.exe");
    let out = axiom(&[
        "compile",
        "examples/stream_commands.ax",
        "--z3",
        &z3,
        "--time-ms",
        "20000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let small_input = "add 1\nshow\n";
    let large_input = format!("{}show\n", "add 1\n".repeat(4000));
    let small = run_with_stdin_env(&exe, &[], small_input, &[("AXIOM_ARENA_STATS", "1")]);
    let large = run_with_stdin_env(&exe, &[], &large_input, &[("AXIOM_ARENA_STATS", "1")]);
    assert!(small.status.success(), "{}", stderr_text(&small));
    assert!(large.status.success(), "{}", stderr_text(&large));
    let small_peak = arena_peak(&stderr_text(&small));
    let large_peak = arena_peak(&stderr_text(&large));
    assert!(
        large_peak <= small_peak + 8,
        "arena grew on long input: small={small_peak}, large={large_peak}"
    );
    assert!(large_peak < 64, "unexpected peak_live={large_peak}");
    let large_stdout = stdout_text(&large);
    assert!(
        large_stdout.ends_with("counter=4000\nBYE"),
        "{large_stdout}"
    );
}

#[test]
fn loop_arena_copies_array_bigints_and_nested_text() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let bump = "\
entry proc bump(a: Array<Integer>, n: Integer) -> Integer
    require n >= 1 and n <= length(a)
    ensure result == a[0]
    modifies a
{
    var i: Integer := 0;
    while i < n
        invariant 0 <= i and i <= n
        decreases n - i
    {
        a[i] := a[i] + 1000000000000000000000000000000;
        i := i + 1;
    }
    return a[0];
}
";
    let bump_exe = compile_source(&temp, "bump", bump, &z3);
    let out = run(&bump_exe, &["[1,2,3]", "3"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "1000000000000000000000000000001");

    let nested = "\
entry proc build(n: Integer) -> Text
    require n >= 0
    ensure true
{
    var i: Integer := 0;
    var s: Text := \"x\";
    while i < n
        invariant 0 <= i and i <= n
        decreases n - i
    {
        var j: Integer := 0;
        while j < n
            invariant 0 <= j and j <= n
            decreases n - j
        {
            s := s + \"a\";
            j := j + 1;
            if j == 2 { continue; }
        }
        i := i + 1;
        if i == 2 { continue; }
    }
    return s;
}
";
    let nested_exe = compile_source(&temp, "nested", nested, &z3);
    let out = run(&nested_exe, &["3"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "xaaaaaaaaa");
}

#[test]
fn slice_smt_abstraction_is_deterministic() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
fn same_slice(a: Array<Integer>, lo: Integer, hi: Integer) -> Bool
    require 0 <= lo and lo < hi and hi <= length(a)
    ensure result == (slice(a, lo, hi)[0] == slice(a, lo, hi)[0])
    body slice(a, lo, hi)[0] == slice(a, lo, hi)[0]

entry fn first_of_slice(a: Array<Integer>, lo: Integer, hi: Integer) -> Integer
    require 0 <= lo and lo < hi and hi <= length(a)
    ensure result == slice(a, lo, hi)[0]
    body slice(a, lo, hi)[0]
";
    let checked = check_source(&temp, "slice_det", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(summary.contains("same_slice: verified"), "{summary}");
    assert!(summary.contains("first_of_slice: verified"), "{summary}");

    let exe = compile_source(&temp, "slice_det_exe", source, &z3);
    let out = run(&exe, &["[5,7,9]", "1", "3"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "7");
    for args in [
        vec!["[5,7,9]", "2", "2"],
        vec!["[5,7,9]", "1", "4"],
        vec!["[5,7,9]", "1"],
    ] {
        let out = run(&exe, &args);
        assert!(
            matches!(out.status.code(), Some(2) | Some(3)),
            "{args:?}: {:?}",
            out.status.code()
        );
    }
}
