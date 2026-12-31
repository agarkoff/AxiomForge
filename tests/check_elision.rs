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
            "axiom-elision-{}-{}",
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

fn axiom(args: &[&str], env: &[(&str, &str)]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_axiom"));
    command.args(args);
    for (key, value) in env {
        command.env(key, value);
    }
    command.output().unwrap()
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
fn run_stdin(path: &Path, args: &[&str], input: &str) -> Output {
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

fn compile(
    src: &Path,
    z3: &str,
    out: &Path,
    release: bool,
    stats_json: bool,
    dump: Option<&Path>,
) -> Output {
    let mut args: Vec<String> = vec![
        "compile".into(),
        src.to_string_lossy().into_owned(),
        "--z3".into(),
        z3.into(),
        "--time-ms".into(),
        "30000".into(),
        "--out".into(),
        out.to_string_lossy().into_owned(),
    ];
    if release {
        args.push("--release".into());
    }
    if stats_json {
        args.push("--stats".into());
        args.push("--format=json".into());
    }
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let mut env: Vec<(&str, &str)> = vec![];
    let dump_text = dump.map(|path| path.to_string_lossy().into_owned());
    if let Some(path) = &dump_text {
        env.push(("AXIOM_DUMP_CLIF", path.as_str()));
    }
    axiom(&refs, &env)
}

fn json_field<'a>(json: &'a str, key: &str) -> &'a str {
    let marker = format!("\"{key}\":");
    let start = json
        .find(&marker)
        .unwrap_or_else(|| panic!("missing {key} in {json}"))
        + marker.len();
    let rest = &json[start..];
    if let Some(quoted) = rest.strip_prefix('"') {
        let end = quoted.find('"').unwrap();
        &rest[1..end + 1]
    } else {
        let end = rest
            .find(|c: char| !c.is_ascii_digit() && c != '-')
            .unwrap_or(rest.len());
        &rest[..end]
    }
}
fn json_num(json: &str, key: &str) -> usize {
    json_field(json, key).parse().unwrap()
}

fn compile_pair(temp: &Temp, name: &str, source: &str, z3: &str) -> (PathBuf, PathBuf) {
    let src = temp.file(&format!("{name}.ax"));
    fs::write(&src, source).unwrap();
    let guard = temp.file(&format!("{name}_guard.exe"));
    let release = temp.file(&format!("{name}_release.exe"));
    let guard_out = compile(&src, z3, &guard, false, true, None);
    assert!(
        guard_out.status.success(),
        "guard {name}: {}\n{}",
        stdout_text(&guard_out),
        stderr_text(&guard_out)
    );
    let release_out = compile(&src, z3, &release, true, true, None);
    assert!(
        release_out.status.success(),
        "release {name}: {}\n{}",
        stdout_text(&release_out),
        stderr_text(&release_out)
    );
    (guard, release)
}

fn assert_same_run(
    guard: &Path,
    release: &Path,
    args: &[&str],
    stdin: &str,
    context: &str,
) -> Output {
    let g = if stdin.is_empty() {
        run(guard, args)
    } else {
        run_stdin(guard, args, stdin)
    };
    let r = if stdin.is_empty() {
        run(release, args)
    } else {
        run_stdin(release, args, stdin)
    };
    assert_eq!(g.status.code(), r.status.code(), "{context}");
    assert_eq!(g.stdout, r.stdout, "{context}");
    assert_eq!(g.stderr, r.stderr, "{context}");
    r
}

const SET_AND_READ: &str = "\
entry proc set_and_read(a: Array<Integer>, i: Integer, key: Integer) -> Integer
    require 0 <= i and i < length(a)
    ensure result == key
    modifies a
{
    a[i] := key;
    return a[i];
}
";

#[test]
fn release_elides_proven_array_index_guards_and_guard_mode_is_unchanged() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let src = temp.file("set_and_read.ax");
    fs::write(&src, SET_AND_READ).unwrap();
    let guard_exe = temp.file("guard.exe");
    let release_exe = temp.file("release.exe");
    let guard_dump = temp.file("clif_guard");
    let release_dump = temp.file("clif_release");

    let guard = compile(&src, &z3, &guard_exe, false, true, Some(&guard_dump));
    assert!(
        guard.status.success(),
        "{}\n{}",
        stdout_text(&guard),
        stderr_text(&guard)
    );
    let guard_json = stdout_text(&guard);
    assert_eq!(json_field(&guard_json, "mode"), "guards");
    assert_eq!(json_num(&guard_json, "guards_total"), 4);
    assert_eq!(json_num(&guard_json, "guards_elided"), 0);
    assert_eq!(json_num(&guard_json, "BoundsRead"), 0);
    assert_eq!(json_num(&guard_json, "BoundsWrite"), 0);
    let guard_digest = json_field(&guard_json, "proofs_digest").to_string();

    let release = compile(&src, &z3, &release_exe, true, true, Some(&release_dump));
    assert!(
        release.status.success(),
        "{}\n{}",
        stdout_text(&release),
        stderr_text(&release)
    );
    let release_json = stdout_text(&release);
    assert_eq!(json_field(&release_json, "mode"), "release");
    assert_eq!(json_num(&release_json, "guards_total"), 4);
    assert_eq!(json_num(&release_json, "guards_elided"), 2);
    assert_eq!(json_num(&release_json, "BoundsRead"), 1);
    assert_eq!(json_num(&release_json, "BoundsWrite"), 1);
    assert_eq!(json_field(&release_json, "proofs_digest"), guard_digest);
    assert_ne!(guard_json, release_json);

    let guard_clif = fs::read_to_string(guard_dump.join("set_and_read.clif")).unwrap();
    let release_clif = fs::read_to_string(release_dump.join("set_and_read.clif")).unwrap();
    let guard_calls = guard_clif.matches("call fn").count();
    let release_calls = release_clif.matches("call fn").count();
    assert!(guard_calls >= 3, "{guard_clif}");
    assert_eq!(release_calls, 1, "{release_clif}");
    assert!(
        release_clif.contains("load.i64 notrap aligned v0+8"),
        "{release_clif}"
    );
    assert!(
        release_clif.contains("store notrap aligned"),
        "{release_clif}"
    );
    assert!(release_clif.contains("ishl"), "{release_clif}");
    assert!(guard_clif.contains("v3 = call"), "{guard_clif}");

    for (args, expected) in [
        (&["[1,2,3]", "0", "7"][..], "7"),
        (&["[1,2,3]", "2", "42"][..], "42"),
        (&["[10]", "0", "-5"][..], "-5"),
    ] {
        let out = assert_same_run(&guard_exe, &release_exe, args, "", &format!("{args:?}"));
        assert!(out.status.success(), "{}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected);
    }
    let invalid = assert_same_run(
        &guard_exe,
        &release_exe,
        &["[1,2,3]", "3", "4"],
        "",
        "out of bounds precondition",
    );
    assert_eq!(invalid.status.code(), Some(3));
    assert!(stderr_text(&invalid).contains("precondition violated"));
}

#[test]
fn release_text_stats_are_deterministic() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let src = temp.file("stats.ax");
    fs::write(&src, SET_AND_READ).unwrap();
    let out = temp.file("stats.exe");
    let mut texts = vec![];
    for _ in 0..2 {
        let result = axiom(
            &[
                "compile",
                src.to_str().unwrap(),
                "--z3",
                &z3,
                "--time-ms",
                "20000",
                "--stats",
                "--release",
                "--out",
                out.to_str().unwrap(),
            ],
            &[],
        );
        assert!(
            result.status.success(),
            "{}\n{}",
            stdout_text(&result),
            stderr_text(&result)
        );
        let elision_line = stderr_text(&result)
            .lines()
            .find(|line| line.starts_with("elision:"))
            .unwrap_or_default()
            .to_string();
        assert!(!elision_line.is_empty(), "{}", stderr_text(&result));
        texts.push(elision_line);
    }
    assert_eq!(texts[0], texts[1]);
    assert!(texts[0].contains("elision: mode=release"), "{}", texts[0]);
    assert!(texts[0].contains("guards_total=4"), "{}", texts[0]);
    assert!(texts[0].contains("guards_elided=2"), "{}", texts[0]);
    assert!(texts[0].contains("BoundsRead:1"), "{}", texts[0]);
    assert!(texts[0].contains("BoundsWrite:1"), "{}", texts[0]);
    assert!(texts[0].contains("proofs_digest="), "{}", texts[0]);
}

#[test]
fn release_without_proof_record_keeps_the_guard() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
entry proc check(a: Array<Integer>) -> Integer
    require length(a) > 0 and a[0] == 1
    ensure result == 1
    reads a
{
    return 1;
}
";
    let src = temp.file("require_index.ax");
    fs::write(&src, source).unwrap();
    let exe = temp.file("require_index.exe");
    let out = compile(&src, &z3, &exe, true, true, None);
    assert!(
        out.status.success(),
        "{}\n{}",
        stdout_text(&out),
        stderr_text(&out)
    );
    let json = stdout_text(&out);
    assert_eq!(json_num(&json, "guards_total"), 3);
    assert_eq!(json_num(&json, "guards_elided"), 0);
    let good = assert_same_run(&exe, &exe, &["[1,2]"], "", "proven-in-contract guard");
    assert!(good.status.success(), "{}", stderr_text(&good));
    assert_eq!(stdout_text(&good), "1");
    let bad = run(&exe, &["[2]"]);
    assert_eq!(bad.status.code(), Some(3));
    let empty = run(&exe, &["[]"]);
    assert_eq!(empty.status.code(), Some(3));
}

#[test]
fn guard_and_release_match_on_examples_and_boundary_programs() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();

    let examples: [(&str, &[&str], &str); 3] = [
        ("examples/binary_search.ax", &["[1,3,5,8,13]", "8"], ""),
        ("examples/stream_commands.ax", &[], "add 10\nshow\n"),
        ("examples/protocol_data.ax", &[], ""),
    ];
    for (index, (path, args, input)) in examples.into_iter().enumerate() {
        let name = format!("example_{index}");
        let guard = temp.file(&format!("{name}_guard.exe"));
        let release = temp.file(&format!("{name}_release.exe"));
        let src = Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
        let g = compile(&src, &z3, &guard, false, false, None);
        assert!(
            g.status.success(),
            "guard {path}: {}\n{}",
            stdout_text(&g),
            stderr_text(&g)
        );
        let r = compile(&src, &z3, &release, true, false, None);
        assert!(
            r.status.success(),
            "release {path}: {}\n{}",
            stdout_text(&r),
            stderr_text(&r)
        );
        let out = assert_same_run(&guard, &release, args, input, path);
        assert!(out.status.success(), "{path}: {}", stderr_text(&out));
    }

    let bank_src = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/bank_events.ax");
    let bank_guard = temp.file("bank_guard.exe");
    let bank_release = temp.file("bank_release.exe");
    let g = compile(&bank_src, &z3, &bank_guard, false, true, None);
    assert!(g.status.success(), "{}", stderr_text(&g));
    let r = compile(&bank_src, &z3, &bank_release, true, true, None);
    assert!(r.status.success(), "{}", stderr_text(&r));
    let zeros10 = "[0,0,0,0,0,0,0,0,0,0]";
    let zeros70 = format!("[{}]", vec!["0"; 70].join(","));
    let out = assert_same_run(
        &bank_guard,
        &bank_release,
        &[zeros10, &zeros70],
        "status\ndeposit 00000001 00000000 000000000100\nstatus\n",
        "bank_events",
    );
    assert!(out.status.success(), "{}", stderr_text(&out));

    let programs = [
        (
            "sum",
            "\
entry proc sum(a: Array<Integer>) -> Integer
    ensure true
    reads a
{
    var i: Integer := 0;
    var s: Integer := 0;
    while i < length(a)
        invariant 0 <= i and i <= length(a)
        decreases length(a) - i
    {
        s := s + a[i];
        i := i + 1;
    }
    return s;
}
",
            vec![
                (vec!["[1,2,3,4]"], "10"),
                (
                    vec!["[999999999999999999999999999999,-1000000000000000000000000000000]"],
                    "-1",
                ),
                (vec!["[]"], "0"),
            ],
            false,
        ),
        (
            "fill",
            "\
entry proc fill(a: Array<Integer>) -> Integer
    ensure true
    modifies a
{
    var i: Integer := 0;
    while i < length(a)
        invariant 0 <= i and i <= length(a)
        decreases length(a) - i
    {
        a[i] := i + 1;
        i := i + 1;
    }
    return length(a);
}
",
            vec![
                (vec!["[7,8,9]"], "3"),
                (vec!["[7]"], "1"),
                (vec!["[]"], "0"),
            ],
            false,
        ),
        (
            "diag",
            "\
entry proc diag(a: Array<Integer>) -> Integer
    ensure true
    reads a
{
    var i: Integer := 0;
    var total: Integer := 0;
    while i < length(a)
        invariant 0 <= i and i <= length(a)
        decreases length(a) - i
    {
        var j: Integer := 0;
        while j < length(a)
            invariant 0 <= j and j <= length(a)
            decreases length(a) - j
        {
            if j == i {
                j := j + 1;
            } else {
                if a[i] == a[j] {
                    total := total + 1;
                } else {
                    total := total + 0;
                }
                j := j + 1;
            }
        }
        i := i + 1;
    }
    return total;
}
",
            vec![
                (vec!["[1,2,1,3,1]"], "6"),
                (vec!["[]"], "0"),
                (vec!["[5]"], "0"),
            ],
            false,
        ),
        (
            "scan_break_continue",
            "\
entry proc scan(a: Array<Integer>) -> Integer
    ensure true
    reads a
{
    var i: Integer := 0;
    var total: Integer := 0;
    while i < length(a)
        invariant 0 <= i and i <= length(a)
        decreases length(a) - i
    {
        if a[i] < 0 {
            i := i + 1;
            continue;
        }
        if a[i] == 99 {
            total := total + a[i];
            break;
        }
        total := total + a[i];
        i := i + 1;
    }
    return total;
}
",
            vec![
                (vec!["[1,-2,3,99,5]"], "103"),
                (vec!["[1,2]"], "3"),
                (vec!["[-1]"], "0"),
            ],
            false,
        ),
        (
            "const_pure_index",
            "\
const ZERO: Integer = 0

fn first(a: Array<Integer>) -> Integer
    require 0 < length(a)
    ensure result == a[ZERO]
    body a[ZERO]

entry proc call_first(a: Array<Integer>) -> Integer
    require 0 < length(a)
    ensure result == a[ZERO]
    reads a
{
    let value: Integer = first(a);
    return value;
}
",
            vec![(vec!["[7,8,9]"], "7")],
            false,
        ),
    ];
    for (name, source, cases, _) in programs {
        let (guard, release) = compile_pair(&temp, name, source, &z3);
        for (args, expected) in cases {
            let arg_refs: Vec<&str> = args.to_vec();
            let out = assert_same_run(&guard, &release, &arg_refs, "", name);
            assert!(out.status.success(), "{name}: {}", stderr_text(&out));
            assert_eq!(stdout_text(&out), expected, "{name} {arg_refs:?}");
        }
    }
}

#[test]
fn release_rejects_unsafe_programs_before_codegen() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let bad = "\
entry proc bad(a: Array<Integer>) -> Integer
    ensure true
    reads a
{
    return a[length(a)];
}
";
    let src = temp.file("bad_bounds.ax");
    fs::write(&src, bad).unwrap();
    let guard_exe = temp.file("bad_guard.exe");
    let release_exe = temp.file("bad_release.exe");
    for (release, exe) in [(false, &guard_exe), (true, &release_exe)] {
        let out = compile(&src, &z3, exe, release, false, None);
        assert!(!out.status.success(), "release={release}");
        assert!(!exe.exists(), "output binary must not be published");
        let combined = format!("{}\n{}", stdout_text(&out), stderr_text(&out));
        assert!(combined.contains("counterexample"), "{combined}");
    }

    let buggy = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/bugs/binary_search_oob.ax");
    let exe = temp.file("buggy_release.exe");
    let out = compile(&buggy, &z3, &exe, true, false, None);
    assert!(!out.status.success());
    assert!(!exe.exists());
}

const SHORT_ARITH: &str = "\
type Small = Integer[-1000..1000]
type PosSmall = Integer[1..100]
entry proc short_arith(x: Small, y: PosSmall) -> Integer
    ensure true
{
    let a: Integer = x + y;
    let b: Integer = x - y;
    let c: Integer = a * y;
    let q: Integer = x / y;
    let r: Integer = x % y;
    let n: Integer = -x;
    let p: Bool = x < y;
    return c + q + r + n;
}
";

const SLICE_BOTH: &str = "\
entry proc slice_both(a: Array<Integer>, s: Text, lo: Integer, hi: Integer) -> Integer
    require 0 <= lo and lo <= hi and hi <= length(a)
    require hi <= length(s)
    ensure true
    reads a
{
    assert lo <= hi;
    let part: Slice<Integer> = slice(a, lo, hi);
    let t: Text = slice(s, lo, hi);
    if length(part) > 0 {
        return part[0] + length(t);
    }
    return length(t);
}
";

const CHECKED_ASSERT: &str = "\
type Small = Integer[-100..100]
entry proc checked(x: Small) -> Integer
    ensure true
{
    assert x + 1 > -1000;
    return x;
}
";

const BOUNDARY_DIV: &str = "\
type Bound = Integer[-4611686018427387904..4611686018427387903]
entry proc boundary_div(x: Bound, y: Integer) -> Integer
    require y != 0
    ensure true
{
    let q: Integer = x / y;
    let r: Integer = x % y;
    return q + r;
}
";

const WIDE_DIV: &str = "\
entry proc wide_div(x: Integer, y: Integer) -> Integer
    require y != 0
    ensure true
{
    let q: Integer = x / y;
    let r: Integer = x % y;
    return q + r;
}
";

#[test]
fn release_elides_proven_short_arithmetic_and_comparisons() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let src = temp.file("short_arith.ax");
    fs::write(&src, SHORT_ARITH).unwrap();
    let guard_exe = temp.file("short_arith_guard.exe");
    let release_exe = temp.file("short_arith_release.exe");
    let guard_dump = temp.file("clif_short_guard");
    let release_dump = temp.file("clif_short_release");

    let guard = compile(&src, &z3, &guard_exe, false, true, Some(&guard_dump));
    assert!(
        guard.status.success(),
        "{}\n{}",
        stdout_text(&guard),
        stderr_text(&guard)
    );
    let guard_json = stdout_text(&guard);
    assert_eq!(json_num(&guard_json, "guards_total"), 10);
    assert_eq!(json_num(&guard_json, "guards_elided"), 0);
    assert_eq!(json_num(&guard_json, "ShortAdd"), 0);
    assert_eq!(json_num(&guard_json, "ShortDiv"), 0);
    let guard_digest = json_field(&guard_json, "proofs_digest").to_string();

    let release = compile(&src, &z3, &release_exe, true, true, Some(&release_dump));
    assert!(
        release.status.success(),
        "{}\n{}",
        stdout_text(&release),
        stderr_text(&release)
    );
    let release_json = stdout_text(&release);
    assert_eq!(json_field(&release_json, "mode"), "release");
    assert_eq!(json_num(&release_json, "guards_total"), 10);
    assert_eq!(json_num(&release_json, "guards_elided"), 10);
    assert_eq!(json_num(&release_json, "ShortAdd"), 4);
    assert_eq!(json_num(&release_json, "ShortSub"), 1);
    assert_eq!(json_num(&release_json, "ShortMul"), 1);
    assert_eq!(json_num(&release_json, "ShortDiv"), 1);
    assert_eq!(json_num(&release_json, "ShortRem"), 1);
    assert_eq!(json_num(&release_json, "ShortNeg"), 1);
    assert_eq!(json_num(&release_json, "ShortCmp"), 1);
    assert_eq!(json_field(&release_json, "proofs_digest"), guard_digest);

    let guard_clif = fs::read_to_string(guard_dump.join("short_arith.clif")).unwrap();
    let release_clif = fs::read_to_string(release_dump.join("short_arith.clif")).unwrap();
    let guard_calls = guard_clif.matches("call fn").count();
    let release_calls = release_clif.matches("call fn").count();
    assert!(
        guard_calls > release_calls,
        "{guard_clif}\n---\n{release_clif}"
    );
    assert_eq!(
        release_calls, 1,
        "only return_escape remains: {release_clif}"
    );
    assert!(release_clif.contains("sdiv"), "{release_clif}");
    assert!(release_clif.contains("srem"), "{release_clif}");
    assert!(release_clif.contains("imul"), "{release_clif}");
    assert!(release_clif.contains("ineg"), "{release_clif}");
    assert!(release_clif.contains("icmp"), "{release_clif}");
    assert!(!guard_clif.contains("sdiv"), "{guard_clif}");
    assert!(!guard_clif.contains("srem"), "{guard_clif}");
    assert!(!guard_clif.contains("imul"), "{guard_clif}");
    assert!(!guard_clif.contains("ineg"), "{guard_clif}");

    for (args, expected) in [
        (&["7", "2"][..], "15"),
        (&["-7", "2"][..], "-7"),
        (&["-1000", "1"][..], "-999"),
        (&["1000", "100"][..], "109010"),
        (&["0", "50"][..], "2500"),
    ] {
        let out = assert_same_run(&guard_exe, &release_exe, args, "", "short_arith");
        assert!(out.status.success(), "{args:?}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{args:?}");
    }
    let zero_divisor = assert_same_run(
        &guard_exe,
        &release_exe,
        &["7", "0"],
        "",
        "zero divisor precondition",
    );
    assert_eq!(zero_divisor.status.code(), Some(2));
}

#[test]
fn release_elides_proven_slices_and_assertions() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let src = temp.file("slice_both.ax");
    fs::write(&src, SLICE_BOTH).unwrap();
    let guard_exe = temp.file("slice_guard.exe");
    let release_exe = temp.file("slice_release.exe");
    let guard = compile(&src, &z3, &guard_exe, false, true, None);
    assert!(guard.status.success(), "{}", stderr_text(&guard));
    let guard_json = stdout_text(&guard);
    assert_eq!(json_num(&guard_json, "guards_elided"), 0);
    assert_eq!(json_num(&guard_json, "SliceRange"), 0);
    assert_eq!(json_num(&guard_json, "AssertTrue"), 0);
    let release = compile(&src, &z3, &release_exe, true, true, None);
    assert!(release.status.success(), "{}", stderr_text(&release));
    let release_json = stdout_text(&release);
    assert_eq!(json_num(&release_json, "guards_total"), 11);
    assert_eq!(json_num(&release_json, "guards_elided"), 4);
    assert_eq!(json_num(&release_json, "SliceRange"), 2);
    assert_eq!(json_num(&release_json, "AssertTrue"), 1);
    assert_eq!(json_num(&release_json, "BoundsRead"), 1);
    assert_eq!(
        json_field(&release_json, "proofs_digest"),
        json_field(&guard_json, "proofs_digest")
    );

    for (args, expected) in [
        (&["[10,20,30,40]", "abcdef", "1", "3"][..], "22"),
        (&["[10,20]", "abcdef", "2", "2"][..], "0"),
        (&["[5]", "x", "0", "1"][..], "6"),
    ] {
        let out = assert_same_run(&guard_exe, &release_exe, args, "", "slice_both");
        assert!(out.status.success(), "{args:?}: {}", stderr_text(&out));
        assert_eq!(stdout_text(&out), expected, "{args:?}");
    }
    let invalid = assert_same_run(
        &guard_exe,
        &release_exe,
        &["[1,2]", "abc", "-1", "1"],
        "",
        "slice precondition",
    );
    assert_eq!(invalid.status.code(), Some(3));

    let assert_src = temp.file("checked.ax");
    fs::write(&assert_src, CHECKED_ASSERT).unwrap();
    let assert_guard = temp.file("assert_guard.exe");
    let assert_release = temp.file("assert_release.exe");
    let guard_dump = temp.file("clif_assert_guard");
    let release_dump = temp.file("clif_assert_release");
    let g = compile(
        &assert_src,
        &z3,
        &assert_guard,
        false,
        true,
        Some(&guard_dump),
    );
    assert!(g.status.success(), "{}", stderr_text(&g));
    let g_json = stdout_text(&g);
    assert_eq!(json_num(&g_json, "guards_total"), 4);
    assert_eq!(json_num(&g_json, "guards_elided"), 0);
    let r = compile(
        &assert_src,
        &z3,
        &assert_release,
        true,
        true,
        Some(&release_dump),
    );
    assert!(r.status.success(), "{}", stderr_text(&r));
    let r_json = stdout_text(&r);
    assert_eq!(json_num(&r_json, "guards_total"), 4);
    assert_eq!(json_num(&r_json, "guards_elided"), 4);
    assert_eq!(json_num(&r_json, "AssertTrue"), 1);
    assert_eq!(json_num(&r_json, "ShortAdd"), 1);
    assert_eq!(json_num(&r_json, "ShortCmp"), 1);
    assert_eq!(json_num(&r_json, "ShortNeg"), 1);
    let guard_clif = fs::read_to_string(guard_dump.join("checked.clif")).unwrap();
    let release_clif = fs::read_to_string(release_dump.join("checked.clif")).unwrap();
    assert!(guard_clif.matches("call fn").count() > release_clif.matches("call fn").count());
    assert_eq!(release_clif.matches("call fn").count(), 1, "{release_clif}");
    assert!(guard_clif.contains("brif"), "{guard_clif}");
    assert!(!release_clif.contains("brif"), "{release_clif}");
    let out = assert_same_run(&assert_guard, &assert_release, &["5"], "", "checked");
    assert!(out.status.success());
    assert_eq!(stdout_text(&out), "5");
}

#[test]
fn release_keeps_guards_for_boundary_and_long_arithmetic() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    for (name, source, function, cases) in [
        (
            "boundary",
            BOUNDARY_DIV,
            "boundary_div",
            vec![
                vec!["-4611686018427387904", "-1"],
                vec!["4611686018427387903", "2"],
                vec!["-4611686018427387904", "3"],
                vec!["-17", "-5"],
            ],
        ),
        (
            "wide",
            WIDE_DIV,
            "wide_div",
            vec![
                vec!["10000000000000000000000000000000000000000", "7"],
                vec!["-10000000000000000000000000000000000000000", "-13"],
                vec!["4611686018427387904", "3"],
                vec!["-4611686018427387904", "-1"],
            ],
        ),
    ] {
        let src = temp.file(&format!("{name}.ax"));
        fs::write(&src, source).unwrap();
        let guard = temp.file(&format!("{name}_guard.exe"));
        let release = temp.file(&format!("{name}_release.exe"));
        let dump = temp.file(&format!("clif_{name}"));
        let g = compile(&src, &z3, &guard, false, true, Some(&dump));
        assert!(g.status.success(), "{name}: {}", stderr_text(&g));
        let r = compile(&src, &z3, &release, true, true, Some(&dump));
        assert!(r.status.success(), "{name}: {}", stderr_text(&r));
        let r_json = stdout_text(&r);
        assert_eq!(json_num(&r_json, "guards_elided"), 0, "{name}");
        assert_eq!(json_num(&r_json, "ShortDiv"), 0, "{name}");
        assert_eq!(json_num(&r_json, "ShortRem"), 0, "{name}");
        assert_eq!(
            json_field(&r_json, "proofs_digest"),
            json_field(&stdout_text(&g), "proofs_digest"),
            "{name}"
        );
        let clif = fs::read_to_string(dump.join(format!("{function}.clif"))).unwrap();
        assert!(!clif.contains("sdiv"), "{name}: {clif}");
        assert!(!clif.contains("srem"), "{name}: {clif}");
        for args in cases {
            let out = assert_same_run(&guard, &release, &args, "", name);
            assert!(
                out.status.success(),
                "{name} {args:?}: {}",
                stderr_text(&out)
            );
            assert!(!stdout_text(&out).is_empty());
        }
    }
}

#[test]
fn unproven_assertion_and_division_are_rejected_in_both_modes() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let programs = [
        (
            "bad_assert",
            "\
entry proc bad_assert(x: Integer) -> Integer
    ensure true
{
    assert x > 0;
    return x;
}
",
        ),
        (
            "bad_div",
            "\
entry proc bad_div(x: Integer) -> Integer
    ensure true
{
    return 100 / (x - x);
}
",
        ),
    ];
    for (name, source) in programs {
        let src = temp.file(&format!("{name}.ax"));
        fs::write(&src, source).unwrap();
        for release in [false, true] {
            let exe = temp.file(&format!("{name}_{release}.exe"));
            let out = compile(&src, &z3, &exe, release, false, None);
            assert!(!out.status.success(), "{name} release={release}");
            assert!(!exe.exists(), "{name} release={release}");
            let combined = format!("{}\n{}", stdout_text(&out), stderr_text(&out));
            assert!(combined.contains("counterexample"), "{combined}");
        }
    }
}
