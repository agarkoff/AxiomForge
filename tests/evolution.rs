//! Tests for evolution tooling slice F1: `axiom fmt`.
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);

impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-evolution-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn file(&self, name: &str) -> PathBuf {
        let path = self.0.join(name);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        path
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args(args)
        .output()
        .unwrap()
}

fn cli_in(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_axiom"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}

fn stdout_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).to_string()
}

fn stderr_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).to_string()
}

fn code(out: &Output) -> i32 {
    out.status.code().unwrap_or(-1)
}

fn collect_ax(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_ax(&path, out);
        } else if path.extension().and_then(|x| x.to_str()) == Some("ax") {
            out.push(path);
        }
    }
}

fn json_valid(text: &str) -> bool {
    let bytes = text.trim().as_bytes();
    let mut pos = 0usize;
    fn ws(b: &[u8], pos: &mut usize) {
        while *pos < b.len() && matches!(b[*pos], b' ' | b'\n' | b'\r' | b'\t') {
            *pos += 1;
        }
    }
    fn string(b: &[u8], pos: &mut usize) -> bool {
        if b.get(*pos) != Some(&b'"') {
            return false;
        }
        *pos += 1;
        while *pos < b.len() {
            match b[*pos] {
                b'"' => {
                    *pos += 1;
                    return true;
                }
                b'\\' => {
                    *pos += 1;
                    if *pos >= b.len() {
                        return false;
                    }
                    if b[*pos] == b'u' {
                        if *pos + 4 >= b.len() {
                            return false;
                        }
                        *pos += 5;
                    } else {
                        *pos += 1;
                    }
                }
                c if c < 0x20 => return false,
                _ => *pos += 1,
            }
        }
        false
    }
    fn value(b: &[u8], pos: &mut usize, depth: usize) -> bool {
        if depth > 128 {
            return false;
        }
        ws(b, pos);
        let Some(&c) = b.get(*pos) else {
            return false;
        };
        match c {
            b'"' => string(b, pos),
            b'{' => {
                *pos += 1;
                ws(b, pos);
                if b.get(*pos) == Some(&b'}') {
                    *pos += 1;
                    return true;
                }
                loop {
                    ws(b, pos);
                    if !string(b, pos) {
                        return false;
                    }
                    ws(b, pos);
                    if b.get(*pos) != Some(&b':') {
                        return false;
                    }
                    *pos += 1;
                    if !value(b, pos, depth + 1) {
                        return false;
                    }
                    ws(b, pos);
                    match b.get(*pos) {
                        Some(b',') => *pos += 1,
                        Some(b'}') => {
                            *pos += 1;
                            return true;
                        }
                        _ => return false,
                    }
                }
            }
            b'[' => {
                *pos += 1;
                ws(b, pos);
                if b.get(*pos) == Some(&b']') {
                    *pos += 1;
                    return true;
                }
                loop {
                    if !value(b, pos, depth + 1) {
                        return false;
                    }
                    ws(b, pos);
                    match b.get(*pos) {
                        Some(b',') => *pos += 1,
                        Some(b']') => {
                            *pos += 1;
                            return true;
                        }
                        _ => return false,
                    }
                }
            }
            b't' if b[*pos..].starts_with(b"true") => {
                *pos += 4;
                true
            }
            b'f' if b[*pos..].starts_with(b"false") => {
                *pos += 5;
                true
            }
            b'n' if b[*pos..].starts_with(b"null") => {
                *pos += 4;
                true
            }
            b'-' | b'0'..=b'9' => {
                *pos += 1;
                while *pos < b.len()
                    && matches!(b[*pos], b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-')
                {
                    *pos += 1;
                }
                true
            }
            _ => false,
        }
    }
    if !value(bytes, &mut pos, 0) {
        return false;
    }
    ws(bytes, &mut pos);
    pos == bytes.len()
}

fn comment_lines(source: &str) -> Vec<String> {
    source
        .lines()
        .filter_map(|line| {
            let idx = line.find("//")?;
            Some(line[idx..].trim().to_string())
        })
        .collect()
}

fn keyword_count(source: &str, word: &str) -> usize {
    source
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|token| *token == word)
        .count()
}

#[test]
fn fmt_formats_examples_and_reference_modules_idempotently() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    for dir in ["examples", "prototype/deposits", "bench"] {
        collect_ax(&root.join(dir), &mut files);
    }
    assert!(
        files.len() >= 20,
        "expected reference modules, got {}",
        files.len()
    );
    let temp = Temp::new();
    for (index, path) in files.iter().enumerate() {
        let original = fs::read_to_string(path).unwrap();
        let copy = temp.file(&format!("m{index}.ax"));
        fs::write(&copy, &original).unwrap();
        let copy_str = copy.to_str().unwrap();

        let first = cli(&["fmt", copy_str]);
        assert_eq!(
            code(&first),
            0,
            "fmt failed for {}: {} {}",
            path.display(),
            stdout_text(&first),
            stderr_text(&first)
        );
        let formatted = fs::read_to_string(&copy).unwrap();
        assert!(
            formatted.ends_with('\n'),
            "formatted {} must end with a newline",
            path.display()
        );
        assert_eq!(
            comment_lines(&original),
            comment_lines(&formatted),
            "comments changed for {}",
            path.display()
        );
        for keyword in ["require", "ensure", "invariant", "decreases"] {
            assert_eq!(
                keyword_count(&original, keyword),
                keyword_count(&formatted, keyword),
                "contract keyword {keyword} changed for {}",
                path.display()
            );
        }

        let check = cli(&["fmt", copy_str, "--check"]);
        assert_eq!(
            code(&check),
            0,
            "formatted {} is not stable: {} {}",
            path.display(),
            stdout_text(&check),
            stderr_text(&check)
        );

        let second = cli(&["fmt", copy_str]);
        assert_eq!(code(&second), 0);
        assert_eq!(
            formatted,
            fs::read_to_string(&copy).unwrap(),
            "fmt is not idempotent for {}",
            path.display()
        );
    }
}

#[test]
fn fmt_check_reports_differences_without_writing() {
    let temp = Temp::new();
    let path = temp.file("messy.ax");
    let source = "fn  add( a:Integer,b:Integer)->Integer\n  ensure result==a+b\n  body a+b\n";
    fs::write(&path, source).unwrap();
    let p = path.to_str().unwrap();

    let check = cli(&["fmt", p, "--check"]);
    assert_eq!(code(&check), 1, "{}", stderr_text(&check));
    assert!(stdout_text(&check).contains("messy.ax"));
    assert_eq!(fs::read_to_string(&path).unwrap(), source);

    let json = cli(&["fmt", p, "--check", "--format=json"]);
    assert_eq!(code(&json), 1);
    let text = stdout_text(&json);
    assert!(json_valid(&text), "{text}");
    assert!(text.contains("\"schema\":\"axiom.diagnostics.v1\""));
    assert!(text.contains("\"status\":\"unformatted\""));
    assert!(text.contains("\"changed_files\":["));
    assert!(text.contains("messy.ax"));
    assert!(text.contains("\"diff\":\"--- "));
    assert!(text.contains("@@"));
    assert_eq!(fs::read_to_string(&path).unwrap(), source);

    let formatted = cli(&["fmt", p]);
    assert_eq!(code(&formatted), 0, "{}", stderr_text(&formatted));
    assert!(stdout_text(&formatted).contains("messy.ax"));
    let after = fs::read_to_string(&path).unwrap();
    assert_ne!(after, source);
    assert_eq!(
        after,
        "fn add(a: Integer, b: Integer) -> Integer\n    ensure result == a + b\n    body a + b\n"
    );

    let clean = cli(&["fmt", p, "--check"]);
    assert_eq!(code(&clean), 0);
    assert!(stdout_text(&clean).trim().is_empty());

    let clean_json = cli(&["fmt", p, "--check", "--format=json"]);
    assert_eq!(code(&clean_json), 0);
    let text = stdout_text(&clean_json);
    assert!(json_valid(&text), "{text}");
    assert!(text.contains("\"status\":\"ok\""));
    assert!(text.contains("\"changed_files\":[]"));
    assert!(text.contains("\"diff\":\"\""));

    let again = cli(&["fmt", p]);
    assert_eq!(code(&again), 0);
    assert!(stdout_text(&again).trim().is_empty());
    assert_eq!(fs::read_to_string(&path).unwrap(), after);
}

#[test]
fn fmt_parse_error_is_atomic_and_exits_2() {
    let temp = Temp::new();
    let good = temp.file("good.ax");
    let bad = temp.file("bad.ax");
    let good_source = "fn ok( x:Integer)->Integer\n ensure result==x\n body x\n";
    let bad_source = "fn broken(\n";
    fs::write(&good, good_source).unwrap();
    fs::write(&bad, bad_source).unwrap();

    let dir = temp.0.to_str().unwrap();
    let out = cli(&["fmt", dir]);
    assert_eq!(code(&out), 2, "{}", stdout_text(&out));
    assert!(!stderr_text(&out).is_empty());
    assert_eq!(fs::read_to_string(&good).unwrap(), good_source);
    assert_eq!(fs::read_to_string(&bad).unwrap(), bad_source);

    let json = cli(&["fmt", dir, "--format=json"]);
    assert_eq!(code(&json), 2);
    let text = stdout_text(&json);
    assert!(json_valid(&text), "{text}");
    assert!(text.contains("\"schema\":\"axiom.diagnostics.v1\""));
    assert!(text.contains("\"status\":\"rejected\""));
    assert!(text.contains("\"diagnostics\":[{"));
    assert_eq!(fs::read_to_string(&good).unwrap(), good_source);

    let unknown = cli(&["fmt", "--bogus"]);
    assert_eq!(code(&unknown), 2);
    let missing = cli(&["fmt", "definitely-missing-file.ax", "--check"]);
    assert_eq!(code(&missing), 2);
}

#[test]
fn fmt_walks_directories_deterministically_and_skips_build_dirs() {
    let temp = Temp::new();
    let root = temp.file("root");
    let z = root.join("z.ax");
    let sub = root.join("sub").join("a.ax");
    let target = root.join("target").join("bad.ax");
    let build = root.join("build").join("bad.ax");
    let ignored = root.join("notes.txt");
    fs::create_dir_all(root.join("sub")).unwrap();
    fs::create_dir_all(root.join("target")).unwrap();
    fs::create_dir_all(root.join("build")).unwrap();
    let messy = "fn f(x:Integer)->Integer\n ensure result==x\n body x\n";
    fs::write(&z, messy).unwrap();
    fs::write(&sub, messy).unwrap();
    fs::write(&target, "not axiom syntax !!!").unwrap();
    fs::write(&build, "not axiom syntax !!!").unwrap();
    fs::write(&ignored, "hello").unwrap();

    let check = cli(&["fmt", root.to_str().unwrap(), "--check", "--format=json"]);
    assert_eq!(code(&check), 1);
    let text = stdout_text(&check);
    assert!(json_valid(&text), "{text}");
    assert!(text.contains("sub/a.ax"), "{text}");
    assert!(text.contains("z.ax"), "{text}");
    assert!(!text.contains("target/"), "{text}");
    assert!(!text.contains("build/"), "{text}");
    assert!(!text.contains("notes.txt"), "{text}");
    let sub_pos = text.find("sub/a.ax").unwrap();
    let z_pos = text.find("z.ax").unwrap();
    assert!(sub_pos < z_pos, "files must be sorted: {text}");

    let write = cli(&["fmt", root.to_str().unwrap()]);
    assert_eq!(code(&write), 0, "{}", stderr_text(&write));
    assert_eq!(fs::read_to_string(&target).unwrap(), "not axiom syntax !!!");
    assert_eq!(fs::read_to_string(&build).unwrap(), "not axiom syntax !!!");
    assert_eq!(fs::read_to_string(&ignored).unwrap(), "hello");
    let clean = cli(&["fmt", root.to_str().unwrap(), "--check"]);
    assert_eq!(code(&clean), 0, "{}", stdout_text(&clean));

    let cwd = temp.file("cwd");
    fs::create_dir_all(&cwd).unwrap();
    fs::write(cwd.join("one.ax"), messy).unwrap();
    let default = cli_in(&cwd, &["fmt", "--check"]);
    assert_eq!(code(&default), 1);
    assert!(stdout_text(&default).contains("one.ax"));

    let glob = cli(&[
        "fmt",
        &format!("{}/**/*.ax", root.to_str().unwrap()),
        "--check",
    ]);
    assert_eq!(code(&glob), 0);
}

#[test]
fn fmt_wraps_long_parameter_lists() {
    let temp = Temp::new();
    let path = temp.file("long.ax");
    let source = "fn long_function_name(alpha: Integer, beta: Integer, gamma: Integer, delta: Integer, epsilon: Integer, zeta: Integer) -> Integer\n    ensure result >= 0\n    body alpha\n";
    fs::write(&path, source).unwrap();
    let p = path.to_str().unwrap();
    let out = cli(&["fmt", p]);
    assert_eq!(code(&out), 0, "{}", stderr_text(&out));
    let formatted = fs::read_to_string(&path).unwrap();
    assert_eq!(
        formatted,
        "fn long_function_name(\n    alpha: Integer,\n    beta: Integer,\n    gamma: Integer,\n    delta: Integer,\n    epsilon: Integer,\n    zeta: Integer\n) -> Integer\n    ensure result >= 0\n    body alpha\n"
    );
    let check = cli(&["fmt", p, "--check"]);
    assert_eq!(code(&check), 0, "{}", stdout_text(&check));
    let again = cli(&["fmt", p]);
    assert_eq!(code(&again), 0);
    assert_eq!(formatted, fs::read_to_string(&path).unwrap());
}

#[test]
fn fmt_preserves_comments_and_handles_all_constructs() {
    let temp = Temp::new();
    let path = temp.file("constructs.ax");
    let source = r#"// leading module comment

import lib as l

type Small = Integer[0..10]
type Count = Integer[0..]

const LIMIT: Integer = 10;

record Pair {
    left: Integer, // trailing field comment
    right: Integer,
    invariant left >= 0,
    invariant right >= 0
}

enum Mode {
    Fast,
    Slow(Integer, Bool),
}

service Counter {
    handler: handle
    key: Integer
}

extern proc store_get(key: Text) -> Result<Text, Text>
    effects store

fn pick(x: Integer, ys: List<Integer>) -> Integer
    require x >= 0
    ensure result >= 0
    body if x in {0, 1} then
        x
    else
        match ys {
            // first branch comment
            _ => x + 1
        }

proc handle(state: Option<l.Pair>, ev: Mode) -> Integer
    ensure result >= 0
{
    let p: l.Pair = l.Pair { left: 1, right: 2 };
    var n: Integer := 0;
    while n < LIMIT
        invariant n >= 0
        decreases LIMIT - n
    {
        n := n + 1; // loop note
        if n > 5 {
            break;
        } else if n > 3 {
            continue;
        } else {
            assert n >= 0;
        }
    }
    let inline: Integer = match Some(n) { Some(v) => v, None => 0 };
    let updated: l.Pair = p { left: n };
    let q: l.Pair = l.Pair {
        left: updated.left,
        right: updated.right
    };
    let same: Bool = q == p;
    let f: Bool = forall i in 0..n + 1 :: i >= 0;
    return q.left + (if same and f then 1 else 0);
}

test "providers work" effects console, file {
    let fs: std.test.MemFs = std.test.MemFs.new();
    provide {
        console => con,
        file => fs
    } {
        call println("hi");
        assert fst_con();
    }
}
"#;
    // `con` and `fst_con()` are not resolved by fmt; only syntax matters.
    fs::write(&path, source).unwrap();
    let p = path.to_str().unwrap();
    let out = cli(&["fmt", p]);
    assert_eq!(code(&out), 0, "{} {}", stdout_text(&out), stderr_text(&out));
    let formatted = fs::read_to_string(&path).unwrap();
    assert_eq!(comment_lines(source), comment_lines(&formatted));
    for keyword in ["require", "ensure", "invariant", "decreases"] {
        assert_eq!(
            keyword_count(source, keyword),
            keyword_count(&formatted, keyword)
        );
    }
    assert!(formatted.contains("left: Integer, // trailing field comment"));
    assert!(formatted.contains("n := n + 1; // loop note"));
    assert!(formatted.contains("// first branch comment"));
    assert!(formatted.contains("n := n + 1;"));
    assert!(formatted.contains("ensure result >= 0"));
    assert!(formatted.contains("invariant n >= 0"));
    assert!(formatted.contains("decreases LIMIT - n"));
    assert!(formatted.contains("if x in {0, 1} then"));
    assert!(formatted.contains("let inline: Integer = match Some(n) { Some(v) => v, None => 0 };"));
    assert!(formatted.contains("service Counter {"));
    assert!(formatted.contains("handler: handle"));
    assert!(formatted.contains("key: Integer"));
    assert!(formatted.contains("extern proc store_get(key: Text) -> Result<Text, Text>"));

    let check = cli(&["fmt", p, "--check"]);
    assert_eq!(code(&check), 0, "{}", stdout_text(&check));
    let again = cli(&["fmt", p]);
    assert_eq!(code(&again), 0);
    assert_eq!(formatted, fs::read_to_string(&path).unwrap());
}
