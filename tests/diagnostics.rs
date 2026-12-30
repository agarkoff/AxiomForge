use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Clone, Debug, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

impl Json {
    fn obj(&self) -> &BTreeMap<String, Json> {
        match self {
            Json::Obj(map) => map,
            _ => panic!("expected object, got {self:?}"),
        }
    }
    fn arr(&self) -> &[Json] {
        match self {
            Json::Arr(items) => items,
            _ => panic!("expected array, got {self:?}"),
        }
    }
    fn str(&self) -> &str {
        match self {
            Json::Str(value) => value,
            _ => panic!("expected string, got {self:?}"),
        }
    }
    fn num(&self) -> &str {
        match self {
            Json::Num(value) => value,
            _ => panic!("expected number, got {self:?}"),
        }
    }
    fn get(&self, key: &str) -> &Json {
        self.obj()
            .get(key)
            .unwrap_or_else(|| panic!("missing key {key} in {self:?}"))
    }
    fn is_null(&self) -> bool {
        matches!(self, Json::Null)
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn parse(text: &'a str) -> Json {
        let mut parser = Self {
            bytes: text.as_bytes(),
            pos: 0,
        };
        let value = parser.value();
        parser.ws();
        assert_eq!(parser.pos, parser.bytes.len(), "trailing data in JSON");
        value
    }
    fn ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }
    fn expect(&mut self, ch: u8) {
        self.ws();
        assert_eq!(self.bytes.get(self.pos), Some(&ch), "at {}", self.pos);
        self.pos += 1;
    }
    fn value(&mut self) -> Json {
        self.ws();
        match self.bytes.get(self.pos).copied() {
            Some(b'{') => {
                self.pos += 1;
                let mut map = BTreeMap::new();
                self.ws();
                if self.bytes.get(self.pos) == Some(&b'}') {
                    self.pos += 1;
                    return Json::Obj(map);
                }
                loop {
                    self.ws();
                    let key = self.string();
                    self.expect(b':');
                    let value = self.value();
                    assert!(map.insert(key.clone(), value).is_none(), "duplicate {key}");
                    self.ws();
                    match self.bytes.get(self.pos) {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            break;
                        }
                        _ => panic!("bad object at {}", self.pos),
                    }
                }
                Json::Obj(map)
            }
            Some(b'[') => {
                self.pos += 1;
                let mut items = vec![];
                self.ws();
                if self.bytes.get(self.pos) == Some(&b']') {
                    self.pos += 1;
                    return Json::Arr(items);
                }
                loop {
                    items.push(self.value());
                    self.ws();
                    match self.bytes.get(self.pos) {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            break;
                        }
                        _ => panic!("bad array at {}", self.pos),
                    }
                }
                Json::Arr(items)
            }
            Some(b'"') => Json::Str(self.string()),
            Some(b't') => {
                assert!(self.bytes[self.pos..].starts_with(b"true"));
                self.pos += 4;
                Json::Bool(true)
            }
            Some(b'f') => {
                assert!(self.bytes[self.pos..].starts_with(b"false"));
                self.pos += 5;
                Json::Bool(false)
            }
            Some(b'n') => {
                assert!(self.bytes[self.pos..].starts_with(b"null"));
                self.pos += 4;
                Json::Null
            }
            Some(b'-' | b'0'..=b'9') => {
                let start = self.pos;
                while self.pos < self.bytes.len()
                    && (self.bytes[self.pos].is_ascii_digit()
                        || matches!(self.bytes[self.pos], b'-' | b'.' | b'e' | b'E' | b'+'))
                {
                    self.pos += 1;
                }
                Json::Num(
                    std::str::from_utf8(&self.bytes[start..self.pos])
                        .unwrap()
                        .to_string(),
                )
            }
            other => panic!("bad JSON value {other:?} at {}", self.pos),
        }
    }
    fn string(&mut self) -> String {
        self.expect(b'"');
        let mut out = String::new();
        while let Some(&byte) = self.bytes.get(self.pos) {
            self.pos += 1;
            match byte {
                b'"' => return out,
                b'\\' => {
                    let esc = *self.bytes.get(self.pos).expect("escape");
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'u' => {
                            let code = u32::from_str_radix(
                                std::str::from_utf8(&self.bytes[self.pos..self.pos + 4]).unwrap(),
                                16,
                            )
                            .unwrap();
                            self.pos += 4;
                            out.push(char::from_u32(code).unwrap());
                        }
                        other => panic!("bad escape {other}"),
                    }
                }
                b if b < 0x20 => panic!("raw control character in JSON string"),
                _ => {
                    // The formatter emits UTF-8; decode the character from the byte slice.
                    let text = std::str::from_utf8(&self.bytes[self.pos - 1..]).unwrap();
                    let ch = text.chars().next().unwrap();
                    self.pos += ch.len_utf8() - 1;
                    out.push(ch);
                }
            }
        }
        panic!("unterminated string");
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

struct Temp {
    dir: PathBuf,
}
impl Temp {
    fn new(name: &str) -> Self {
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "axiom-diagnostics-{name}-{}-{stamp}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).unwrap();
        Self { dir }
    }
    fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.dir.join(name);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, source).unwrap();
        path
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn cli(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args(args)
        .output()
        .unwrap()
}

fn stdout(out: &std::process::Output) -> String {
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn doc(out: &std::process::Output) -> Json {
    let text = stdout(out);
    assert!(text.starts_with('{') && text.ends_with('}'), "{text}");
    let value = Parser::parse(&text);
    assert_eq!(value.get("schema").str(), "axiom.diagnostics.v1");
    value
}

fn assert_position(diag: &Json, source: &str) {
    let span = diag.get("span");
    assert!(!span.is_null(), "span is required: {diag:?}");
    let start = span.get("start");
    let end = span.get("end");
    let line = start.get("line").num().parse::<u32>().unwrap();
    let column = start.get("column").num().parse::<u32>().unwrap();
    let byte = start.get("byte").num().parse::<usize>().unwrap();
    let end_line = end.get("line").num().parse::<u32>().unwrap();
    let end_column = end.get("column").num().parse::<u32>().unwrap();
    let end_byte = end.get("byte").num().parse::<usize>().unwrap();
    assert!(line >= 1 && column >= 1, "{diag:?}");
    assert!(end_line >= line && end_byte >= byte, "{diag:?}");
    assert!(end_column >= 1, "{diag:?}");
    assert!(
        byte <= source.len(),
        "byte {byte} beyond source {}",
        source.len()
    );
    assert!(end_byte <= source.len(), "{diag:?}");
    assert!(!diag.get("file").str().is_empty());
    assert!(!diag.get("module").str().is_empty());
}

fn assert_schema(diag: &Json) {
    for key in [
        "code",
        "kind",
        "severity",
        "message",
        "file",
        "module",
        "span",
        "symbol",
        "obligation",
        "counterexample",
        "context",
    ] {
        diag.get(key);
    }
    let code = diag.get("code").str();
    assert!(
        code.len() == 6 && code.starts_with("AX") && code[2..].chars().all(|c| c.is_ascii_digit()),
        "bad code {code}"
    );
    assert_eq!(diag.get("severity").str(), "error");
    assert!(!diag.get("message").str().is_empty());
    diag.get("context").arr();
}

#[test]
fn parse_error_json_is_single_deterministic_document() {
    let temp = Temp::new("parse");
    let source = "entry fn f() -> Integer\n    ensure result == 1\n    body 1 +\n";
    let path = temp.write("bad.ax", source);
    let p = path.to_str().unwrap();
    let Some(z3) = z3() else { return };
    let out = cli(&["check", p, "--z3", &z3, "--format=json"]);
    assert!(!out.status.success());
    assert!(doc(&out).get("status").str() == "rejected");
    assert!(
        out.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let first = stdout(&out);
    let value = doc(&out);
    let diagnostics = value.get("diagnostics").arr();
    assert_eq!(diagnostics.len(), 1);
    let diag = &diagnostics[0];
    assert_schema(diag);
    assert_pos_parse(diag, source);
    assert_eq!(diag.get("code").str(), "AX1001");
    assert_eq!(diag.get("kind").str(), "Syntax");
    assert_eq!(diag.get("file").str(), p);
    assert_eq!(diag.get("module").str(), "bad");
    assert!(diag.get("message").str().contains("unexpected EOF"));
    let again = cli(&["check", p, "--z3", &z3, "--format=json"]);
    assert_eq!(first, stdout(&again));

    let text = cli(&["check", p, "--z3", &z3]);
    assert!(!text.status.success());
    assert!(text.stdout.is_empty());
    let error = String::from_utf8_lossy(&text.stderr);
    assert!(error.contains("token 15: unexpected EOF"), "{error}");
    assert!(!error.contains("axiom.diagnostics.v1"), "{error}");
    let explicit = cli(&["check", p, "--z3", &z3, "--format=text"]);
    assert_eq!(text.stderr, explicit.stderr);
    assert_eq!(text.stdout, explicit.stdout);
    assert_eq!(text.status.code(), explicit.status.code());
}

fn assert_pos_parse(diag: &Json, source: &str) {
    assert_schema(diag);
    assert_position(diag, source);
}

#[test]
fn eof_after_line_comment_points_to_the_end_of_source() {
    let Some(z3) = z3() else { return };
    let temp = Temp::new("comment-eof");
    let source =
        "entry fn f() -> Integer\n    ensure result == 1\n    body 1 +\n// trailing comment";
    let path = temp.write("comment.ax", source);
    let p = path.to_str().unwrap();
    let out = cli(&["check", p, "--z3", &z3, "--format=json"]);
    assert!(!out.status.success());
    let value = doc(&out);
    let diag = &value.get("diagnostics").arr()[0];
    assert_schema(diag);
    assert_position(diag, source);
    let span = diag.get("span");
    assert_eq!(
        span.get("start").get("byte").num(),
        source.len().to_string()
    );
    assert_eq!(span.get("end").get("byte").num(), source.len().to_string());
}

#[test]
fn type_error_json_has_type_code_symbol_and_span() {
    let temp = Temp::new("type");
    let source = "entry fn f() -> Integer\n    ensure result == 1\n    body true\n";
    let path = temp.write("type_err.ax", source);
    let p = path.to_str().unwrap();
    let Some(z3) = z3() else { return };
    let out = cli(&["check", p, "--z3", &z3, "--format=json"]);
    assert!(!out.status.success());
    let value = doc(&out);
    let diag = &value.get("diagnostics").arr()[0];
    assert_schema(diag);
    assert_position(diag, source);
    assert_eq!(diag.get("code").str(), "AX2001");
    assert_eq!(diag.get("kind").str(), "Type");
    assert_eq!(diag.get("symbol").str(), "f");
    assert_eq!(diag.get("file").str(), p);
    assert!(diag.get("message").str().contains("body type mismatch"));
}

#[test]
fn module_error_json_has_import_span_and_module_file() {
    let temp = Temp::new("module");
    let main_source =
        "import nope\n\nentry fn main() -> Integer\n    ensure result == 0\n    body 0\n";
    let path = temp.write("main.ax", main_source);
    let p = path.to_str().unwrap();
    let Some(z3) = z3() else { return };
    let out = cli(&["check", p, "--z3", &z3, "--format=json"]);
    assert!(!out.status.success());
    let value = doc(&out);
    let diag = &value.get("diagnostics").arr()[0];
    assert_schema(diag);
    assert_position(diag, main_source);
    assert_eq!(diag.get("code").str(), "AX3001");
    assert_eq!(diag.get("kind").str(), "Module");
    assert_eq!(diag.get("file").str(), p);
    assert_eq!(diag.get("module").str(), "main");
    let span = diag.get("span");
    assert_eq!(span.get("start").get("line").num(), "1");
    assert_eq!(span.get("start").get("byte").num(), "0");
    assert!(diag.get("message").str().contains("cannot import 'nope'"));
}

#[test]
fn refuted_contract_json_preserves_obligation_and_counterexample() {
    let Some(z3) = z3() else { return };
    let temp = Temp::new("refuted");
    let source = "\
fn f(x: Integer) -> Integer
    ensure result > 0
    body x

entry fn main() -> Integer
    ensure result == f(1)
    body f(1)
";
    let path = temp.write("refuted.ax", source);
    let p = path.to_str().unwrap();
    let out = cli(&["check", p, "--z3", &z3, "--format=json"]);
    assert!(!out.status.success());
    let value = doc(&out);
    let diag = &value.get("diagnostics").arr()[0];
    assert_schema(diag);
    assert_position(diag, source);
    assert_eq!(diag.get("code").str(), "AX4101");
    assert_eq!(diag.get("kind").str(), "Refuted");
    assert_eq!(diag.get("obligation").str(), "Postcondition");
    assert_eq!(diag.get("symbol").str(), "f");
    assert_eq!(diag.get("file").str(), p);
    let span = diag.get("span");
    assert_eq!(span.get("start").get("line").num(), "2");
    assert!(diag.get("counterexample").get("inputs").obj().is_empty());
    assert!(diag.get("counterexample").get("outputs").obj().is_empty());
    assert!(diag.get("context").arr().iter().any(|c| c.str() == "f"));
    assert!(!diag.get("counterexample").is_null());
}

#[test]
fn budget_json_reports_budget_kind_and_span() {
    let Some(z3) = z3() else { return };
    let source = "\
entry fn f() -> Integer
    ensure result == 1
    body 1
";
    let temp = Temp::new("budget");
    let path = temp.write("budget.ax", source);
    let p = path.to_str().unwrap();
    let out = cli(&[
        "check",
        p,
        "--z3",
        &z3,
        "--format=json",
        "--stats",
        "--steps",
        "1",
    ]);
    assert!(!out.status.success());
    let value = doc(&out);
    let diag = &value.get("diagnostics").arr()[0];
    assert_schema(diag);
    assert_position(diag, source);
    assert_eq!(diag.get("code").str(), "AX4103");
    assert_eq!(diag.get("kind").str(), "Budget");
    assert!(diag.get("message").str().contains("BUDGET_EXHAUSTED"));
    let budget = value.get("budget");
    for key in [
        "elapsed_ms",
        "candidates",
        "steps",
        "nodes",
        "calls",
        "phase",
    ] {
        budget.get(key);
    }
    assert!(!budget.get("phase").str().is_empty());
}

#[test]
fn success_and_not_applicable_json_and_stats() {
    let Some(z3) = z3() else { return };
    let ok = cli(&["check", "examples/max.ax", "--z3", &z3, "--format=json"]);
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let value = doc(&ok);
    assert_eq!(value.get("status").str(), "ok");
    assert!(value.get("diagnostics").arr().is_empty());
    assert!(value.obj().get("budget").is_none());

    let with_stats = cli(&[
        "check",
        "examples/max.ax",
        "--z3",
        &z3,
        "--format=json",
        "--stats",
    ]);
    assert!(with_stats.status.success());
    let value = doc(&with_stats);
    assert_eq!(value.get("status").str(), "ok");
    assert!(
        value
            .get("budget")
            .get("elapsed_ms")
            .num()
            .parse::<u64>()
            .is_ok()
    );

    let no_solver = cli(&["check", "examples/max.ax", "--format=json"]);
    assert!(!no_solver.status.success());
    let value = doc(&no_solver);
    let diag = &value.get("diagnostics").arr()[0];
    assert_schema(diag);
    assert_eq!(diag.get("code").str(), "AX4104");
    assert_eq!(diag.get("kind").str(), "NotApplicable");
    let source = fs::read_to_string("examples/max.ax").unwrap();
    assert_position(diag, &source);
}
