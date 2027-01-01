use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);

impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-agent-ref-{}-{}",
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
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn stderr_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).trim().to_string()
}

fn assert_success(out: &Output, what: &str) {
    assert!(out.status.success(), "{what} failed: {}", stderr_text(out));
}

fn doc_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("docs")
        .join("agent-reference.md")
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

fn json_valid(text: &str) -> bool {
    let mut parser = JsonParser {
        bytes: text.as_bytes(),
        pos: 0,
    };
    parser.value(0) && {
        parser.ws();
        parser.pos == parser.bytes.len()
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl JsonParser<'_> {
    fn ws(&mut self) {
        while self
            .bytes
            .get(self.pos)
            .is_some_and(|b| matches!(b, b' ' | b'\n' | b'\r' | b'\t'))
        {
            self.pos += 1;
        }
    }
    fn eat(&mut self, b: u8) -> bool {
        if self.bytes.get(self.pos) == Some(&b) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn value(&mut self, depth: usize) -> bool {
        if depth > 128 {
            return false;
        }
        self.ws();
        let Some(&b) = self.bytes.get(self.pos) else {
            return false;
        };
        match b {
            b'"' => self.string(),
            b'{' => {
                self.pos += 1;
                self.ws();
                if self.eat(b'}') {
                    return true;
                }
                loop {
                    if !self.string() {
                        return false;
                    }
                    self.ws();
                    if !self.eat(b':') || !self.value(depth + 1) {
                        return false;
                    }
                    self.ws();
                    if self.eat(b'}') {
                        return true;
                    }
                    if !self.eat(b',') {
                        return false;
                    }
                    self.ws();
                }
            }
            b'[' => {
                self.pos += 1;
                self.ws();
                if self.eat(b']') {
                    return true;
                }
                loop {
                    if !self.value(depth + 1) {
                        return false;
                    }
                    self.ws();
                    if self.eat(b']') {
                        return true;
                    }
                    if !self.eat(b',') {
                        return false;
                    }
                    self.ws();
                }
            }
            b't' => self.literal("true"),
            b'f' => self.literal("false"),
            b'n' => self.literal("null"),
            b'-' | b'0'..=b'9' => self.number(),
            _ => false,
        }
    }
    fn literal(&mut self, word: &str) -> bool {
        if self.bytes[self.pos..].starts_with(word.as_bytes()) {
            self.pos += word.len();
            true
        } else {
            false
        }
    }
    fn number(&mut self) -> bool {
        let start = self.pos;
        self.eat(b'-');
        if self.eat(b'0') {
        } else {
            let digits = self.pos;
            while self.bytes.get(self.pos).is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
            if self.pos == digits {
                return false;
            }
        }
        if self.eat(b'.') {
            let digits = self.pos;
            while self.bytes.get(self.pos).is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
            if self.pos == digits {
                return false;
            }
        }
        if self
            .bytes
            .get(self.pos)
            .is_some_and(|b| matches!(b, b'e' | b'E'))
        {
            self.pos += 1;
            if self
                .bytes
                .get(self.pos)
                .is_some_and(|b| matches!(b, b'+' | b'-'))
            {
                self.pos += 1;
            }
            let digits = self.pos;
            while self.bytes.get(self.pos).is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
            if self.pos == digits {
                return false;
            }
        }
        self.pos > start
    }
    fn string(&mut self) -> bool {
        if !self.eat(b'"') {
            return false;
        }
        while let Some(&b) = self.bytes.get(self.pos) {
            self.pos += 1;
            match b {
                b'"' => return true,
                b'\\' => {
                    let Some(&esc) = self.bytes.get(self.pos) else {
                        return false;
                    };
                    self.pos += 1;
                    match esc {
                        b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {}
                        b'u' => {
                            for _ in 0..4 {
                                if !self
                                    .bytes
                                    .get(self.pos)
                                    .is_some_and(|b| b.is_ascii_hexdigit())
                                {
                                    return false;
                                }
                                self.pos += 1;
                            }
                        }
                        _ => return false,
                    }
                }
                b if b < 0x20 => return false,
                _ => {}
            }
        }
        false
    }
}

fn axiom_blocks(document: &str) -> Vec<String> {
    let mut blocks = Vec::new();
    let mut current: Option<String> = None;
    for line in document.lines() {
        if line == "```axiom" {
            current = Some(String::new());
        } else if let Some(block) = current.as_mut() {
            if line == "```" {
                blocks.push(block.trim_end().to_string());
                current = None;
            } else {
                block.push_str(line);
                block.push('\n');
            }
        }
    }
    blocks
}

#[test]
fn guide_generates_deterministic_markdown_and_detects_drift() {
    let first = cli(&["guide", "--emit-markdown"]);
    assert_success(&first, "guide --emit-markdown");
    let document = String::from_utf8(first.stdout.clone()).unwrap();
    for marker in [
        "schema: axiom.agent-reference.v1",
        "СГЕНЕРИРОВАНО",
        "НЕ РЕДАКТИРОВАТЬ ВРУЧНУЮ",
        "## 1. Синтаксис: пиши / не пиши",
        "## 2. Типы и домены",
        "## 4. Эффекты, entry и коды выхода",
        "## 6. Встроенные функции — точные сигнатуры",
        "## 7. Подводные камни и границы доверия",
        "## 8. Примеры",
        "## 9. Сначала поиск существующего",
    ] {
        assert!(document.contains(marker), "missing marker {marker}");
    }
    assert!(
        document.lines().count() <= 320,
        "agent reference is {} lines",
        document.lines().count()
    );
    let second = cli(&["guide", "--emit-markdown"]);
    assert_success(&second, "second guide --emit-markdown");
    assert_eq!(document.as_bytes(), second.stdout.as_slice());
    let committed = fs::read(doc_path()).unwrap();
    assert_eq!(
        document.as_bytes(),
        committed.as_slice(),
        "docs/agent-reference.md is not regenerated"
    );
    let check = cli(&["guide", "--check", doc_path().to_str().unwrap()]);
    assert_success(&check, "guide --check committed reference");
    assert!(check.stdout.is_empty());

    let temp = Temp::new();
    let stale = temp.file("stale.md");
    let modified = document.replace("`length(value:", "`stale_length(value:");
    assert_ne!(document, modified);
    fs::write(&stale, modified).unwrap();
    let drift = cli(&["guide", "--check", stale.to_str().unwrap()]);
    assert_eq!(drift.status.code(), Some(1));
    assert!(
        stderr_text(&drift).contains("out of date"),
        "{}",
        stderr_text(&drift)
    );
    let drift_json = cli(&["guide", "--check", stale.to_str().unwrap(), "--format=json"]);
    assert_eq!(drift_json.status.code(), Some(1));
    let output = stdout_text(&drift_json);
    assert!(json_valid(&output), "{output}");
    assert!(output.contains("\"code\":\"AX5001\""), "{output}");

    let missing = cli(&["guide", "--check", "definitely-missing.md"]);
    assert_eq!(missing.status.code(), Some(2));
    let conflict = cli(&["guide", "--emit-markdown", "--check", "x.md"]);
    assert_eq!(conflict.status.code(), Some(2));
}

#[test]
fn guide_topics_json_and_errors_follow_cli_contract() {
    let list = cli(&["guide", "list"]);
    assert_success(&list, "guide list");
    let names = stdout_text(&list);
    let topics = names.lines().collect::<Vec<_>>();
    assert_eq!(
        topics,
        [
            "syntax",
            "types",
            "contracts",
            "effects",
            "modules",
            "builtins",
            "limits"
        ]
    );
    let overview = cli(&["guide", "--format=json"]);
    assert_success(&overview, "guide overview json");
    let overview_text = stdout_text(&overview);
    assert!(json_valid(&overview_text), "{overview_text}");
    assert!(overview_text.starts_with("{\"schema\":\"axiom.guide.v1\""));
    assert_eq!(
        overview_text,
        stdout_text(&cli(&["guide", "--format=json"]))
    );
    for topic in &topics {
        let out = cli(&["guide", topic, "--format=json"]);
        assert_success(&out, topic);
        let text = stdout_text(&out);
        assert!(json_valid(&text), "{topic}: {text}");
        assert!(text.contains(&format!("\"topic\":\"{topic}\"")), "{text}");
        assert!(text.contains("\"text\":\""), "{text}");
        assert_eq!(text, stdout_text(&cli(&["guide", topic, "--format=json"])));
    }
    let syntax = cli(&["guide", "syntax"]);
    assert_success(&syntax, "guide syntax");
    let syntax_text = stdout_text(&syntax);
    assert!(syntax_text.contains("пиши") && syntax_text.contains("не пиши"));
    assert!(syntax_text.contains("entry fn"));
    assert!(syntax_text.contains("let") && syntax_text.contains("var"));
    let builtins = stdout_text(&cli(&["guide", "builtins"]));
    assert!(builtins.contains("length(value:"));
    assert!(builtins.contains("json_parse(text: Text)"));

    let unknown = cli(&["guide", "nope"]);
    assert_eq!(unknown.status.code(), Some(1));
    assert!(stderr_text(&unknown).contains("unknown guide topic"));
    let unknown_json = cli(&["guide", "nope", "--format=json"]);
    assert_eq!(unknown_json.status.code(), Some(1));
    let output = stdout_text(&unknown_json);
    assert!(json_valid(&output), "{output}");
    assert!(output.contains("\"code\":\"AX5001\""));
    assert_eq!(cli(&["guide", "--unknown"]).status.code(), Some(2));
    assert_eq!(cli(&["guide", "syntax", "types"]).status.code(), Some(2));
}

#[test]
fn document_signatures_match_registry_and_commands() {
    let document = fs::read_to_string(doc_path()).unwrap();
    let map = cli(&["map", "--sig"]);
    assert_success(&map, "map --sig");
    let map_text = stdout_text(&map);
    let mut builtin_lines = 0;
    for line in map_text.lines() {
        if !(line.starts_with("fn ") || line.starts_with("proc ") || line.starts_with("spec ")) {
            continue;
        }
        builtin_lines += 1;
        let (_, rest) = line.split_once(' ').unwrap();
        let signature = rest.split(" [effects ").next().unwrap();
        assert!(
            document.contains(&format!("`{signature}`")),
            "document lacks builtin signature {signature}"
        );
        let name = signature.split('(').next().unwrap();
        let show = cli(&["show", "--sig", name]);
        assert_success(&show, name);
        assert_eq!(stdout_text(&show), line, "show --sig mismatch for {name}");
    }
    assert_eq!(builtin_lines, 41, "expected 24 functions + 17 procedures");

    let text_map = cli(&["map", "--sig", "Text.*"]);
    assert_success(&text_map, "map Text.*");
    let text_map = stdout_text(&text_map);
    for line in [
        "fn split(text: Text, separator: Text) -> List<Text>",
        "fn starts_with(text: Text, prefix: Text) -> Bool",
        "type Text : Text",
    ] {
        assert!(text_map.contains(line), "{line} missing from {text_map}");
        if line.starts_with("fn ") {
            let signature = line.trim_start_matches("fn ");
            assert!(document.contains(&format!("`{signature}`")));
        }
    }
    let show_docs = cli(&["show", "--docs", "split"]);
    assert_success(&show_docs, "show --docs split");
    let docs = stdout_text(&show_docs);
    assert!(docs.contains("fn split(text: Text, separator: Text) -> List<Text>"));
    assert!(docs.contains("docs:"));
    assert!(docs.contains("contract:"));
}

#[test]
fn generated_examples_parse_and_check() {
    let document = fs::read_to_string(doc_path()).unwrap();
    let blocks = axiom_blocks(&document);
    assert!(blocks.len() >= 4, "expected syntax and example blocks");
    let max_source = include_str!("../examples/max.ax")
        .replace("\r\n", "\n")
        .trim_end()
        .to_string();
    let accounts_source = include_str!("../examples/accounts.ax")
        .replace("\r\n", "\n")
        .trim_end()
        .to_string();
    assert!(blocks.iter().any(|block| block == &max_source));
    assert!(blocks.iter().any(|block| block == &accounts_source));
    assert!(
        document.contains("proc announce(value: Option<Integer>)"),
        "console/match example missing"
    );
    assert!(
        document.contains("`axiom search <kw>`"),
        "search checklist entry missing"
    );
    assert!(
        !document.contains("появится в срезе G5"),
        "search checklist still marks search as planned"
    );
    let z3 = z3();
    let temp = Temp::new();
    for (index, block) in blocks.iter().enumerate() {
        let path = temp.file(&format!("example_{index}.ax"));
        fs::write(&path, block).unwrap();
        let parsed = cli(&["map", path.to_str().unwrap(), "--outline"]);
        assert_success(&parsed, "map --outline example");
        if let Some(z3) = &z3 {
            let checked = cli(&[
                "check",
                path.to_str().unwrap(),
                "--z3",
                z3,
                "--time-ms",
                "30000",
                "--no-cache",
            ]);
            assert_success(&checked, &format!("check example {index}"));
        }
    }
}

#[test]
fn map_and_show_navigate_projects_without_z3() {
    let temp = Temp::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let main_module = root.join("examples/modules/main.ax");
    let lib_module = root.join("examples/modules/lib.ax");
    let main_text = main_module.to_str().unwrap();
    let lib_text = lib_module.to_str().unwrap();

    let outline = cli(&["map", main_text, "--outline", "--format=json"]);
    assert_success(&outline, "map --outline json");
    let outline_json = stdout_text(&outline);
    assert!(json_valid(&outline_json), "{outline_json}");
    assert!(outline_json.contains("\"mode\":\"outline\""));
    assert!(outline_json.contains("\"name\":\"main\""));
    assert!(outline_json.contains("\"module\":\"lib\""));
    assert!(outline_json.contains("\"alias\":\"l\""));
    assert!(!outline_json.contains("\"expanded\""));
    assert_eq!(
        outline_json,
        stdout_text(&cli(&["map", main_text, "--outline", "--format=json"]))
    );
    let outline_text = stdout_text(&cli(&["map", main_text, "--outline"]));
    assert!(outline_text.contains("import lib as l"));
    assert!(outline_text.contains("entry proc main"));
    assert!(!outline_text.contains("DOUBLE_LIMIT + 1;"));

    let dir = root.join("examples/modules");
    let dir_outline = cli(&["map", dir.to_str().unwrap(), "--outline", "--format=json"]);
    assert_success(&dir_outline, "map directory");
    let dir_json = stdout_text(&dir_outline);
    assert!(json_valid(&dir_json), "{dir_json}");
    assert!(dir_json.contains("\"name\":\"lib\"") && dir_json.contains("\"name\":\"main\""));

    let glob = cli(&[
        "map",
        "examples/*.ax",
        "--kind",
        "fn",
        "--sig",
        "--format=json",
    ]);
    assert_success(&glob, "map glob");
    let glob_json = stdout_text(&glob);
    assert!(json_valid(&glob_json), "{glob_json}");
    assert!(glob_json.contains("\"kind\":\"fn\""));
    assert!(!glob_json.contains("\"kind\":\"proc\""));
    assert!(glob_json.contains("\"name\":\"max\""));
    let no_tests = cli(&["map", main_text, "--kind", "test"]);
    assert_eq!(no_tests.status.code(), Some(1));

    let deps = cli(&["map", main_text, "--deps", "--format=json"]);
    assert_success(&deps, "map --deps json");
    let deps_json = stdout_text(&deps);
    assert!(json_valid(&deps_json), "{deps_json}");
    assert!(deps_json.contains("\"mode\":\"deps\""));
    assert!(deps_json.contains("\"imports\":[{\"alias\":\"l\",\"module\":\"lib\",\"file\":"));
    assert_eq!(
        deps_json,
        stdout_text(&cli(&["map", main_text, "--deps", "--format=json"]))
    );
    let deps_text = stdout_text(&cli(&["map", main_text, "--deps"]));
    assert!(deps_text.contains("main") && deps_text.contains("lib as l"));

    let expanded = cli(&["show", "--expanded", "--file", lib_text, "bump"]);
    assert_success(&expanded, "show --expanded proc");
    let expanded_text = stdout_text(&expanded);
    assert!(expanded_text.contains("proc bump("));
    assert!(expanded_text.contains("return Point"));
    let alias_expanded = cli(&["show", "--expanded", "--file", main_text, "l.add"]);
    assert_success(&alias_expanded, "show --expanded alias");
    assert!(stdout_text(&alias_expanded).contains("body a + b"));

    let callers = cli(&[
        "show",
        "--callers",
        "l.add",
        "--file",
        main_text,
        "--format=json",
    ]);
    assert_success(&callers, "show --callers alias");
    let callers_json = stdout_text(&callers);
    assert!(json_valid(&callers_json), "{callers_json}");
    assert!(callers_json.contains("\"resolved\":\"lib.add\""));
    assert!(callers_json.contains("\"name\":\"main\""));
    assert!(callers_json.contains("\"via\":\"l.add\""));
    assert_eq!(
        callers_json,
        stdout_text(&cli(&[
            "show",
            "--callers",
            "l.add",
            "--file",
            main_text,
            "--format=json",
        ]))
    );
    let caller_text = stdout_text(&cli(&["show", "--callers", "add", "--file", main_text]));
    assert!(caller_text.contains("callers of add"));
    assert!(caller_text.contains("main (proc"));
    let bump_callers = stdout_text(&cli(&["show", "--callers", "l.bump", "--file", main_text]));
    assert!(bump_callers.contains("main (proc"));
    assert!(bump_callers.contains("via l.bump"));

    let user_file = temp.file("user.ax");
    fs::write(
        &user_file,
        "fn measure(s: Text) -> Integer\n    ensure result == 2\n    body length(s)\n",
    )
    .unwrap();
    let builtin_callers = stdout_text(&cli(&[
        "show",
        "--callers",
        "length",
        "--file",
        user_file.to_str().unwrap(),
        "--format=json",
    ]));
    assert!(json_valid(&builtin_callers), "{builtin_callers}");
    assert!(builtin_callers.contains("\"name\":\"measure\""));
    assert!(builtin_callers.contains("\"via\":\"length\""));
}

#[test]
fn navigation_errors_and_json_contract() {
    let temp = Temp::new();
    let broken = temp.file("broken.ax");
    fs::write(&broken, "fn broken(\n").unwrap();

    let missing = cli(&["map", "definitely-missing.ax", "--sig"]);
    assert_eq!(missing.status.code(), Some(2));
    assert_eq!(
        cli(&["show", "--sig", "missing_symbol"]).status.code(),
        Some(1)
    );
    let missing_json = cli(&["show", "--sig", "missing_symbol", "--format=json"]);
    assert_eq!(missing_json.status.code(), Some(1));
    let output = stdout_text(&missing_json);
    assert!(json_valid(&output), "{output}");
    assert!(output.contains("\"code\":\"AX5001\""));

    let no_match = cli(&["map", "--sig", "Zzzzzz*"]);
    assert_eq!(no_match.status.code(), Some(1));
    let bad_kind = cli(&["show", "--kind", "widget", "length"]);
    assert_eq!(bad_kind.status.code(), Some(2));
    assert_eq!(cli(&["map", "--unknown"]).status.code(), Some(2));
    assert_eq!(cli(&["map", "--deps"]).status.code(), Some(2));
    assert_eq!(cli(&["show", "--callers", "length"]).status.code(), Some(2));
    assert_eq!(cli(&["show", "--outline", "length"]).status.code(), Some(2));
    assert_eq!(
        cli(&["map", main_path(), "--callers"]).status.code(),
        Some(2)
    );
    let parse_error = cli(&["map", broken.to_str().unwrap(), "--outline"]);
    assert_eq!(parse_error.status.code(), Some(2));
    assert!(!stderr_text(&parse_error).is_empty());

    let json_map = cli(&["map", main_path(), "--format=json"]);
    assert_success(&json_map, "map project json");
    let map_json = stdout_text(&json_map);
    assert!(json_valid(&map_json), "{map_json}");
    assert!(map_json.contains("\"schema\":\"axiom.registry.v1\""));
    assert!(map_json.contains("\"command\":\"map\""));

    let expanded_builtin = cli(&["show", "--expanded", "length"]);
    assert_success(&expanded_builtin, "show --expanded builtin");
    let expanded = stdout_text(&expanded_builtin);
    assert!(expanded.contains("expanded:"));
    assert!(expanded.contains("contracts:"));
    let expanded_json = stdout_text(&cli(&["show", "--expanded", "length", "--format=json"]));
    assert!(json_valid(&expanded_json), "{expanded_json}");
    assert!(expanded_json.contains("\"expanded\":"));
}

fn main_path() -> &'static str {
    concat!(env!("CARGO_MANIFEST_DIR"), "/examples/modules/main.ax")
}

#[test]
fn search_finds_std_and_project_symbols_offline() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let found = cli_in(root, &["search", "split", "--format=json"]);
    assert_success(&found, "search split json");
    let found_json = stdout_text(&found);
    assert!(json_valid(&found_json), "{found_json}");
    assert!(
        found_json.contains("\"command\":\"search\""),
        "{found_json}"
    );
    assert!(found_json.contains("\"name\":\"split\""), "{found_json}");
    assert!(
        found_json.contains("\"module\":\"registry\""),
        "{found_json}"
    );
    assert!(
        found_json.contains("\"name\":\"split_nonempty\""),
        "{found_json}"
    );
    assert!(
        found_json.contains("\"module\":\"protocol_data\""),
        "{found_json}"
    );
    assert_eq!(
        found_json,
        stdout_text(&cli_in(root, &["search", "split", "--format=json"]))
    );

    let upper = cli_in(root, &["search", "SPLIT", "--kind", "fn"]);
    assert_success(&upper, "search case-insensitive");
    let upper_text = stdout_text(&upper);
    assert!(upper_text.contains("fn split(text: Text, separator: Text)"));
    assert!(upper_text.contains("fn split_nonempty("));

    let builtin = cli_in(
        root,
        &["search", "split", "--kind", "builtin", "--format=json"],
    );
    assert_success(&builtin, "search builtin filter");
    let builtin_json = stdout_text(&builtin);
    assert!(
        builtin_json.contains("\"name\":\"split\""),
        "{builtin_json}"
    );
    assert!(!builtin_json.contains("split_nonempty"), "{builtin_json}");

    let test_decl = cli_in(
        root,
        &["search", "save_note", "--kind", "test", "--format=json"],
    );
    assert_success(&test_decl, "search test declarations");
    let test_json = stdout_text(&test_decl);
    assert!(test_json.contains("\"kind\":\"test\""), "{test_json}");
    assert!(
        test_json.contains("\"name\":\"save_note writes through MemFs and FixedClock\""),
        "{test_json}"
    );

    let temp = Temp::new();
    let project = temp.file("ledger.ax");
    fs::write(
        &project,
        "fn split_amount(total: Integer) -> Integer\n    ensure result >= 0\n    body total\n",
    )
    .unwrap();
    let explicit = cli_in(
        root,
        &[
            "search",
            "split_amount",
            project.to_str().unwrap(),
            "--format=json",
        ],
    );
    assert_success(&explicit, "search explicit project path");
    let explicit_json = stdout_text(&explicit);
    assert!(json_valid(&explicit_json), "{explicit_json}");
    assert!(
        explicit_json.contains("\"name\":\"split_amount\""),
        "{explicit_json}"
    );
    assert!(
        explicit_json.contains("\"module\":\"ledger\""),
        "{explicit_json}"
    );
    let only_builtin = cli_in(
        root,
        &[
            "search",
            "split_amount",
            project.to_str().unwrap(),
            "--kind",
            "builtin",
        ],
    );
    assert_eq!(only_builtin.status.code(), Some(1));

    let none = cli_in(root, &["search", "zzz-no-such-symbol"]);
    assert_eq!(none.status.code(), Some(1));
    let none_json = cli_in(root, &["search", "zzz-no-such-symbol", "--format=json"]);
    assert_eq!(none_json.status.code(), Some(1));
    let none_text = stdout_text(&none_json);
    assert!(json_valid(&none_text), "{none_text}");
    assert!(none_text.contains("\"code\":\"AX5001\""), "{none_text}");

    assert_eq!(cli_in(root, &["search"]).status.code(), Some(2));
    assert_eq!(
        cli_in(root, &["search", "split", "--kind", "widget"])
            .status
            .code(),
        Some(2)
    );
    assert_eq!(
        cli_in(root, &["search", "split", "--unknown"])
            .status
            .code(),
        Some(2)
    );
    assert_eq!(
        cli_in(root, &["search", "split", "definitely-missing.ax"])
            .status
            .code(),
        Some(2)
    );
}

#[test]
fn golden_json_vectors_are_stable() {
    let guide = cli(&["guide", "list", "--format=json"]);
    assert_success(&guide, "guide list json");
    assert_eq!(
        stdout_text(&guide),
        include_str!("agent_reference_guide_list.json").trim()
    );
    let show = cli(&["show", "--sig", "length", "--format=json"]);
    assert_success(&show, "show length json");
    assert_eq!(
        stdout_text(&show),
        include_str!("agent_reference_show_length.json").trim()
    );
}
