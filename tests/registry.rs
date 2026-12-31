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
            "axiom-registry-{}-{}",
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

fn stdout_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn stderr_text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).trim().to_string()
}

#[test]
fn map_exposes_builtins_types_and_effects_as_json() {
    let first = cli(&["map", "--sig", "--format=json"]);
    assert!(first.status.success(), "{}", stderr_text(&first));
    let text = stdout_text(&first);
    assert!(
        text.starts_with("{\"schema\":\"axiom.registry.v1\""),
        "{text}"
    );
    for needle in [
        "\"command\":\"map\"",
        "\"name\":\"length\"",
        "\"name\":\"json_parse\"",
        "\"name\":\"scheduler_take\"",
        "\"name\":\"Text\"",
        "\"name\":\"HttpRequest\"",
        "\"name\":\"Json\"",
        "\"name\":\"console\"",
        "\"ops\":[\"read_line\",\"print\",\"println\",\"println_int\",\"println_bool\"]",
        "\"name\":\"file\"",
        "\"name\":\"clock\"",
        "\"name\":\"random\"",
        "\"name\":\"scheduler\"",
        "\"name\":\"network\"",
        "\"name\":\"store\"",
        "\"name\":\"events\"",
        "\"name\":\"http\"",
    ] {
        assert!(text.contains(needle), "missing {needle} in {text}");
    }
    let second = cli(&["map", "--sig", "--format=json"]);
    assert!(second.status.success());
    assert_eq!(text, stdout_text(&second), "map JSON must be deterministic");
}

#[test]
fn map_signature_pattern_and_show_signature_match_registry() {
    let map = cli(&["map", "--sig", "Text.*"]);
    assert!(map.status.success(), "{}", stderr_text(&map));
    let text = stdout_text(&map);
    assert!(
        text.contains("fn split(text: Text, separator: Text) -> List<Text>"),
        "{text}"
    );
    assert!(
        text.contains("fn starts_with(text: Text, prefix: Text) -> Bool"),
        "{text}"
    );
    assert!(text.contains("type Text : Text"), "{text}");
    assert!(!text.contains("fn map_empty"), "{text}");

    let show = cli(&["show", "--sig", "length"]);
    assert!(show.status.success(), "{}", stderr_text(&show));
    assert_eq!(
        stdout_text(&show),
        "fn length(value: Text | Bytes | Array<T> | Slice<T> | List<T>) -> Integer"
    );

    let proc = cli(&["show", "--sig", "read_file"]);
    assert!(proc.status.success(), "{}", stderr_text(&proc));
    assert_eq!(
        stdout_text(&proc),
        "proc read_file(path: Text) -> Text [effects file]"
    );

    let effect = cli(&["show", "--docs", "scheduler"]);
    assert!(effect.status.success(), "{}", stderr_text(&effect));
    let docs = stdout_text(&effect);
    assert!(docs.contains("effect scheduler : scheduler_new"), "{docs}");
    assert!(
        docs.contains("scheduler_schedule(handle, event_id, due_ms, payload)"),
        "{docs}"
    );
}

#[test]
fn map_and_show_expose_extern_proc_interfaces() {
    let temp = Temp::new();
    let path = temp.file("externs.ax");
    fs::write(
        &path,
        "\
extern proc store_get(key: Text) -> Result<Text, Text>
    effects store
    require length(key) > 0

extern proc events_publish(topic: Text, key: Text, payload: Text) -> Result<Bool, Text>
    effects events
",
    )
    .unwrap();
    let path_text = path.to_str().unwrap();
    let map = cli(&["map", path_text, "--sig", "--format=json"]);
    assert!(map.status.success(), "{}", stderr_text(&map));
    let json = stdout_text(&map);
    assert!(
        json.contains("{\"name\":\"store_get\",\"kind\":\"extern proc\""),
        "{json}"
    );
    assert!(
        json.contains("\"signature\":\"store_get(key: Text) -> Result<Text, Text>\""),
        "{json}"
    );
    assert!(json.contains("\"effects\":[\"store\"]"), "{json}");
    assert!(json.contains("\"effects\":[\"events\"]"), "{json}");
    assert!(
        json.contains("\"extern_procs\":[{\"name\":\"events_publish\""),
        "{json}"
    );

    let show = cli(&["show", "--sig", "store_get", "--file", path_text]);
    assert!(show.status.success(), "{}", stderr_text(&show));
    assert_eq!(
        stdout_text(&show),
        "extern proc store_get(key: Text) -> Result<Text, Text> [effects store]"
    );

    let positional = cli(&["show", "--sig", path_text, "events_publish"]);
    assert!(positional.status.success(), "{}", stderr_text(&positional));
    let line = stdout_text(&positional);
    assert!(
        line.contains(
            "events_publish(topic: Text, key: Text, payload: Text) -> Result<Bool, Text>"
        ),
        "{line}"
    );
    assert!(line.contains("[effects events]"), "{line}");

    let map_text = cli(&["map", path_text, "--sig"]);
    assert!(map_text.status.success(), "{}", stderr_text(&map_text));
    let text = stdout_text(&map_text);
    assert!(text.contains("extern proc store_get"), "{text}");
    assert!(text.contains("extern proc events_publish"), "{text}");
}

#[test]
fn map_existing_examples_without_z3() {
    let main_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("modules")
        .join("main.ax");
    let out = cli(&["map", main_path.to_str().unwrap(), "--sig", "--format=json"]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let text = stdout_text(&out);
    assert!(text.contains("\"name\":\"main\""), "{text}");
    assert!(text.contains("\"module\":\"lib\""), "{text}");
    assert!(text.contains("\"kind\":\"fn\""), "{text}");
}

#[test]
fn inspection_errors_use_documented_exit_codes() {
    let missing = cli(&["show", "--sig", "does_not_exist"]);
    assert_eq!(missing.status.code(), Some(1));
    assert!(
        stderr_text(&missing).contains("symbol not found"),
        "{}",
        stderr_text(&missing)
    );

    let missing_json = cli(&["show", "--sig", "does_not_exist", "--format=json"]);
    assert_eq!(missing_json.status.code(), Some(1));
    let document = stdout_text(&missing_json);
    assert!(
        document.contains("\"schema\":\"axiom.diagnostics.v1\""),
        "{document}"
    );
    assert!(document.contains("\"status\":\"rejected\""), "{document}");
    assert!(document.contains("\"code\":\"AX5001\""), "{document}");

    let bad_flag = cli(&["map", "--unknown"]);
    assert_eq!(bad_flag.status.code(), Some(2));
    assert!(
        stderr_text(&bad_flag).contains("unknown option"),
        "{}",
        stderr_text(&bad_flag)
    );

    let bad_kind = cli(&["show", "--kind", "widget", "length"]);
    assert_eq!(bad_kind.status.code(), Some(2));

    let no_symbol = cli(&["show", "--sig"]);
    assert_eq!(no_symbol.status.code(), Some(2));

    let bad_path = cli(&["map", "definitely-missing.ax", "--sig"]);
    assert_eq!(bad_path.status.code(), Some(2));
}
