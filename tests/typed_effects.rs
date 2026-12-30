#![cfg(windows)]
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread::{self, JoinHandle};
use std::time::Duration;

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-typed-effects-{}-{}",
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

const PROGRAM: &str = r#"
enum Status {
    Active,
    Closed
}

record Row {
    label: Text,
    amount: Integer,
    ok: Bool,
    status: Status
}

extern proc store_get(key: Text) -> Result<Row, Text>
    effects store

extern proc events_next(group: Text) -> Option<Text>
    effects events

extern proc events_publish(topic: Text, key: Text, payload: Text) -> Result<Bool, Text>
    effects events

entry proc main() -> Integer
    effects store, events
    ensure true
{
    let first: Result<Row, Text> = call store_get("deposit-1");
    let next: Option<Text> = call events_next("projection");
    let published: Result<Bool, Text> = call events_publish("deposit.events", "1", "payload");
    let bonus: Integer = match next {
        Some(text) => if text == "evt" then 1 else 0,
        None => 0
    };
    return match first {
        Ok(row) => match row.status {
            Active => match published {
                Ok(ok) => if row.ok and ok then row.amount + bonus else 0,
                Err(message) => 0
            },
            Closed => 0
        },
        Err(message) => 0
    };
}
"#;

fn start_host(expected: usize, handler: fn(&str) -> String) -> (String, JoinHandle<Vec<String>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let handle = thread::spawn(move || {
        let mut seen = vec![];
        for _ in 0..expected {
            let (mut stream, _) = listener.accept().unwrap();
            stream
                .set_read_timeout(Some(Duration::from_secs(5)))
                .unwrap();
            let mut line = String::new();
            BufReader::new(stream.try_clone().unwrap())
                .read_line(&mut line)
                .unwrap();
            seen.push(line.trim().to_string());
            let response = handler(&line);
            stream.write_all(response.as_bytes()).unwrap();
            stream.write_all(b"\n").unwrap();
            stream.flush().unwrap();
        }
        seen
    });
    (addr.to_string(), handle)
}

fn compile_program(temp: &Temp, z3: &str) -> PathBuf {
    let src = temp.file("program.ax");
    fs::write(&src, PROGRAM).unwrap();
    let exe = temp.file("program.exe");
    let out = axiom(&[
        "compile",
        src.to_str().unwrap(),
        "--z3",
        z3,
        "--no-synth",
        "--time-ms",
        "20000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert!(stdout_text(&out).contains("store_get: external effect proc"));
    assert!(stdout_text(&out).contains("main: verified proc"));
    exe
}

#[test]
fn typed_external_effects_roundtrip_values_over_host_protocol() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_program(&temp, &z3);
    let (addr, handle) = start_host(3, |request| {
        if request.contains("\"op\":\"store_get\"") {
            r#"{"ok":{"Ok":{"label":"main","amount":100000000000000000000,"ok":true,"status":{"Active":[]}}}}"#.into()
        } else if request.contains("\"op\":\"events_next\"") {
            r#"{"ok":"evt"}"#.into()
        } else if request.contains("\"op\":\"events_publish\"") {
            r#"{"ok":{"Ok":true}}"#.into()
        } else {
            r#"{"error":"unknown op"}"#.into()
        }
    });
    let out = Command::new(&exe)
        .env("AXIOM_EFFECT_HOST", &addr)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "100000000000000000001");
    let seen = handle.join().unwrap();
    assert!(seen[0].contains(r#""op":"store_get""#));
    assert!(seen[0].contains(r#""args":["deposit-1"]"#));
    assert!(seen[1].contains(r#""args":["projection"]"#));
    assert!(seen[2].contains(r#""args":["deposit.events","1","payload"]"#));
}

#[test]
fn external_effect_result_error_is_typed_value() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_program(&temp, &z3);
    let (addr, handle) = start_host(3, |request| {
        if request.contains("\"op\":\"store_get\"") {
            r#"{"ok":{"Err":"missing"}}"#.into()
        } else if request.contains("\"op\":\"events_next\"") {
            r#"{"ok":null}"#.into()
        } else {
            r#"{"ok":{"Ok":true}}"#.into()
        }
    });
    let out = Command::new(&exe)
        .env("AXIOM_EFFECT_HOST", &addr)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(stdout_text(&out), "0");
    handle.join().unwrap();
}

#[test]
fn external_effect_requires_declared_effect() {
    let Some(z3) = z3() else {
        return;
    };
    let source = PROGRAM.replace(
        "entry proc main() -> Integer\n    effects store, events\n",
        "entry proc main() -> Integer\n",
    );
    assert_ne!(source, PROGRAM);
    let temp = Temp::new();
    let src = temp.file("missing_effect.ax");
    fs::write(&src, source).unwrap();
    let out = axiom(&[
        "check",
        src.to_str().unwrap(),
        "--z3",
        &z3,
        "--no-synth",
        "--time-ms",
        "20000",
    ]);
    assert!(!out.status.success());
    let message = stderr_text(&out);
    assert!(
        message.contains("is used but not declared")
            && (message.contains("effect store") || message.contains("effect events")),
        "{message}"
    );
}

#[test]
fn external_effect_host_error_is_environment_failure() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let exe = compile_program(&temp, &z3);
    let (addr, handle) = start_host(1, |_| r#"{"error":"backend unavailable"}"#.into());
    let out = Command::new(&exe)
        .env("AXIOM_EFFECT_HOST", &addr)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(4));
    assert!(stderr_text(&out).contains("backend unavailable"));
    handle.join().unwrap();
}
