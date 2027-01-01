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
            "axiom-json-decimal-{}-{}",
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
    String::from_utf8_lossy(&out.stdout)
        .replace("\r\n", "\n")
        .trim()
        .to_string()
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
fn compile_source(temp: &Temp, name: &str, source: &str, z3: &str) -> PathBuf {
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
    assert!(out.status.success(), "{name}: {}", stderr_text(&out));
    exe
}

#[test]
fn decimal_parse_encode_and_helpers_work() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = r#"
fn decimal_error_nonempty(s: Text) -> Bool
    ensure result == true
    body match json_decimal(s) {
        Ok(_) => true,
        Err(message) => length(message) > 0
    }

entry proc main() -> Integer
    effects console
    ensure true
{
    let a: Result<Json, Text> = json_parse("1.50");
    call println(match a {
        Ok(v) => json_encode(v),
        Err(m) => "ERR:" + m
    });
    let b: Result<Json, Text> = json_parse("1e3");
    call println(match b {
        Ok(v) => json_encode(v),
        Err(m) => "ERR:" + m
    });
    let c: Result<Json, Text> = json_parse("-0.0");
    call println(match c {
        Ok(v) => json_encode(v),
        Err(m) => "ERR:" + m
    });
    let d: Result<Json, Text> = json_decimal("1.50");
    call println(match d {
        Ok(v) => json_encode(v),
        Err(m) => "ERR:" + m
    });
    let e: Result<Json, Text> = json_decimal("12");
    call println(match e {
        Ok(v) => match v {
            Decimal(t) => "dec:" + t,
            _ => "other"
        },
        Err(m) => "ERR:" + m
    });
    let f: Result<Text, Text> = json_decimal_text(Json::Decimal("1.50"));
    call println(match f {
        Ok(t) => "text:" + t,
        Err(m) => "ERR:" + m
    });
    let g: Result<Text, Text> = json_decimal_text(Json::Null);
    call println(match g {
        Ok(_) => "unexpected",
        Err(m) => "err:" + m
    });
    let bad: Result<Json, Text> = json_decimal("1.");
    call println(match bad {
        Ok(_) => "unexpected",
        Err(m) => "rejected"
    });
    let obj: Json = Json::Object(map_put(
        map_put(map_empty(), "b", Json::Int(1)),
        "a",
        Json::Decimal("1.50")
    ));
    call println(json_encode(obj));
    return 0;
}
"#;
    let checked = check_source(&temp, "json_decimal", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    assert!(
        stdout_text(&checked).contains("decimal_error_nonempty: verified"),
        "{}",
        stdout_text(&checked)
    );
    let exe = compile_source(&temp, "json_decimal", source, &z3);
    let out = Command::new(&exe).output().unwrap();
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        concat!(
            "1.5\n",
            "1000.0\n",
            "0.0\n",
            "1.5\n",
            "dec:12.0\n",
            "text:1.5\n",
            "err:expected Json::Decimal\n",
            "rejected\n",
            "{\"a\":1.5,\"b\":1}\n",
            "0"
        )
    );
}

#[test]
fn decimal_helpers_reject_wrong_types_and_bad_inputs() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "decimal_arg_type",
            "entry fn bad() -> Integer\n    ensure result == 0\n    body 0\n",
            "json_decimal expects Text",
            "entry proc main() -> Integer\n    ensure true\n{\n    let x: Result<Json, Text> = json_decimal(1);\n    return 0;\n}\n",
        ),
        (
            "decimal_text_arg_type",
            "entry fn bad() -> Integer\n    ensure result == 0\n    body 0\n",
            "json_decimal_text expects Json",
            "entry proc main() -> Integer\n    ensure true\n{\n    let x: Result<Text, Text> = json_decimal_text(\"1.5\");\n    return 0;\n}\n",
        ),
    ];
    for (name, _, needle, source) in cases {
        let out = check_source(&temp, name, source, &z3);
        assert!(!out.status.success(), "{name}: unexpectedly accepted");
        let text = format!("{}{}", stdout_text(&out), stderr_text(&out));
        assert!(text.contains(needle), "{name}: {text}");
    }
}
