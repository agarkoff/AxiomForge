use axiom::cache::Json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-test-inputs-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, source).unwrap();
        path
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

fn json(out: &Output) -> Json {
    Json::parse(&stdout_text(out)).unwrap_or_else(|e| {
        panic!(
            "invalid JSON: {e}\nstdout: {}\nstderr: {}",
            stdout_text(out),
            stderr_text(out)
        )
    })
}

fn obj<'a>(value: &'a Json, key: &str) -> &'a Json {
    match value {
        Json::Object(map) => map
            .get(key)
            .unwrap_or_else(|| panic!("missing {key} in {value:?}")),
        _ => panic!("expected object, got {value:?}"),
    }
}

fn arr<'a>(value: &'a Json) -> &'a Vec<Json> {
    match value {
        Json::Array(items) => items,
        _ => panic!("expected array, got {value:?}"),
    }
}

fn json_str<'a>(value: &'a Json) -> &'a str {
    match value {
        Json::String(s) => s,
        _ => panic!("expected string, got {value:?}"),
    }
}

#[test]
fn generated_inputs_are_reproducible_and_respect_domains() {
    let temp = Temp::new();
    let path = temp.write(
        "gen.ax",
        "\
entry fn checks(x: Integer[12..20], b: Bool) -> Integer
    require x > 11
    ensure true
    body if b then x else x
",
    );
    let p = path.to_str().unwrap();
    let first = axiom(&["test", p, "--seed", "123", "--trials", "7", "--format=json"]);
    assert!(first.status.success(), "{}", stderr_text(&first));
    let second = axiom(&["test", p, "--seed", "123", "--trials", "7", "--format=json"]);
    assert!(second.status.success(), "{}", stderr_text(&second));
    assert_eq!(stdout_text(&first), stdout_text(&second));
    let doc = json(&first);
    assert_eq!(json_str(obj(&doc, "schema")), "axiom.test-inputs.v1");
    assert_eq!(json_str(obj(&doc, "seed")), "123");
    let results = arr(obj(&doc, "results"));
    assert!(
        results.len() >= 8,
        "expected boundary plus 7 trials, got {}",
        results.len()
    );
    for result in results {
        let input = obj(result, "input");
        let x: i64 = match obj(input, "x") {
            Json::String(s) => s.parse().unwrap(),
            Json::Number(s) => s.parse().unwrap(),
            other => panic!("bad x {other:?}"),
        };
        assert!(
            (12..=20).contains(&x),
            "input {x} violates type or requires"
        );
        assert!(matches!(obj(input, "b"), Json::String(_)));
    }
    let other = axiom(&["test", p, "--seed", "456", "--trials", "7", "--format=json"]);
    assert!(other.status.success(), "{}", stderr_text(&other));
    assert_ne!(stdout_text(&first), stdout_text(&other));

    let zero = axiom(&["test", p, "--seed", "123", "--trials", "0", "--format=json"]);
    assert!(zero.status.success(), "{}", stderr_text(&zero));
    let doc0 = json(&zero);
    let results0 = arr(obj(&doc0, "results"));
    assert!(!results0.is_empty());
    assert!(
        results0.len() <= 2,
        "unexpected generated trials: {results0:?}"
    );
}

#[test]
fn shrinking_finds_minimal_counterexample_and_respects_budget() {
    let temp = Temp::new();
    let path = temp.write(
        "limit.ax",
        "\
entry fn limit(x: Integer[0..1000000]) -> Integer
    ensure result < 100
    body x
",
    );
    let p = path.to_str().unwrap();
    let out = axiom(&[
        "test",
        p,
        "--seed",
        "5",
        "--trials",
        "30",
        "--shrink-probes",
        "200",
        "--format=json",
    ]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr_text(&out));
    let doc = json(&out);
    assert_eq!(json_str(obj(&doc, "status")), "failed");
    let refuted = arr(obj(&doc, "results"))
        .iter()
        .find(|r| matches!(obj(r, "verdict"), Json::String(v) if v == "refuted"))
        .expect("refuted result");
    assert!(matches!(obj(refuted, "confirmed"), Json::Bool(true)));
    assert!(matches!(obj(refuted, "minimal"), Json::Bool(true)));
    assert_eq!(json_str(obj(obj(refuted, "input"), "x")), "100");
    assert_ne!(
        json_str(obj(obj(refuted, "shrunk_from"), "x")),
        "100",
        "shrinking should reduce a larger generated input"
    );
    let token = json_str(obj(refuted, "replay"));
    assert!(token.starts_with("axr1."));

    let budget = axiom(&[
        "test",
        p,
        "--seed",
        "5",
        "--trials",
        "30",
        "--shrink-probes",
        "1",
        "--format=json",
    ]);
    assert_eq!(budget.status.code(), Some(1), "{}", stderr_text(&budget));
    let bdoc = json(&budget);
    let brefuted = arr(obj(&bdoc, "results"))
        .iter()
        .find(|r| matches!(obj(r, "verdict"), Json::String(v) if v == "refuted"))
        .expect("refuted result under tiny budget");
    assert!(matches!(obj(brefuted, "confirmed"), Json::Bool(true)));
    assert!(matches!(obj(brefuted, "minimal"), Json::Bool(false)));
}

#[test]
fn replay_token_roundtrip_and_signature_validation() {
    let temp = Temp::new();
    let bad = temp.write(
        "bad.ax",
        "\
entry fn cost(weight: Integer[1..1000000]) -> Integer
    ensure result == 2 * weight
    body weight
",
    );
    let bad_path = bad.to_str().unwrap();
    let out = axiom(&[
        "test",
        bad_path,
        "--seed",
        "7",
        "--trials",
        "5",
        "--format=json",
    ]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr_text(&out));
    let doc = json(&out);
    let refuted = arr(obj(&doc, "results"))
        .iter()
        .find(|r| matches!(obj(r, "verdict"), Json::String(v) if v == "refuted"))
        .expect("refuted result");
    let token = json_str(obj(refuted, "replay")).to_string();
    let input = obj(refuted, "input").clone();

    let replay = axiom(&["test", bad_path, "--replay", &token, "--format=json"]);
    assert_eq!(replay.status.code(), Some(1), "{}", stderr_text(&replay));
    let rdoc = json(&replay);
    let rresult = &arr(obj(&rdoc, "results"))[0];
    assert_eq!(json_str(obj(rresult, "verdict")), "refuted");
    assert!(matches!(obj(rresult, "confirmed"), Json::Bool(true)));
    assert_eq!(json_str(obj(rresult, "source")), "replay");
    assert_eq!(obj(rresult, "input"), &input);

    let fixed = temp.write(
        "fixed.ax",
        "\
entry fn cost(weight: Integer[1..1000000]) -> Integer
    ensure result == 2 * weight
    body 2 * weight
",
    );
    let ok = axiom(&[
        "test",
        fixed.to_str().unwrap(),
        "--replay",
        &token,
        "--format=json",
    ]);
    assert!(ok.status.success(), "{}", stderr_text(&ok));
    let odoc = json(&ok);
    assert_eq!(json_str(obj(&odoc, "status")), "passed");
    assert_eq!(
        json_str(obj(&arr(obj(&odoc, "results"))[0], "verdict")),
        "held"
    );

    let changed = temp.write(
        "changed.ax",
        "\
entry fn cost(weight: Integer, extra: Integer) -> Integer
    ensure result == 2 * weight
    body weight
",
    );
    let bad_sig = axiom(&[
        "test",
        changed.to_str().unwrap(),
        "--replay",
        &token,
        "--format=json",
    ]);
    assert_eq!(bad_sig.status.code(), Some(2), "{}", stderr_text(&bad_sig));
    assert!(
        stdout_text(&bad_sig).contains("AX5201"),
        "{}",
        stdout_text(&bad_sig)
    );
}

#[test]
fn replay_inputs_reports_held_invalid_and_precondition_codes() {
    let temp = Temp::new();
    let path = temp.write(
        "inputs.ax",
        "\
entry fn good(x: Integer[1..10]) -> Integer
    require x > 2
    ensure result == x
    body x
",
    );
    let p = path.to_str().unwrap();
    let held = axiom(&[
        "test",
        p,
        "--replay-inputs",
        r#"{"symbol":"good","obligation":"Postcondition","inputs":{"x":"5"}}"#,
        "--format=json",
    ]);
    assert!(held.status.success(), "{}", stderr_text(&held));
    let hdoc = json(&held);
    assert_eq!(
        json_str(obj(&arr(obj(&hdoc, "results"))[0], "verdict")),
        "held"
    );

    let domain = axiom(&[
        "test",
        p,
        "--replay-inputs",
        r#"{"symbol":"good","inputs":{"x":"0"}}"#,
        "--format=json",
    ]);
    assert_eq!(domain.status.code(), Some(2), "{}", stderr_text(&domain));
    assert!(stdout_text(&domain).contains("AX5201"));

    let requires = axiom(&[
        "test",
        p,
        "--replay-inputs",
        r#"{"symbol":"good","inputs":{"x":"2"}}"#,
        "--format=json",
    ]);
    assert_eq!(
        requires.status.code(),
        Some(3),
        "{}",
        stderr_text(&requires)
    );
    let req_doc = json(&requires);
    assert_eq!(json_str(obj(&req_doc, "status")), "invalid");

    let malformed = axiom(&["test", p, "--replay", "axr1.!!!", "--format=json"]);
    assert_eq!(
        malformed.status.code(),
        Some(2),
        "{}",
        stderr_text(&malformed)
    );
    assert!(stdout_text(&malformed).contains("AX5201"));
}

#[test]
fn smt_counterexample_replays_and_agrees_with_evaluator() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let path = temp.write(
        "smt_bad.ax",
        "\
entry fn cost(weight: Integer[1..1000000]) -> Integer
    ensure result == 2 * weight
    body weight
",
    );
    let p = path.to_str().unwrap();
    let checked = axiom(&["check", p, "--z3", &z3, "--no-cache", "--format=json"]);
    assert_eq!(checked.status.code(), Some(1), "{}", stderr_text(&checked));
    let doc = json(&checked);
    let diagnostic = &arr(obj(&doc, "diagnostics"))[0];
    let inputs = obj(obj(diagnostic, "counterexample"), "inputs");
    let weight = json_str(obj(inputs, "weight")).to_string();
    assert!(!weight.is_empty());
    let replay = format!(
        "{{\"symbol\":\"cost\",\"obligation\":\"Postcondition\",\"inputs\":{{\"weight\":\"{weight}\"}}}}"
    );
    let out = axiom(&[
        "test",
        p,
        "--z3",
        &z3,
        "--replay-inputs",
        &replay,
        "--format=json",
    ]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr_text(&out));
    let rdoc = json(&out);
    let result = &arr(obj(&rdoc, "results"))[0];
    assert_eq!(json_str(obj(result, "verdict")), "refuted");
    assert!(matches!(obj(result, "confirmed"), Json::Bool(true)));
    assert!(!stdout_text(&out).contains("AX5000"));

    let good = temp.write(
        "smt_good.ax",
        "\
entry fn double(x: Integer[0..1000000]) -> Integer
    ensure result == 2 * x
    body 2 * x
",
    );
    let ok = axiom(&[
        "test",
        good.to_str().unwrap(),
        "--z3",
        &z3,
        "--seed",
        "9",
        "--trials",
        "3",
        "--format=json",
    ]);
    assert!(ok.status.success(), "{}", stderr_text(&ok));
    assert_eq!(json_str(obj(&json(&ok), "status")), "passed");
}

#[test]
fn smt_and_evaluator_disagreement_is_internal_error() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    // text_index_of is uninterpreted in SMT with only bounds, so SMT may refute
    // the concrete equality while the semantic evaluator confirms it.
    let path = temp.write(
        "disagree.ax",
        "\
entry fn probe() -> Integer
    ensure text_index_of(\"abc\", \"z\") == -1
    body 1
",
    );
    let p = path.to_str().unwrap();
    let checked = axiom(&["check", p, "--z3", &z3, "--no-cache", "--format=json"]);
    assert_eq!(checked.status.code(), Some(1), "{}", stderr_text(&checked));
    let out = axiom(&[
        "test",
        p,
        "--z3",
        &z3,
        "--replay-inputs",
        r#"{"symbol":"probe","obligation":"Postcondition","inputs":{}}"#,
        "--format=json",
    ]);
    assert_eq!(out.status.code(), Some(4), "{}", stderr_text(&out));
    let text = stdout_text(&out);
    assert!(text.contains("AX5000"), "{text}");
    assert!(text.contains("\"kind\":\"Internal\""), "{text}");
}
