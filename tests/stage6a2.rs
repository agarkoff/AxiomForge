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
            "axiom-stage6a2-{}-{}",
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
fn run(path: &Path) -> Output {
    Command::new(path).output().unwrap()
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
fn structural_equality_contracts_and_runtime() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
record Point {
    x: Integer,
    y: Integer
}

enum Shape {
    Dot,
    Line(Point, Point)
}

fn point_eq(a: Point, b: Point) -> Bool
    ensure result == (a.x == b.x and a.y == b.y)
    body a == b

fn point_ne(a: Point, b: Point) -> Bool
    ensure result == (a.x != b.x or a.y != b.y)
    body a != b

fn shape_eq_via_match(a: Shape, b: Shape) -> Bool
    ensure result == match a {
        Dot => match b {
            Dot => true,
            Line(u, v) => false
        },
        Line(p, q) => match b {
            Dot => false,
            Line(r, s) => p == r and q == s
        }
    }
    body a == b

fn option_eq_via_match(a: Option<Integer>, b: Option<Integer>) -> Bool
    ensure result == match a {
        Some(x) => match b {
            Some(y) => x == y,
            None => false
        },
        None => match b {
            Some(other) => false,
            None => true
        }
    }
    body a == b

fn result_eq_via_match(a: Result<Json, Text>, b: Result<Json, Text>) -> Bool
    ensure result == match a {
        Ok(x) => match b {
            Ok(y) => x == y,
            Err(other) => false
        },
        Err(x) => match b {
            Ok(other) => false,
            Err(y) => x == y
        }
    }
    body a == b

fn json_roundtrip(j: Json) -> Bool
    ensure result == true
    body json_parse(json_encode(j)) == Ok(j)

fn list_reflexive(xs: List<Integer>) -> Bool
    ensure result == true
    body xs == xs

fn map_reflexive(m: Map<Text, Integer>) -> Bool
    ensure result == true
    body m == m

entry proc main()
    effects console
    ensure true
{
    let p1: Point = Point { x: 1, y: 2 };
    let p2: Point = Point { x: 1, y: 2 };
    let p3: Point = Point { x: 1, y: 3 };
    call println_bool(point_eq(p1, p2));
    call println_bool(point_ne(p1, p3));

    let s1: Shape = Shape::Line(p1, p3);
    let s2: Shape = Shape::Line(p2, Point { x: 1, y: 3 });
    call println_bool(shape_eq_via_match(s1, s2));
    call println_bool(s1 == Shape::Dot);

    let o1: Option<Integer> = Some(7);
    let o2: Option<Integer> = Some(7);
    let o3: Option<Integer> = None;
    call println_bool(option_eq_via_match(o1, o2));
    call println_bool(o1 == o3);

    let r1: Result<Json, Text> = Ok(Json::Int(5));
    let r2: Result<Json, Text> = Ok(Json::Int(5));
    let r3: Result<Json, Text> = Err(\"bad\");
    call println_bool(result_eq_via_match(r1, r2));
    call println_bool(r1 == r3);

    let xs1: List<Integer> = list_append(list_singleton(1), list_singleton(2));
    let xs2: List<Integer> = list_prepend(1, list_singleton(2));
    let xs3: List<Integer> = list_append(list_singleton(2), list_singleton(1));
    call println_bool(xs1 == xs2);
    call println_bool(xs1 == xs3);
    call println_bool(list_reflexive(xs1));

    let m1: Map<Text, Integer> = map_put(
        map_put(map_empty(), \"a\", 1),
        \"b\",
        2
    );
    let m2: Map<Text, Integer> = map_put(
        map_put(map_empty(), \"b\", 2),
        \"a\",
        1
    );
    let m3: Map<Text, Integer> = map_put(m1, \"a\", 9);
    call println_bool(m1 == m2);
    call println_bool(m1 == m3);
    call println_bool(map_reflexive(m1));

    let pts1: Map<Text, Point> = map_put(map_empty(), \"p\", p1);
    let pts2: Map<Text, Point> = map_put(map_empty(), \"p\", p2);
    call println_bool(pts1 == pts2);

    let arr1: List<Json> = list_append(list_singleton(Json::Int(1)), list_singleton(Json::Bool(true)));
    let arr2: List<Json> = list_append(list_singleton(Json::Int(1)), list_singleton(Json::Bool(true)));
    let obj1: Json = Json::Object(map_put(
        map_put(map_empty(), \"a\", Json::Int(1)),
        \"b\",
        Json::Array(arr1)
    ));
    let obj2: Json = Json::Object(map_put(
        map_put(map_empty(), \"b\", Json::Array(arr2)),
        \"a\",
        Json::Int(1)
    ));
    call println_bool(obj1 == obj2);
    call println_bool(json_roundtrip(obj1));

    let h1: Map<Text, Text> = map_put(
        map_put(map_empty(), \"X-A\", \"1\"),
        \"X-B\",
        \"2\"
    );
    let h2: Map<Text, Text> = map_put(
        map_put(map_empty(), \"X-B\", \"2\"),
        \"X-A\",
        \"1\"
    );
    let req1: HttpRequest = HttpRequest {
        method: \"GET\",
        path: \"/deposits\",
        query: \"\",
        headers: h1,
        body: \"\"
    };
    let req2: HttpRequest = HttpRequest {
        method: \"GET\",
        path: \"/deposits\",
        query: \"\",
        headers: h2,
        body: \"\"
    };
    call println_bool(req1 == req2);
    let resp1: HttpResponse = HttpResponse { status: 200, headers: h1, body: \"ok\" };
    let resp2: HttpResponse = HttpResponse { status: 200, headers: h2, body: \"ok\" };
    call println_bool(resp1 == resp2);
}
";
    let checked = check_source(&temp, "equality", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    for symbol in [
        "point_eq: verified",
        "point_ne: verified",
        "shape_eq_via_match: verified",
        "option_eq_via_match: verified",
        "result_eq_via_match: verified",
        "json_roundtrip: verified",
        "list_reflexive: verified",
        "map_reflexive: verified",
    ] {
        assert!(summary.contains(symbol), "missing {symbol}: {summary}");
    }

    let exe = compile_source(&temp, "equality", source, &z3);
    let out = run(&exe);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "true\ntrue\ntrue\nfalse\ntrue\nfalse\ntrue\nfalse\ntrue\nfalse\ntrue\ntrue\nfalse\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue"
    );
}

#[test]
fn structural_equality_type_errors() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "array_equality",
            "fn bad(a: Array<Integer>, b: Array<Integer>) -> Bool\n    ensure result == true\n    body a == b\n",
            "equality expects matching scalar or structural types",
        ),
        (
            "slice_equality",
            "fn bad(a: Array<Integer>, b: Array<Integer>) -> Bool\n    ensure result == true\n    body slice(a, 0, 1) == slice(b, 0, 1)\n",
            "equality expects matching scalar or structural types",
        ),
        (
            "mismatched_structural",
            "record P { x: Integer }\nfn bad(a: P, b: Text) -> Bool\n    ensure result == true\n    body a == b\n",
            "equality expects matching scalar or structural types",
        ),
    ];
    for (name, source, needle) in cases {
        let out = check_source(&temp, name, source, &z3);
        assert!(!out.status.success(), "{name}: unexpectedly accepted");
        let err = stderr_text(&out);
        assert!(err.contains(needle), "{name}: {err}");
    }
}

#[test]
fn broken_structural_equality_contract_is_rejected() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
record Point {
    x: Integer,
    y: Integer
}

fn bad(a: Point, b: Point) -> Bool
    ensure result == (a.x == b.x and a.y == b.y)
    body a != b
";
    let out = check_source(&temp, "bad_equality", source, &z3);
    assert!(
        !out.status.success(),
        "broken equality contract must not verify: {}",
        stdout_text(&out)
    );
}
