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
        body: text_to_bytes(\"\")
    };
    let req2: HttpRequest = HttpRequest {
        method: \"GET\",
        path: \"/deposits\",
        query: \"\",
        headers: h2,
        body: text_to_bytes(\"\")
    };
    call println_bool(req1 == req2);
    let resp1: HttpResponse = HttpResponse { status: 200, headers: h1, body: text_to_bytes(\"ok\") };
    let resp2: HttpResponse = HttpResponse { status: 200, headers: h2, body: text_to_bytes(\"ok\") };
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

#[test]
fn structural_ordering_contracts_and_runtime() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = r#"
record Point {
    x: Integer,
    y: Integer
}

enum Shape {
    Dot,
    Line(Point, Point),
    Circle(Point, Integer)
}

const L0: List<Integer> = list_empty()
const L1: List<Integer> = list_singleton(1)
const L2: List<Integer> = list_singleton(2)
const L12: List<Integer> = list_prepend(1, list_singleton(2))
const M0: Map<Text, Integer> = map_empty()
const M1: Map<Text, Integer> = map_put(M0, "a", 1)

fn point_lt(a: Point, b: Point) -> Bool
    ensure result == (a.x < b.x or (a.x == b.x and a.y < b.y))
    body a < b

fn point_ge(a: Point, b: Point) -> Bool
    ensure result == (a.x > b.x or (a.x == b.x and a.y >= b.y))
    body a >= b

fn point_irreflexive(a: Point) -> Bool
    ensure result == true
    body not (a < a) and a <= a

fn shape_lt_by_match(a: Shape, b: Shape) -> Bool
    ensure result == match a {
        Dot => match b { Dot => false, Line(r, s) => true, Circle(r, s) => true },
        Line(p, q) => match b {
            Dot => false,
            Line(r, s) => p < r or (p == r and q < s),
            Circle(r, s) => true
        },
        Circle(p, n) => match b {
            Dot => false,
            Line(r, s) => false,
            Circle(q, m) => p < q or (p == q and n < m)
        }
    }
    body a < b

fn option_lt_by_match(a: Option<Integer>, b: Option<Integer>) -> Bool
    ensure result == match a {
        None => match b { None => false, Some(y) => true },
        Some(x) => match b { None => false, Some(y) => x < y }
    }
    body a < b

fn result_lt_by_match(a: Result<Integer, Text>, b: Result<Integer, Text>) -> Bool
    ensure result == match a {
        Ok(x) => match b { Ok(y) => x < y, Err(e) => true },
        Err(e) => match b { Ok(y) => false, Err(f) => e < f }
    }
    body a < b

fn bool_order() -> Bool
    ensure result == true
    body false < true and not (true < false)

fn list_order_laws(a: List<Integer>, b: List<Integer>, c: List<Integer>) -> Bool
    ensure result == true
    body (not (a < a)) and (a <= b or b < a) and (not (a < b and b < a)) and (not (a < b and b < c) or a < c) and ((a <= b and b <= a) == (a == b))

fn list_constructor_order() -> Bool
    ensure result == true
    body L0 < L1 and L1 < L2 and L1 < L12

fn map_order_laws(a: Map<Text, Integer>, b: Map<Text, Integer>, c: Map<Text, Integer>) -> Bool
    ensure result == true
    body (not (a < a)) and (a <= b or b < a) and (not (a < b and b < a)) and (not (a < b and b < c) or a < c) and ((a <= b and b <= a) == (a == b))

fn map_empty_least() -> Bool
    ensure result == true
    body M0 < M1

fn json_order() -> Bool
    ensure result == true
    body Json::Null < Json::Bool(false) and Json::Bool(true) < Json::Int(1) and Json::Int(1) < Json::Int(2) and Json::Int(2) < Json::Text("a")

fn request_order(a: HttpRequest, b: HttpRequest) -> Bool
    ensure result == true
    body not (a < a) and (a <= b or b < a)

entry proc main()
    effects console
    ensure true
{
    let p1: Point = Point { x: 1, y: 2 };
    let p2: Point = Point { x: 1, y: 3 };
    let p3: Point = Point { x: 2, y: 0 };
    call println_bool(p1 < p2);
    call println_bool(p2 < p3);
    call println_bool(p2 > p1);
    call println_bool(p1 <= p1);
    call println_bool(p1 < p1);
    call println_bool(false < true);
    call println_bool(true <= false);

    let d: Shape = Shape::Dot;
    let l1: Shape = Shape::Line(p1, p2);
    let l2: Shape = Shape::Line(p1, p3);
    call println_bool(d < l1);
    call println_bool(l1 < l2);
    call println_bool(l2 < l1);
    call println_bool(d > l1);

    let n: Option<Integer> = None;
    let s1: Option<Integer> = Some(1);
    let s2: Option<Integer> = Some(2);
    call println_bool(n < s1);
    call println_bool(s1 < s2);
    call println_bool(s2 <= s1);
    call println_bool(n >= n);

    let r1: Result<Integer, Text> = Ok(1);
    let r2: Result<Integer, Text> = Ok(2);
    let r3: Result<Integer, Text> = Err("a");
    let r4: Result<Integer, Text> = Err("b");
    call println_bool(r1 < r2);
    call println_bool(r2 < r3);
    call println_bool(r3 < r4);
    call println_bool(r3 < r2);

    let e: List<Integer> = list_empty();
    let a1: List<Integer> = list_singleton(1);
    let a2: List<Integer> = list_singleton(2);
    let a12: List<Integer> = list_prepend(1, list_singleton(2));
    let a120: List<Integer> = list_append(a12, list_singleton(0));
    call println_bool(e < a1);
    call println_bool(a1 < a2);
    call println_bool(a1 < a12);
    call println_bool(a12 < a120);
    call println_bool(a120 > a12);
    call println_bool(e <= e);

    let m0: Map<Text, Integer> = map_empty();
    let m1: Map<Text, Integer> = map_put(map_put(map_empty(), "b", 2), "a", 1);
    let m2: Map<Text, Integer> = map_put(map_put(map_empty(), "a", 1), "b", 2);
    let m3: Map<Text, Integer> = map_put(map_put(map_empty(), "a", 1), "b", 3);
    let m4: Map<Text, Integer> = map_put(map_empty(), "a", 5);
    let m5: Map<Text, Integer> = map_put(map_empty(), "b", 0);
    let m6: Map<Text, Integer> = map_put(map_empty(), "a", 2);
    let m7: Map<Text, Integer> = map_put(map_empty(), "a", 1);
    call println_bool(m1 == m2);
    call println_bool(m1 < m2);
    call println_bool(m0 < m1);
    call println_bool(m1 < m3);
    call println_bool(m4 < m5);
    call println_bool(m6 > m7);
    call println_bool(m3 >= m3);

    let jn: Json = Json::Null;
    let jb1: Json = Json::Bool(false);
    let jb2: Json = Json::Bool(true);
    let ji1: Json = Json::Int(1);
    let ji2: Json = Json::Int(2);
    let jt: Json = Json::Text("a");
    let ja: Json = Json::Array(list_singleton(ji1));
    let jo: Json = Json::Object(map_put(map_empty(), "a", ji1));
    call println_bool(jn < jb1);
    call println_bool(jb2 < ji1);
    call println_bool(ji1 < ji2);
    call println_bool(ji2 < jt);
    call println_bool(jt < ja);
    call println_bool(ja < jo);
    call println_bool(ji2 > ji1);

    let h1: Map<Text, Text> = map_put(map_put(map_empty(), "X-A", "1"), "X-B", "2");
    let h2: Map<Text, Text> = map_put(map_put(map_empty(), "X-B", "2"), "X-A", "1");
    let q1: HttpRequest = HttpRequest { method: "GET", path: "/a", query: "", headers: h1, body: text_to_bytes("") };
    let q2: HttpRequest = HttpRequest { method: "GET", path: "/b", query: "", headers: h1, body: text_to_bytes("") };
    let q3: HttpRequest = HttpRequest { method: "POST", path: "/a", query: "", headers: h1, body: text_to_bytes("") };
    call println_bool(q1 < q2);
    call println_bool(q2 < q3);
    call println_bool(q1 < q3);
    let resp1: HttpResponse = HttpResponse { status: 200, headers: h1, body: text_to_bytes("ok") };
    let resp2: HttpResponse = HttpResponse { status: 201, headers: h2, body: text_to_bytes("ok") };
    call println_bool(resp1 < resp2);
    call println_bool(resp2 > resp1);
}
"#;
    let checked = check_source(&temp, "ordering", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    for symbol in [
        "point_lt: verified",
        "point_ge: verified",
        "point_irreflexive: verified",
        "shape_lt_by_match: verified",
        "option_lt_by_match: verified",
        "result_lt_by_match: verified",
        "bool_order: verified",
        "list_order_laws: verified",
        "list_constructor_order: verified",
        "map_order_laws: verified",
        "map_empty_least: verified",
        "json_order: verified",
        "request_order: verified",
    ] {
        assert!(summary.contains(symbol), "missing {symbol}: {summary}");
    }

    let exe = compile_source(&temp, "ordering", source, &z3);
    let out = run(&exe);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let expected = [
        true, true, true, true, false, true, false, true, true, false, false, true, true, false,
        true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
        true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    ];
    let expected_text = expected
        .iter()
        .map(|value| if *value { "true" } else { "false" })
        .collect::<Vec<_>>()
        .join("\n");
    assert_eq!(stdout_text(&out), expected_text);
}

#[test]
fn structural_ordering_type_errors() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "array_ordering",
            "fn bad(a: Array<Integer>, b: Array<Integer>) -> Bool\n    ensure result == true\n    body a < b\n",
            "comparison expects matching scalar or structural types",
        ),
        (
            "slice_ordering",
            "fn bad(a: Array<Integer>, b: Array<Integer>) -> Bool\n    ensure result == true\n    body slice(a, 0, 1) <= slice(b, 0, 1)\n",
            "comparison expects matching scalar or structural types",
        ),
        (
            "mismatched_ordering",
            "record P { x: Integer }\nfn bad(a: P, b: Text) -> Bool\n    ensure result == true\n    body a < b\n",
            "comparison expects matching scalar or structural types",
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
fn broken_structural_ordering_contract_is_rejected() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = r#"
record Point {
    x: Integer,
    y: Integer
}

fn bad(a: Point, b: Point) -> Bool
    ensure result == (a.y < b.y or (a.y == b.y and a.x < b.x))
    body a < b
"#;
    let out = check_source(&temp, "bad_ordering", source, &z3);
    assert!(
        !out.status.success(),
        "broken ordering contract must not verify: {}",
        stdout_text(&out)
    );
}
