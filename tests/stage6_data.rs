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
            "axiom-stage6-data-{}-{}",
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
fn run(path: &Path, args: &[&str]) -> Output {
    Command::new(path).args(args).output().unwrap()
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
fn text_split_join_find_and_number_parsing() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
fn join_roundtrip(s: Text, sep: Text) -> Text
    ensure result == s
    body join(split(s, sep), sep)

fn split_nonempty(s: Text, sep: Text) -> Integer
    ensure result == length(split(s, sep))
    ensure result >= 1
    body length(split(s, sep))

fn find_bounds(s: Text, p: Text) -> Integer
    ensure result == text_index_of(s, p)
    ensure result >= -1
    ensure result <= length(s)
    body text_index_of(s, p)

fn ends_with_check(s: Text, suffix: Text) -> Bool
    ensure result == ends_with(s, suffix)
    body ends_with(s, suffix)

entry proc main()
    effects console
    ensure true
{
    let parts: List<Text> = split(\"a,b,,c\", \",\");
    call println(join(parts, \"|\"));
    call println_int(length(parts));
    let empty_sep: List<Text> = split(\"abc\", \"\");
    call println(join(empty_sep, \":\"));
    call println_int(length(empty_sep));
    let empty_parts: List<Text> = split(\"\", \",\");
    call println_int(length(empty_parts));
    call println_int(text_index_of(\"héllo hé\", \"é\"));
    call println_int(text_index_of(\"héllo\", \"zzz\"));
    call println_int(text_index_of(\"abc\", \"\"));
    call println_bool(ends_with(\"héllo\", \"lo\"));
    call println_bool(ends_with(\"héllo\", \"xyz\"));
    let parsed: Result<Integer, Text> = parse_int(\"123456789012345678901234567890\");
    call println(match parsed {
        Ok(value) => int_to_text(value),
        Err(message) => \"ERR:\" + message
    });
    let invalid: Result<Integer, Text> = parse_int(\"12x\");
    call println(if length(match invalid {
        Ok(_) => \"ok\",
        Err(message) => message
    }) > 0 then \"rejected\" else \"empty\");
}
";
    let checked = check_source(&temp, "text_data", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(summary.contains("join_roundtrip: verified"), "{summary}");
    assert!(summary.contains("split_nonempty: verified"), "{summary}");
    assert!(summary.contains("find_bounds: verified"), "{summary}");
    let exe = compile_source(&temp, "text_data", source, &z3);
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "a|b||c\n4\nabc\n1\n1\n1\n-1\n0\ntrue\nfalse\n123456789012345678901234567890\nrejected"
    );
}

#[test]
fn list_and_map_contracts_runtime_and_loop_copies() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
fn list_prepend_length(x: Integer, xs: List<Integer>) -> Integer
    ensure result == length(xs) + 1
    body length(list_prepend(x, xs))

fn list_append_length(a: List<Integer>, b: List<Integer>) -> Integer
    ensure result == length(a) + length(b)
    body length(list_append(a, b))

fn list_prepend_first(x: Integer, xs: List<Integer>) -> Integer
    ensure result == x
    body list_prepend(x, xs)[0]

fn list_append_left(a: List<Integer>, b: List<Integer>, i: Integer) -> Integer
    require 0 <= i and i < length(a)
    ensure result == a[i]
    body list_append(a, b)[i]

fn map_put_get(m: Map<Text, Integer>, k: Text, v: Integer) -> Option<Integer>
    ensure match result {
        Some(got) => got == v,
        None => false
    }
    body map_get(map_put(m, k, v), k)

fn map_put_contains(m: Map<Text, Integer>, k: Text, v: Integer) -> Bool
    ensure result == true
    body map_contains(map_put(m, k, v), k)

fn map_put_new_size(m: Map<Text, Integer>, k: Text, v: Integer) -> Integer
    require not map_contains(m, k)
    ensure result == map_size(m) + 1
    body map_size(map_put(m, k, v))

fn map_key_preserved(m: Map<Integer, Text>, k1: Integer, k2: Integer, v: Text) -> Bool
    require k1 != k2
    ensure result == true
    body match map_get(map_put(m, k1, v), k2) {
        Some(got) => match map_get(m, k2) {
            Some(previous) => got == previous,
            None => false
        },
        None => match map_get(m, k2) {
            Some(_) => false,
            None => true
        }
    }

entry proc main()
    effects console
    ensure true
{
    let empty: List<Integer> = list_empty();
    let one: List<Integer> = list_singleton(7);
    let xs: List<Integer> = list_prepend(1, list_prepend(2, list_singleton(3)));
    let ys: List<Integer> = list_append(xs, one);
    call println_int(length(empty));
    call println_int(length(xs));
    call println_int(xs[0]);
    call println_int(xs[2]);
    call println_int(ys[3]);
    call println_int(list_append_length(xs, ys));

    var growing: List<Text> := list_singleton(\"a\");
    var i: Integer := 0;
    while i < 3
        invariant length(growing) == i + 1
    {
        growing := list_append(growing, list_singleton(\"x\"));
        i := i + 1;
    }
    call println(join(growing, \",\"));

    let m: Map<Text, Integer> = map_put(map_put(map_empty(), \"a\", 1), \"b\", 2);
    let updated: Map<Text, Integer> = map_put(m, \"a\", 5);
    call println_int(map_size(m));
    call println_int(map_size(updated));
    let got_b: Option<Integer> = map_get(updated, \"b\");
    call println_int(match got_b {
        Some(value) => value,
        None => -1
    });
    let missing: Option<Integer> = map_get(updated, \"zzz\");
    call println(if match missing {
        Some(_) => false,
        None => true
    } then \"missing\" else \"present\");
    call println_bool(map_contains(updated, \"a\"));
    call println_bool(map_contains(updated, \"zzz\"));

    let ints: Map<Integer, Text> = map_put(
        map_put(map_empty(), 1, \"one\"),
        -2,
        \"minus\"
    );
    call println(match map_get(ints, -2) {
        Some(value) => value,
        None => \"none\"
    });
    let bools: Map<Bool, Integer> = map_put(
        map_put(map_empty(), false, 10),
        true,
        20
    );
    call println_int(map_size(bools));
    call println_int(match map_get(bools, false) {
        Some(value) => value,
        None => -1
    });

    var slot: Map<Text, Integer> := map_put(map_empty(), \"a\", 0);
    var k: Integer := 0;
    while k < 3
        invariant map_size(slot) == 1
        invariant map_contains(slot, \"a\")
    {
        slot := map_put(slot, \"a\", k + 1);
        k := k + 1;
    }
    call println_int(match map_get(slot, \"a\") {
        Some(value) => value,
        None => -1
    });
    call println_int(map_size(slot));
}
";
    let checked = check_source(&temp, "list_map", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(
        summary.contains("list_prepend_length: verified"),
        "{summary}"
    );
    assert!(summary.contains("map_put_get: verified"), "{summary}");
    assert!(summary.contains("map_put_new_size: verified"), "{summary}");
    let exe = compile_source(&temp, "list_map", source, &z3);
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "0\n3\n1\n3\n7\n7\na,x,x,x\n2\n2\n2\nmissing\ntrue\nfalse\nminus\n2\n10\n3\n1"
    );
}

#[test]
fn set_contracts_runtime_and_loop_copies() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
fn set_insert_contains(s: Set<Text>, x: Text) -> Bool
    ensure result == true
    body set_contains(set_insert(s, x), x)

fn set_insert_new_size(s: Set<Text>, x: Text) -> Integer
    require not set_contains(s, x)
    ensure result == set_size(s) + 1
    body set_size(set_insert(s, x))

fn set_insert_idempotent_size(s: Set<Integer>, x: Integer) -> Integer
    ensure result == set_size(set_insert(s, x))
    body set_size(set_insert(set_insert(s, x), x))

fn set_remove_contains(s: Set<Integer>, x: Integer) -> Bool
    ensure result == false
    body set_contains(set_remove(s, x), x)

fn set_remove_preserves_other(s: Set<Integer>, x: Integer, y: Integer) -> Bool
    require x != y
    ensure result == true
    body set_contains(set_remove(s, x), y) == set_contains(s, y)

fn set_remove_size_if_present(s: Set<Integer>, x: Integer) -> Integer
    require set_contains(s, x)
    ensure result == set_size(s) - 1
    body set_size(set_remove(s, x))

fn set_remove_absent_size(s: Set<Text>, x: Text) -> Integer
    require not set_contains(s, x)
    ensure result == set_size(s)
    body set_size(set_remove(s, x))

fn set_bool_key_size(s: Set<Bool>, b: Bool) -> Integer
    ensure result == set_size(set_insert(s, b))
    body set_size(set_insert(set_insert(s, b), b))

entry proc main()
    effects console
    ensure true
{
    let empty: Set<Text> = set_empty();
    let tags: Set<Text> = set_insert(set_insert(set_insert(empty, \"alpha\"), \"beta\"), \"alpha\");
    call println_int(set_size(tags));
    call println_bool(set_contains(tags, \"alpha\"));
    call println_bool(set_contains(tags, \"gamma\"));
    let trimmed: Set<Text> = set_remove(tags, \"alpha\");
    call println_int(set_size(trimmed));
    call println_bool(set_contains(trimmed, \"alpha\"));
    call println_bool(set_contains(trimmed, \"beta\"));
    let untouched: Set<Text> = set_remove(trimmed, \"missing\");
    call println_int(set_size(untouched));

    let ints: Set<Integer> = set_insert(set_insert(set_empty(), -2), 1);
    call println_int(set_size(ints));
    call println_bool(set_contains(ints, -2));
    call println_bool(set_contains(ints, -1));
    let ints2: Set<Integer> = set_remove(ints, -2);
    call println_int(set_size(ints2));

    let bools: Set<Bool> = set_insert(set_insert(set_empty(), true), false);
    call println_int(set_size(bools));
    call println_bool(set_contains(bools, false));

    var slot: Set<Integer> := set_insert(set_empty(), 1);
    var k: Integer := 0;
    while k < 3
        invariant set_size(slot) == 1
        invariant set_contains(slot, 1)
    {
        slot := set_insert(slot, 1);
        k := k + 1;
    }
    call println_int(set_size(slot));
    call println_bool(set_contains(slot, 1));
}
";
    let checked = check_source(&temp, "set_data", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(
        summary.contains("set_insert_new_size: verified"),
        "{summary}"
    );
    assert!(
        summary.contains("set_remove_preserves_other: verified"),
        "{summary}"
    );
    let exe = compile_source(&temp, "set_data", source, &z3);
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "2\ntrue\nfalse\n1\nfalse\ntrue\n1\n2\ntrue\nfalse\n1\n2\ntrue\n1\ntrue"
    );

    let broken = "\
entry proc bad()
    effects console
    ensure true
{
    let s: Set<Integer> = set_insert(set_insert(set_empty(), 1), 1);
    assert set_size(s) == 2;
    call println_int(set_size(s));
}
";
    let out = check_source(&temp, "broken_set", broken, &z3);
    assert!(!out.status.success(), "broken Set assertion accepted");

    let test_src = temp.file("set_contracts.ax");
    fs::write(
        &test_src,
        "\
fn set_insert_contains(s: Set<Text>, x: Text) -> Bool
    ensure result == true
    body set_contains(set_insert(s, x), x)

fn set_remove_preserves_other(s: Set<Integer>, x: Integer, y: Integer) -> Bool
    require x != y
    ensure result == true
    body set_contains(set_remove(s, x), y) == set_contains(s, y)
",
    )
    .unwrap();
    let out = axiom(&[
        "test",
        test_src.to_str().unwrap(),
        "--z3",
        &z3,
        "--seed",
        "7",
        "--trials",
        "20",
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let report = stdout_text(&out);
    assert!(report.contains("0 refuted"), "{report}");
}

#[test]
fn set_equality_and_order_contracts() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
const SET0: Set<Integer> = set_empty()
const SET1: Set<Integer> = set_insert(SET0, 1)
const SET12: Set<Integer> = set_insert(SET1, 2)
const SET21: Set<Integer> = set_insert(set_insert(SET0, 2), 1)

fn set_order_irrelevant() -> Bool
    ensure result == true
    body SET12 == SET21

fn set_insert_commutes(a: Set<Integer>, x: Integer, y: Integer) -> Bool
    ensure result == true
    body set_insert(set_insert(a, x), y) == set_insert(set_insert(a, y), x)

fn set_insert_after_remove(a: Set<Text>, x: Text) -> Bool
    ensure result == true
    body set_insert(set_remove(a, x), x) == set_insert(a, x)

fn set_without_element(a: Set<Text>, x: Text) -> Bool
    ensure result == true
    body set_remove(set_insert(a, x), x) == set_remove(a, x)

fn set_equal_same_size(a: Set<Integer>, b: Set<Integer>) -> Integer
    require a == b
    ensure result == set_size(a)
    body set_size(b)

fn set_order_laws(a: Set<Integer>, b: Set<Integer>, c: Set<Integer>) -> Bool
    ensure result == true
    body (not (a < a)) and (a <= b or b < a) and (not (a < b and b < a)) and (not (a < b and b < c) or a < c) and ((a <= b and b <= a) == (a == b))

fn set_empty_least() -> Bool
    ensure result == true
    body SET0 < SET1 and SET0 <= SET12 and not (SET1 < SET0)

fn set_equal_order_zero(a: Set<Integer>, b: Set<Integer>) -> Bool
    require a == b
    ensure result == true
    body not (a < b) and not (b < a) and a <= b

fn set_reordered_equal() -> Bool
    ensure result == true
    body SET12 == SET21 and not (SET12 < SET21) and not (SET21 < SET12)

entry proc main()
    effects console
    ensure true
{
    call println_bool(SET12 == SET21);
    call println_bool(SET12 < SET21);
    call println_bool(SET0 < SET1);
    let a: Set<Integer> = set_insert(set_insert(set_empty(), 1), 2);
    let b: Set<Integer> = set_insert(set_insert(set_empty(), 2), 1);
    call println_bool(a == b);
    call println_bool(a <= b);
}
";
    let checked = check_source(&temp, "set_eq", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    for name in [
        "set_order_irrelevant",
        "set_insert_commutes",
        "set_insert_after_remove",
        "set_without_element",
        "set_equal_same_size",
        "set_order_laws",
        "set_empty_least",
        "set_equal_order_zero",
        "set_reordered_equal",
    ] {
        assert!(summary.contains(&format!("{name}: verified")), "{name}: {summary}");
    }
    let exe = compile_source(&temp, "set_eq", source, &z3);
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "true\nfalse\ntrue\ntrue\ntrue"
    );

    let broken = "\
entry proc bad()
    effects console
    ensure true
{
    let a: Set<Integer> = set_insert(set_insert(set_empty(), 1), 2);
    let b: Set<Integer> = set_insert(set_insert(set_empty(), 2), 1);
    assert a != b;
    call println_bool(a == b);
}
";
    let out = check_source(&temp, "broken_set_eq", broken, &z3);
    assert!(!out.status.success(), "broken Set equality assertion accepted");
}

#[test]
fn json_contracts_parse_encode_errors_and_protocol_records() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
fn parse_encoded_is_ok(j: Json) -> Bool
    ensure result == true
    body match json_parse(json_encode(j)) {
        Ok(parsed) => json_encode(parsed) == json_encode(j),
        Err(message) => false
    }

fn parse_never_silent(s: Text) -> Bool
    ensure result == true
    body match json_parse(s) {
        Ok(_) => true,
        Err(message) => length(message) > 0
    }

fn render_parts(j: Json) -> Text
    ensure result == match j {
        Null => \"null\",
        Bool(_) => \"bool\",
        Int(_) => \"int\",
        Text(_) => \"text\",
        Array(_) => \"array\",
        Object(_) => \"object\",
        Decimal(_) => \"decimal\"
    }
    body match j {
        Null => \"null\",
        Bool(_) => \"bool\",
        Int(_) => \"int\",
        Text(_) => \"text\",
        Array(_) => \"array\",
        Object(_) => \"object\",
        Decimal(_) => \"decimal\"
    }

entry proc main()
    effects console
    ensure true
{
    let items: List<Json> = list_append(
        list_append(list_singleton(Json::Null), list_singleton(Json::Bool(true))),
        list_singleton(Json::Int(-123456789012345678901234567890))
    );
    let obj: Json = Json::Object(map_put(
        map_put(
            map_put(map_empty(), \"name\", Json::Text(\"de\\\"pos\\\\it\\n\")),
            \"items\",
            Json::Array(items)
        ),
        \"ok\",
        Json::Bool(false)
    ));
    let encoded: Text = json_encode(obj);
    call println(encoded);

    let parsed: Result<Json, Text> = json_parse(\"{\\\"a\\\":1,\\\"b\\\":[true,false,null,\\\"x\\\"],\\\"c\\\":{\\\"k\\\":\\\"v\\\"}}\");
    call println(match parsed {
        Ok(value) => json_encode(value),
        Err(message) => \"ERR:\" + message
    });
    let duplicate: Result<Json, Text> = json_parse(\"{\\\"a\\\":1,\\\"a\\\":2}\");
    call println(match duplicate {
        Ok(value) => json_encode(value),
        Err(message) => \"ERR:\" + message
    });
    let escapes: Result<Json, Text> = json_parse(\"\\\"\\\\\\\"\\\\\\\\\\\\/\\\\b\\\\f\\\\n\\\\r\\\\t\\\\u0041\\\\u00e9\\\\ud83d\\\\ude00\\\"\");
    call println(match escapes {
        Ok(value) => json_encode(value),
        Err(message) => \"ERR:\" + message
    });
    let big: Result<Json, Text> = json_parse(\"1234567890123456789012345678901234567890\");
    call println(match big {
        Ok(value) => json_encode(value),
        Err(message) => \"ERR:\" + message
    });
    let bad1: Result<Json, Text> = json_parse(\"\");
    call println(match bad1 {
        Ok(_) => \"unexpected\",
        Err(message) => if length(message) > 0 then \"rejected\" else \"empty\"
    });
    let bad2: Result<Json, Text> = json_parse(\"{\\\"a\\\":}\");
    call println(match bad2 {
        Ok(_) => \"unexpected\",
        Err(message) => \"rejected\"
    });
    let bad3: Result<Json, Text> = json_parse(\"[1,]\");
    call println(match bad3 {
        Ok(_) => \"unexpected\",
        Err(message) => \"rejected\"
    });
    let bad4: Result<Json, Text> = json_parse(\"1.\");
    call println(match bad4 {
        Ok(_) => \"unexpected\",
        Err(message) => \"rejected\"
    });
    let bad5: Result<Json, Text> = json_parse(\"\\\"abc\");
    call println(match bad5 {
        Ok(_) => \"unexpected\",
        Err(message) => \"rejected\"
    });
    let bad_obj: Result<Json, Text> = json_parse(\"01\");
    call println(match bad_obj {
        Ok(_) => \"unexpected\",
        Err(message) => \"rejected\"
    });
    let bad_surrogate: Result<Json, Text> = json_parse(\"\\\"\\\\uD800\\\"\");
    call println(match bad_surrogate {
        Ok(_) => \"unexpected\",
        Err(message) => \"rejected\"
    });
    call println(render_parts(Json::Text(\"x\")));
    call println(render_parts(Json::Array(list_singleton(Json::Null))));
    call println(render_parts(Json::Object(map_empty())));

    var carried: Json := Json::Text(\"start\");
    var step: Integer := 0;
    while step < 3
        invariant step >= 0
    {
        carried := Json::Array(list_singleton(carried));
        step := step + 1;
    }
    call println(json_encode(carried));

    let req: HttpRequest = HttpRequest {
        method: \"POST\",
        path: \"/deposits\",
        query: \"dry=1\",
        headers: map_put(map_empty(), \"Content-Type\", \"application/json\"),
        body: text_to_bytes(encoded)
    };
    let resp: HttpResponse = HttpResponse {
        status: 201,
        headers: map_put(map_empty(), \"Location\", \"/deposits/1\"),
        body: text_to_bytes(req.path)
    };
    call println(req.method + \" \" + req.path + \"?\" + req.query);
    call println(match map_get(req.headers, \"Content-Type\") {
        Some(value) => value,
        None => \"none\"
    });
    call println_int(resp.status);
    call println(match bytes_to_text(resp.body) {
        Ok(text) => text,
        Err(_) => \"invalid\"
    });
    call println(match map_get(resp.headers, \"Location\") {
        Some(value) => value,
        None => \"none\"
    });
}
";
    let checked = check_source(&temp, "json_http", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    assert!(
        summary.contains("parse_encoded_is_ok: verified"),
        "{summary}"
    );
    assert!(
        summary.contains("parse_never_silent: verified"),
        "{summary}"
    );
    assert!(summary.contains("render_parts: verified"), "{summary}");
    let exe = compile_source(&temp, "json_http", source, &z3);
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        concat!(
            "{\"items\":[null,true,-123456789012345678901234567890],\"name\":\"de\\\"pos\\\\it\\n\",\"ok\":false}\n",
            "{\"a\":1,\"b\":[true,false,null,\"x\"],\"c\":{\"k\":\"v\"}}\n",
            "{\"a\":2}\n",
            "\"\\\"\\\\/\\b\\f\\n\\r\\tAé😀\"\n",
            "1234567890123456789012345678901234567890\n",
            "rejected\nrejected\nrejected\nrejected\nrejected\nrejected\nrejected\ntext\narray\nobject\n",
            "[[[\"start\"]]]\n",
            "POST /deposits?dry=1\n",
            "application/json\n",
            "201\n",
            "/deposits\n",
            "/deposits/1"
        )
    );
}

#[test]
fn builtin_http_records_enforce_invariants() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let bad_response = "\
entry proc bad()
    effects console
    ensure true
{
    let resp: HttpResponse = HttpResponse {
        status: 99,
        headers: map_empty(),
        body: text_to_bytes(\"\")
    };
    call println_int(resp.status);
}
";
    let out = check_source(&temp, "bad_response", bad_response, &z3);
    assert!(
        !out.status.success(),
        "invalid HttpResponse status accepted"
    );
    let err = stderr_text(&out);
    assert!(
        err.contains("counterexample") || err.contains("domain"),
        "{err}"
    );
    let bad_request = "\
entry proc bad()
    effects console
    ensure true
{
    let req: HttpRequest = HttpRequest {
        method: \"\",
        path: \"/\",
        query: \"\",
        headers: map_empty(),
        body: text_to_bytes(\"\")
    };
    call println(req.method);
}
";
    let out = check_source(&temp, "bad_request", bad_request, &z3);
    assert!(!out.status.success(), "invalid HttpRequest method accepted");
    let err = stderr_text(&out);
    assert!(
        err.contains("counterexample") || err.contains("domain"),
        "{err}"
    );
}

#[test]
fn type_errors_for_new_data_features() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let cases = [
        (
            "bad_map_key",
            "entry fn bad(m: Map<Array<Integer>, Integer>) -> Integer\n    ensure result == map_size(m)\n    body map_size(m)\n",
            "Map key must support structural equality",
        ),
        (
            "empty_list_context",
            "entry fn bad() -> Text\n    ensure result == \"\"\n    body if length(list_empty()) == 0 then \"\" else \"x\"\n",
            "List type annotation required for list_empty",
        ),
        (
            "empty_map_context",
            "entry fn bad() -> Integer\n    ensure result == 0\n    body map_size(map_empty())\n",
            "Map type annotation required for map_empty",
        ),
        (
            "bad_set_element",
            "entry fn bad(s: Set<List<Integer>>) -> Integer\n    ensure result == set_size(s)\n    body set_size(s)\n",
            "Set element must be Bool, Integer or Text",
        ),
        (
            "empty_set_context",
            "entry fn bad() -> Integer\n    ensure result == 0\n    body set_size(set_empty())\n",
            "Set type annotation required for set_empty",
        ),
        (
            "set_insert_type",
            "fn bad(s: Set<Integer>) -> Integer\n    ensure result == set_size(s)\n    body set_size(set_insert(s, \"x\"))\n",
            "set_insert type mismatch",
        ),
        (
            "set_contains_type",
            "fn bad(s: Set<Integer>) -> Bool\n    ensure result == false\n    body set_contains(s, \"x\")\n",
            "set_contains element type mismatch",
        ),
        (
            "json_encode_type",
            "entry fn bad() -> Text\n    ensure result == \"\"\n    body json_encode(1)\n",
            "json_encode expects Json",
        ),
        (
            "json_parse_type",
            "entry fn bad() -> Integer\n    ensure result == 0\n    body match json_parse(1) { Ok(_) => 1, Err(_) => 0 }\n",
            "json_parse expects Text",
        ),
        (
            "inexhaustive_json",
            "fn bad(j: Json) -> Integer\n    ensure result == 0\n    body match j { Int(v) => v }\n",
            "not exhaustive",
        ),
        (
            "list_prepend_type",
            "fn bad(xs: List<Integer>) -> Integer\n    ensure result == length(xs)\n    body length(list_prepend(\"x\", xs))\n",
            "type mismatch",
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
fn modules_import_constants_with_protocol_types() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let lib = "\
const PREFIX: Text = \"dep\"
const TAGS: List<Text> = list_singleton(\"core\")
const LIMITS: Map<Text, Integer> = map_put(map_empty(), \"max\", 10)
const BANNER: Json = Json::Object(map_put(map_empty(), \"name\", Json::Text(\"deposit\")))

record Box {
    label: Text,
    tags: List<Text>,
    limits: Map<Text, Integer>,
    payload: Json,
    invariant length(label) > 0
    invariant length(tags) >= 1
}

fn make_box(tag: Text) -> Box
    ensure true
    body Box {
        label: PREFIX,
        tags: list_prepend(tag, TAGS),
        limits: LIMITS,
        payload: BANNER
    }

fn box_payload_text(b: Box) -> Text
    ensure result == json_encode(b.payload)
    body json_encode(b.payload)
";
    let main = "\
import lib as l

entry fn main() -> Text
    ensure result == l.PREFIX + \":\" + int_to_text(length(l.TAGS)) + \":\" + int_to_text(map_size(l.LIMITS)) + \":\" + json_encode(l.BANNER) + \":\" + l.box_payload_text(l.make_box(\"x\"))
    body l.PREFIX + \":\" + int_to_text(length(l.TAGS)) + \":\" + int_to_text(map_size(l.LIMITS)) + \":\" + json_encode(l.BANNER) + \":\" + l.box_payload_text(l.make_box(\"x\"))
";
    fs::write(temp.file("lib.ax"), lib).unwrap();
    let main_path = temp.file("main.ax");
    fs::write(&main_path, main).unwrap();
    let exe = temp.file("modules_data.exe");
    let compiled = axiom(&[
        "compile",
        main_path.to_str().unwrap(),
        "--z3",
        &z3,
        "--no-synth",
        "--time-ms",
        "30000",
        "--out",
        exe.to_str().unwrap(),
    ]);
    assert!(compiled.status.success(), "{}", stderr_text(&compiled));
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "dep:1:1:{\"name\":\"deposit\"}:{\"name\":\"deposit\"}"
    );
}
