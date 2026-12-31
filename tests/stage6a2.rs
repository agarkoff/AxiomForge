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
fn extended_list_contracts_runtime_and_sort() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
fn head_prepend(x: Integer, xs: List<Integer>) -> Option<Integer>
    ensure match result {
        Some(got) => got == x,
        None => false
    }
    body list_head(list_prepend(x, xs))

fn contains_prepend(x: Integer, xs: List<Integer>) -> Bool
    ensure result == true
    body list_contains(list_prepend(x, xs), x)

fn index_prepend(x: Integer, xs: List<Integer>) -> Integer
    ensure result == 0
    body list_index_of(list_prepend(x, xs), x)

fn tail_len(x: Integer, xs: List<Integer>) -> Integer
    ensure result == length(xs)
    body length(list_tail(list_prepend(x, xs)))

fn reverse_twice(xs: List<Integer>) -> Integer
    ensure result == length(xs)
    body length(list_reverse(list_reverse(xs)))

fn slice_length(a: List<Integer>, lo: Integer, hi: Integer) -> Integer
    require 0 <= lo and lo <= hi and hi <= length(a)
    ensure result == hi - lo
    body length(list_slice(a, lo, hi))

fn insert_length(xs: List<Integer>, i: Integer, x: Integer) -> Option<Integer>
    require 0 <= i and i <= length(xs)
    ensure match result {
        Some(n) => n == length(xs) + 1,
        None => false
    }
    body match list_insert(xs, i, x) {
        Some(ys) => Some(length(ys)),
        None => None
    }

fn remove_length(xs: List<Integer>, i: Integer) -> Option<Integer>
    require 0 <= i and i < length(xs)
    ensure match result {
        Some(n) => n == length(xs) - 1,
        None => false
    }
    body match list_remove(xs, i) {
        Some(ys) => Some(length(ys)),
        None => None
    }

fn sort_len(xs: List<Integer>) -> Integer
    ensure result == length(xs)
    body length(list_sort(xs))

fn sort_sorted(xs: List<Integer>, i: Integer, j: Integer) -> Bool
    require 0 <= i and i < j and j < length(xs)
    ensure result == true
    body list_sort(xs)[i] <= list_sort(xs)[j]

fn sorted_same_members(xs: List<Integer>, x: Integer) -> Bool
    ensure result == list_contains(xs, x)
    body list_contains(list_sort(xs), x)

fn arr_list_len(a: Array<Integer>) -> Integer
    ensure result == length(a)
    body length(array_to_list(a))

fn list_arr_len(xs: List<Integer>) -> Integer
    ensure result == length(xs)
    body length(list_to_array(xs))

fn arr_roundtrip(xs: List<Integer>) -> Integer
    ensure result == length(xs)
    body length(array_to_list(list_to_array(xs)))

entry proc main()
    effects console
    ensure true
{
    let xs: List<Integer> = list_prepend(3, list_prepend(1, list_prepend(2, list_empty())));
    call println_int(match list_head(xs) {
        Some(v) => v,
        None => -1
    });
    let tail: List<Integer> = list_tail(xs);
    let sorted: List<Integer> = list_sort(list_append(tail, list_singleton(9)));
    call println_int(sorted[0]);
    call println_int(sorted[1]);
    call println_int(sorted[2]);
    let rev: List<Integer> = list_reverse(xs);
    call println_int(rev[0]);
    call println_int(rev[1]);
    call println_int(rev[2]);
    call println_bool(list_contains(xs, 2));
    call println_int(list_index_of(xs, 2));
    call println_int(list_index_of(xs, 7));
    let sl: List<Integer> = list_slice(xs, 1, 3);
    call println_int(sl[0]);
    call println_int(sl[1]);
    call println_int(match list_insert(xs, 1, 8) {
        Some(ys) => ys[1],
        None => -1
    });
    call println_int(match list_insert(xs, 5, 8) {
        Some(_) => 1,
        None => -1
    });
    call println_int(match list_remove(xs, 0) {
        Some(ys) => ys[0],
        None => -1
    });
    call println_int(match list_remove(xs, 3) {
        Some(_) => 1,
        None => -1
    });
    call println_int(arr_roundtrip(xs));
    let single: List<Integer> = list_singleton(7);
    call println_int(list_index_of(single, 7));
    let texts: List<Text> = list_prepend(\"b\", list_prepend(\"c\", list_singleton(\"a\")));
    call println(join(list_sort(texts), \",\"));
}
";
    let checked = check_source(&temp, "extended_list", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    for needle in [
        "head_prepend: verified",
        "contains_prepend: verified",
        "index_prepend: verified",
        "tail_len: verified",
        "reverse_twice: verified",
        "slice_length: verified",
        "insert_length: verified",
        "remove_length: verified",
        "sort_len: verified",
        "sort_sorted: verified",
        "sorted_same_members: verified",
        "arr_list_len: verified",
        "list_arr_len: verified",
        "arr_roundtrip: verified",
    ] {
        assert!(summary.contains(needle), "missing {needle} in {summary}");
    }
    let exe = compile_source(&temp, "extended_list", source, &z3);
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "3\n1\n2\n9\n2\n1\n3\ntrue\n2\n-1\n1\n2\n8\n-1\n1\n-1\n3\n0\na,b,c"
    );
}

#[test]
fn extended_list_slice_obligation_and_type_errors() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let out_of_bounds = "\
fn bad_slice(xs: List<Integer>) -> Integer
    ensure result == 1
    body length(list_slice(xs, 0, length(xs) + 1))
";
    let rejected = check_source(&temp, "bad_list_slice", out_of_bounds, &z3);
    assert!(!rejected.status.success(), "out-of-bounds list_slice accepted");
    let err = stderr_text(&rejected);
    assert!(err.contains("bad_slice"), "{err}");
    assert!(
        err.contains("definedness") || err.contains("counterexample") || err.contains("obligation"),
        "{err}"
    );

    let cases = [
        (
            "bad_sort_elem",
            "fn bad(xs: List<Bool>) -> Integer\n    ensure result == 0\n    body length(list_sort(xs))\n",
            "list_sort expects List<Integer> or List<Text>",
        ),
        (
            "bad_contains_elem",
            "fn bad(xs: List<Array<Integer>>) -> Bool\n    ensure result == false\n    body list_contains(xs, xs[0])\n",
            "list_contains does not support Array or Slice elements",
        ),
        (
            "bad_slice_index",
            "fn bad(xs: List<Integer>) -> List<Integer>\n    ensure length(result) == 0\n    body list_slice(xs, \"a\", 1)\n",
            "list_slice indices must be Integer",
        ),
        (
            "bad_insert_elem",
            "fn bad(xs: List<Integer>) -> Option<List<Integer>>\n    ensure true\n    body list_insert(xs, 0, \"x\")\n",
            "type mismatch",
        ),
        (
            "bad_array_to_list",
            "fn bad() -> Integer\n    ensure result == 0\n    body length(array_to_list(1))\n",
            "array_to_list expects an Array or Slice",
        ),
        (
            "bad_list_to_array",
            "fn bad(x: Integer) -> Array<Integer>\n    ensure true\n    body list_to_array(x)\n",
            "list_to_array expects a List",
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
fn extended_map_contracts_runtime_order_and_composite_keys() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
record Key {
    id: Integer,
    tag: Text
}

fn map_remove_size(m: Map<Text, Integer>, k: Text) -> Integer
    require map_contains(m, k)
    ensure result == map_size(m) - 1
    body map_size(map_remove(m, k))

fn map_remove_absent(m: Map<Text, Integer>, k: Text) -> Bool
    ensure result == false
    body map_contains(map_remove(m, k), k)

fn map_remove_absent_size(m: Map<Text, Integer>, k: Text) -> Integer
    require not map_contains(m, k)
    ensure result == map_size(m)
    body map_size(map_remove(m, k))

fn map_merge_wins(a: Map<Text, Integer>, b: Map<Text, Integer>, k: Text, v: Integer) -> Option<Integer>
    ensure match result {
        Some(got) => got == v,
        None => false
    }
    body map_get(map_merge(a, map_put(b, k, v)), k)

fn map_merge_bounds(a: Map<Text, Integer>, b: Map<Text, Integer>) -> Bool
    ensure result == true
    body map_size(map_merge(a, b)) >= map_size(a) and map_size(map_merge(a, b)) >= map_size(b) and map_size(map_merge(a, b)) <= map_size(a) + map_size(b)

fn map_keys_len(m: Map<Text, Integer>) -> Integer
    ensure result == map_size(m)
    body length(map_keys(m))

fn map_values_len(m: Map<Text, Integer>) -> Integer
    ensure result == map_size(m)
    body length(map_values(m))

fn map_keys_contains(m: Map<Text, Integer>, k: Text) -> Bool
    ensure result == map_contains(m, k)
    body list_contains(map_keys(m), k)

fn map_values_lookup(m: Map<Text, Integer>, k: Text) -> Option<Integer>
    require map_contains(m, k)
    ensure match result {
        Some(v) => match map_get(m, k) {
            Some(orig) => v == orig,
            None => false
        },
        None => false
    }
    body Some(map_values(m)[list_index_of(map_keys(m), k)])

fn composite_put_get(m: Map<Key, Integer>, k: Key, v: Integer) -> Option<Integer>
    ensure match result {
        Some(got) => got == v,
        None => false
    }
    body map_get(map_put(m, k, v), k)

fn composite_remove_size(m: Map<Key, Integer>, k: Key, v: Integer) -> Integer
    require not map_contains(m, k)
    ensure result == map_size(m)
    body map_size(map_remove(map_put(m, k, v), k))

entry proc main()
    effects console
    ensure true
{
    let sm: Map<Text, Integer> = map_put(map_put(map_put(map_empty(), \"b\", 2), \"a\", 1), \"c\", 3);
    let removed: Map<Text, Integer> = map_remove(sm, \"a\");
    call println(join(map_keys(removed), \",\"));
    let vals: List<Integer> = map_values(removed);
    call println_int(vals[0]);
    call println_int(vals[1]);
    let merged: Map<Text, Integer> = map_merge(removed, map_put(map_put(map_empty(), \"b\", 20), \"d\", 4));
    call println(join(map_keys(merged), \",\"));
    let merged_vals: List<Integer> = map_values(merged);
    call println_int(merged_vals[0]);
    call println_int(merged_vals[1]);
    call println_int(list_index_of(merged_vals, 4));
    call println_int(map_size(map_remove(merged, \"zzz\")));
    call println_bool(map_contains(map_remove(merged, \"b\"), \"b\"));

    let k1: Key = Key { id: 7, tag: \"x\" };
    let k2: Key = Key { id: 7, tag: \"x\" };
    let k3: Key = Key { id: 7, tag: \"y\" };
    let km: Map<Key, Integer> = map_put(map_put(map_empty(), k1, 1), k2, 2);
    call println_int(map_size(km));
    call println_bool(map_contains(km, k2));
    call println_int(match map_get(km, k2) {
        Some(v) => v,
        None => -1
    });
    let km2: Map<Key, Integer> = map_put(km, k3, 3);
    call println_int(map_size(km2));
    let kvals: List<Integer> = map_values(km2);
    call println_int(kvals[0]);
    call println_int(kvals[1]);
    let km3: Map<Key, Integer> = map_remove(km2, k1);
    call println_int(map_size(km3));
    call println_bool(map_contains(km3, k2));
}
";
    let checked = check_source(&temp, "extended_map", source, &z3);
    assert!(checked.status.success(), "{}", stderr_text(&checked));
    let summary = stdout_text(&checked);
    for needle in [
        "map_remove_size: verified",
        "map_remove_absent: verified",
        "map_remove_absent_size: verified",
        "map_merge_wins: verified",
        "map_merge_bounds: verified",
        "map_keys_len: verified",
        "map_values_len: verified",
        "map_keys_contains: verified",
        "map_values_lookup: verified",
        "composite_put_get: verified",
        "composite_remove_size: verified",
    ] {
        assert!(summary.contains(needle), "missing {needle} in {summary}");
    }
    let exe = compile_source(&temp, "extended_map", source, &z3);
    let out = run(&exe, &[]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    assert_eq!(
        stdout_text(&out),
        "b,c\n2\n3\nb,c,d\n20\n3\n2\n3\nfalse\n1\ntrue\n2\n2\n2\n3\n1\nfalse"
    );
}

#[test]
fn interpreter_runs_extended_collections_with_axiom_test() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let source = "\
test \"list and map builtins\" {
    let xs: List<Integer> = list_prepend(3, list_prepend(1, list_prepend(2, list_empty())));
    assert match list_head(xs) {
        Some(v) => v == 3,
        None => false
    };
    assert list_contains(xs, 2);
    assert list_index_of(xs, 2) == 2;
    let rev: List<Integer> = list_reverse(xs);
    assert list_index_of(rev, 3) == 2;
    let sorted: List<Integer> = list_sort(xs);
    assert list_index_of(sorted, 1) == 0;
    let inserted: Option<List<Integer>> = list_insert(xs, 1, 8);
    assert match inserted {
        Some(ys) => list_index_of(ys, 8) == 1,
        None => false
    };
    let m: Map<Text, Integer> = map_put(map_put(map_put(map_empty(), \"b\", 2), \"a\", 1), \"c\", 3);
    let removed: Map<Text, Integer> = map_remove(m, \"a\");
    assert map_size(removed) == 2;
    assert map_contains(removed, \"b\");
    assert not map_contains(removed, \"a\");
    assert list_index_of(map_values(removed), 3) == 1;
    let merged: Map<Text, Integer> = map_merge(removed, map_put(map_empty(), \"b\", 20));
    assert match map_get(merged, \"b\") {
        Some(v) => v == 20,
        None => false
    };
    let keys: List<Text> = map_keys(removed);
    assert join(keys, \",\") == \"b,c\";
    assert length(list_to_array(xs)) == 3;
}
";
    let src = temp.file("collections_test.ax");
    fs::write(&src, source).unwrap();
    let out = axiom(&[
        "test",
        src.to_str().unwrap(),
        "--z3",
        &z3,
        "--format=json",
    ]);
    assert!(out.status.success(), "{}", stderr_text(&out));
    let report = stdout_text(&out);
    assert!(report.contains("\"status\":\"passed\""), "{report}");
    assert!(report.contains("\"tests\":\"1\""), "{report}");
    assert!(report.contains("\"assertions\":\"13\""), "{report}");
}
