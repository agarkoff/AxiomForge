use axiom::cache::{
    Baseline, CacheConfig, CacheEntry, CacheMode, CacheSession, CacheStore, ENCODING_VERSION, Json,
    SCHEMA, SolverId, SymbolHashes, Verdict, canonicalize_query, clear_cache, fingerprint,
    inventory, load_baseline, prune_cache, sha256_hex,
};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-proof-cache-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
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

fn solver() -> SolverId {
    SolverId::new(
        "z3",
        "4.13.0",
        &sha256_hex(b"z3-binary-v1"),
        "ALL",
        &[":smt.random_seed=0"],
    )
}

const QUERY_A: &str = r#"
; obligation: delivery_cost Postcondition
(set-option :timeout 5000)
(set-option :memory_max_size 256)
(declare-fun ax_helper (Int) Int)
(declare-const ax_s_amount_1 Int)
(declare-const ax_s_weight_1 Int)
(assert (>= ax_s_amount_1 0))
(assert (>= ax_s_weight_1 0))
(assert (= (ax_helper ax_s_amount_1) ax_s_weight_1))
(assert (not (>= ax_s_amount_1 ax_s_weight_1)))
(check-sat)
"#;

const QUERY_A_RENAMED: &str = "\
; obligation: total_price Precondition
(set-option :timeout 50)
(set-option :memory_max_size 4096)
(declare-const nx_weight_9 Int)
(declare-const nx_amount_4 Int)
(declare-fun nx_helper (Int) Int)
(assert (>= nx_amount_4 0))
(assert (>= nx_weight_9 0))
(assert (= (nx_helper nx_amount_4) nx_weight_9))
(assert (not (>= nx_amount_4 nx_weight_9)))
(check-sat)
";

fn files_in(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(current) = stack.pop() {
        for entry in fs::read_dir(current).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                stack.push(path);
            } else {
                out.push(path);
            }
        }
    }
    out
}

#[test]
fn canonical_key_ignores_symbol_names_formatting_and_budget() {
    let a = fingerprint(QUERY_A, ENCODING_VERSION, &solver()).unwrap();
    let b = fingerprint(QUERY_A_RENAMED, ENCODING_VERSION, &solver()).unwrap();
    assert_eq!(a.canonical_query, b.canonical_query);
    assert_eq!(a.vc_digest, b.vc_digest);
    assert_eq!(a.key, b.key);
    assert!(!a.canonical_query.contains("timeout"));
    assert!(!a.canonical_query.contains("memory_max_size"));
    assert!(!a.canonical_query.contains("obligation"));
    assert!(!a.canonical_query.contains("nx_"));
    assert!(!a.canonical_query.contains("ax_s_"));
    let rendered = canonicalize_query(QUERY_A).unwrap();
    assert_eq!(rendered, a.canonical_query);
}

#[test]
fn key_changes_with_formula_contract_summary_encoding_and_solver() {
    let base = fingerprint(QUERY_A, ENCODING_VERSION, &solver()).unwrap();

    let formula = QUERY_A.replace(
        "(not (>= ax_s_amount_1 ax_s_weight_1))",
        "(> ax_s_amount_1 ax_s_weight_1)",
    );
    let formula = fingerprint(&formula, ENCODING_VERSION, &solver()).unwrap();
    assert_ne!(base.vc_digest, formula.vc_digest);
    assert_ne!(base.key, formula.key);

    let contract = QUERY_A.replace("(>= ax_s_amount_1 0)", "(> ax_s_amount_1 0)");
    let contract = fingerprint(&contract, ENCODING_VERSION, &solver()).unwrap();
    assert_ne!(base.key, contract.key);

    let summary = QUERY_A.replace("ax_s_weight_1))", "11))");
    let summary = fingerprint(&summary, ENCODING_VERSION, &solver()).unwrap();
    assert_ne!(base.key, summary.key);

    let encoding = fingerprint(QUERY_A, "axiom-vc-v2", &solver()).unwrap();
    assert_eq!(base.vc_digest, encoding.vc_digest);
    assert_ne!(base.key, encoding.key);

    let other_binary = SolverId::new(
        "z3",
        "4.13.0",
        &sha256_hex(b"z3-binary-v2"),
        "ALL",
        &[":smt.random_seed=0"],
    );
    let other_binary = fingerprint(QUERY_A, ENCODING_VERSION, &other_binary).unwrap();
    assert_eq!(base.vc_digest, other_binary.vc_digest);
    assert_ne!(base.key, other_binary.key);

    let other_version = SolverId::new(
        "z3",
        "4.13.1",
        &sha256_hex(b"z3-binary-v1"),
        "ALL",
        &[":smt.random_seed=0"],
    );
    let other_version = fingerprint(QUERY_A, ENCODING_VERSION, &other_version).unwrap();
    assert_ne!(base.key, other_version.key);

    let other_option = SolverId::new(
        "z3",
        "4.13.0",
        &sha256_hex(b"z3-binary-v1"),
        "ALL",
        &[":smt.random_seed=1"],
    );
    let other_option = fingerprint(QUERY_A, ENCODING_VERSION, &other_option).unwrap();
    assert_eq!(base.vc_digest, other_option.vc_digest);
    assert_ne!(base.key, other_option.key);

    let reordered = SolverId::new(
        "z3",
        "4.13.0",
        &sha256_hex(b"z3-binary-v1"),
        "ALL",
        &[":smt.random_seed=0"],
    );
    assert_eq!(
        base.key,
        fingerprint(QUERY_A, ENCODING_VERSION, &reordered)
            .unwrap()
            .key
    );
}

#[test]
fn store_roundtrip_is_atomic_and_leaves_no_temp_files() {
    let temp = Temp::new();
    let fp = fingerprint(QUERY_A, ENCODING_VERSION, &solver()).unwrap();
    let store = CacheStore::new(temp.path());
    let entry = CacheEntry::new(&fp, Verdict::Unsat, None, true);
    assert_eq!(entry.schema, SCHEMA);
    assert_eq!(entry.entry_digest.len(), 64);
    assert!(entry.is_valid());

    store.put(&entry).unwrap();
    let path = store.entry_path(&fp.key);
    assert!(path.exists());
    let text = fs::read_to_string(&path).unwrap();
    assert!(text.contains("\"schema\":\"axiom.proof-cache.v1\""));
    assert!(text.contains("\"verdict\":\"unsat\""));

    let files = files_in(temp.path());
    assert_eq!(files.len(), 1, "{files:?}");
    assert_eq!(files[0], path);
    assert!(
        files
            .iter()
            .all(|file| file.extension().is_some_and(|e| e == "json"))
    );

    assert_eq!(store.lookup(&fp), Some(entry.clone()));
    assert_eq!(store.load(&fp.key), Some(entry.clone()));

    store.put(&entry).unwrap();
    let files = files_in(temp.path());
    assert_eq!(files.len(), 1, "{files:?}");

    let witness = Json::object([
        (
            "inputs",
            Json::object([("weight", Json::String("31".into()))]),
        ),
        (
            "outputs",
            Json::object([("result", Json::String("100".into()))]),
        ),
    ]);
    let sat_fp = fingerprint(
        &QUERY_A.replace(
            "(assert (not (>= ax_s_amount_1 ax_s_weight_1)))",
            "(assert (not (> ax_s_amount_1 ax_s_weight_1)))",
        ),
        ENCODING_VERSION,
        &solver(),
    )
    .unwrap();
    assert_ne!(sat_fp.key, fp.key);
    let sat = CacheEntry::new(&sat_fp, Verdict::Sat, Some(witness), true);
    store.put(&sat).unwrap();
    assert_eq!(store.lookup(&sat_fp), Some(sat));
    assert_eq!(store.lookup(&fp), Some(entry));
}

#[test]
fn corrupt_or_foreign_records_are_misses() {
    let temp = Temp::new();
    let fp = fingerprint(QUERY_A, ENCODING_VERSION, &solver()).unwrap();
    let store = CacheStore::new(temp.path());
    let entry = CacheEntry::new(&fp, Verdict::Unsat, None, true);
    store.put(&entry).unwrap();
    let path = store.entry_path(&fp.key);
    let valid = fs::read_to_string(&path).unwrap();

    fs::write(&path, &valid[..valid.len() / 2]).unwrap();
    assert_eq!(store.lookup(&fp), None);

    fs::write(&path, valid.replace(SCHEMA, "axiom.proof-cache.v999")).unwrap();
    assert_eq!(store.lookup(&fp), None);

    let mut bad_digest = entry.clone();
    bad_digest.entry_digest = if bad_digest.entry_digest.starts_with('0') {
        format!("1{}", &bad_digest.entry_digest[1..])
    } else {
        format!("0{}", &bad_digest.entry_digest[1..])
    };
    fs::write(&path, bad_digest.to_json()).unwrap();
    assert_eq!(store.lookup(&fp), None);

    let mut wrong_key = entry.clone();
    wrong_key.key = sha256_hex(b"another key");
    wrong_key.seal();
    fs::write(&path, wrong_key.to_json()).unwrap();
    assert_eq!(store.lookup(&fp), None);

    fs::write(&path, "{not json").unwrap();
    assert_eq!(store.lookup(&fp), None);

    let witness = Json::object([("inputs", Json::object([("x", Json::String("1".into()))]))]);
    let unconfirmed = CacheEntry::new(&fp, Verdict::Sat, Some(witness.clone()), false);
    fs::write(&path, unconfirmed.to_json()).unwrap();
    assert_eq!(store.lookup(&fp), None);

    let sat = CacheEntry::new(&fp, Verdict::Sat, Some(witness), true);
    store.put(&sat).unwrap();
    assert_eq!(store.lookup(&fp), Some(sat));
}

#[test]
fn cache_config_resolves_modes_and_directories() {
    let temp = Temp::new();
    let dir = temp.path().to_string_lossy().into_owned();
    let rw = CacheConfig::resolve(Some(&dir), false, false);
    assert_eq!(rw.mode, CacheMode::ReadWrite);
    assert_eq!(rw.dir, temp.path());
    assert!(rw.enabled() && rw.reads() && rw.writes());

    let refresh = CacheConfig::resolve(Some(&dir), false, true);
    assert_eq!(refresh.mode, CacheMode::Refresh);
    assert!(refresh.enabled() && !refresh.reads() && refresh.writes());

    let off = CacheConfig::resolve(Some(&dir), true, true);
    assert_eq!(off.mode, CacheMode::Disabled);
    assert!(!off.enabled() && !off.reads() && !off.writes());
    assert!(off.store().is_none());
}

#[test]
fn canonical_key_handles_datatypes_strings_and_bound_variables() {
    let first = r#"
(declare-datatypes ((E_Color 0)) (((red) (blue))))
(declare-const ax_color_1 E_Color)
(assert (forall ((x Int)) (=> (> x 0) (= (str.len "a""b") x))))
(assert (= ax_color_1 red))
(check-sat)
"#;
    let second = r#"
(declare-const q_color E_Color)
(declare-datatypes ((E_Color 0)) (((red) (blue))))
(assert (forall ((limit Int)) (=> (> limit 0) (= (str.len "a""b") limit))))
(assert (= q_color red))
(check-sat)
"#;
    let a = fingerprint(first, ENCODING_VERSION, &solver()).unwrap();
    let b = fingerprint(second, ENCODING_VERSION, &solver()).unwrap();
    assert_eq!(a.key, b.key);
    assert!(
        a.canonical_query
            .contains("(declare-datatypes ((vc_d0 0)) (((vc_d1) (vc_d2))))"),
        "{}",
        a.canonical_query
    );
}

#[test]
fn canonical_key_is_order_independent_and_keeps_semantic_options() {
    let reordered = r#"
(set-option :timeout 10)
(set-option :memory_max_size 128)
(declare-fun nx_helper (Int) Int)
(declare-const nx_amount Int)
(declare-const nx_weight Int)
(assert (not (>= nx_amount nx_weight)))
(assert (= (nx_helper nx_amount) nx_weight))
(assert (>= nx_weight 0))
(assert (>= nx_amount 0))
(check-sat)
"#;
    let a = fingerprint(QUERY_A, ENCODING_VERSION, &solver()).unwrap();
    let b = fingerprint(reordered, ENCODING_VERSION, &solver()).unwrap();
    assert_eq!(a.canonical_query, b.canonical_query);
    assert_eq!(a.key, b.key);

    let semantic_option = QUERY_A.replace(
        "(set-option :timeout 5000)",
        "(set-option :timeout 5000)\n(set-option :smt.random_seed 7)",
    );
    let c = fingerprint(&semantic_option, ENCODING_VERSION, &solver()).unwrap();
    assert_ne!(a.key, c.key);
    assert!(c.canonical_query.contains(":smt.random_seed"));
}

#[test]
fn canonical_key_ignores_renamed_datatypes_and_constructors() {
    let first = r#"
(declare-datatypes ((E_Color 0)) (((red) (blue))))
(declare-const ax_color_1 E_Color)
(assert (= ax_color_1 red))
(check-sat)
"#;
    let second = r#"
(declare-datatypes ((E_Hue 0)) (((crimson) (azure))))
(declare-const q_hue_9 E_Hue)
(assert (= q_hue_9 crimson))
(check-sat)
"#;
    let a = fingerprint(first, ENCODING_VERSION, &solver()).unwrap();
    let b = fingerprint(second, ENCODING_VERSION, &solver()).unwrap();
    assert_eq!(a.canonical_query, b.canonical_query);
    assert_eq!(a.key, b.key);
}

#[test]
fn cli_accepts_cache_flags() {
    let temp = Temp::new();
    let missing_z3 = temp.path().join("missing-z3.exe");
    let out = Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args([
            "check",
            "examples/max.ax",
            "--z3",
            &missing_z3.to_string_lossy(),
            "--cache",
            &temp.path().join("cache").to_string_lossy(),
            "--no-cache",
            "--refresh",
        ])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        !err.contains("axiom check|compile FILE"),
        "cache flags rejected: {err}"
    );

    let Some(z3) = z3() else {
        return;
    };
    let out = Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args([
            "check",
            "examples/max.ax",
            "--z3",
            &z3,
            "--cache",
            &temp.path().to_string_lossy(),
            "--refresh",
            "--stats",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );

    let out = Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args(["check", "examples/max.ax", "--z3", &z3, "--no-cache"])
        .env("AXIOM_CACHE", temp.path())
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn field<'a>(value: &'a Json, key: &str) -> &'a Json {
    value
        .as_object()
        .unwrap_or_else(|_| panic!("expected object for {key}"))
        .get(key)
        .unwrap_or_else(|| panic!("missing JSON field {key}"))
}

fn num_value(value: &Json) -> u64 {
    match value {
        Json::Number(text) => text.parse().expect("numeric JSON value"),
        other => panic!("expected number, got {other:?}"),
    }
}

fn bool_value(value: &Json) -> bool {
    match value {
        Json::Bool(flag) => *flag,
        other => panic!("expected bool, got {other:?}"),
    }
}

fn str_value(value: &Json) -> String {
    match value {
        Json::String(text) => text.clone(),
        other => panic!("expected string, got {other:?}"),
    }
}

fn cache_num(doc: &Json, key: &str) -> u64 {
    num_value(field(field(doc, "cache"), key))
}

fn selection_strings(doc: &Json, key: &str) -> Vec<String> {
    field(field(doc, "selection"), key)
        .as_array()
        .unwrap()
        .iter()
        .map(str_value)
        .collect()
}

fn axiom_json(args: &[&str]) -> (std::process::Output, Json) {
    let out = Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args(args)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let doc = Json::parse(&text).unwrap_or_else(|error| {
        panic!(
            "bad JSON ({error}): {text}\nstderr: {}",
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out, doc)
}

fn cache_check_args<'a>(
    temp: &'a Temp,
    source: &'a Path,
    z3: &'a str,
    cache: &'a str,
    extra: &[&'a str],
) -> Vec<String> {
    let mut args = vec![
        "check".to_string(),
        source.to_string_lossy().into_owned(),
        "--z3".to_string(),
        z3.to_string(),
        "--cache".to_string(),
        cache.to_string(),
        "--format=json".to_string(),
        "--stats".to_string(),
    ];
    args.extend(extra.iter().map(|s| (*s).to_string()));
    let _ = temp;
    args
}

const CACHE_SOURCE: &str = "\
fn leaf(x: Integer) -> Integer
    ensure result == x
    body x

fn mid(x: Integer) -> Integer
    ensure result == x
    body leaf(x)

entry fn main(x: Integer) -> Integer
    ensure result == x
    body mid(x)
";

#[test]
fn cli_cache_reuses_unsat_proofs_and_artifacts_match() {
    let Some(z3) = z3() else { return };
    let temp = Temp::new();
    let source = temp.path().join("cache_main.ax");
    fs::write(&source, CACHE_SOURCE).unwrap();
    let source_text = source.to_string_lossy().into_owned();
    let cache = temp.path().join("cache");
    let cache_text = cache.to_string_lossy().into_owned();
    let args = cache_check_args(&temp, &source, &z3, &cache_text, &[]);
    let args_ref: Vec<&str> = args.iter().map(String::as_str).collect();

    let (out, cold) = axiom_json(&args_ref);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(bool_value(field(field(&cold, "cache"), "enabled")));
    let cold_misses = cache_num(&cold, "misses");
    let total = cold_misses + cache_num(&cold, "hits");
    assert!(cold_misses > 0);
    assert_eq!(cache_num(&cold, "writes"), cold_misses);

    let (out, warm) = axiom_json(&args_ref);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(cache_num(&warm, "hits"), total);
    assert_eq!(cache_num(&warm, "misses"), 0);
    assert_eq!(cache_num(&warm, "writes"), 0);

    let mut verified_args = args_ref.clone();
    verified_args.push("--verify-cache");
    let (out, verified) = axiom_json(&verified_args);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(cache_num(&verified, "hits"), total);
    assert_eq!(cache_num(&verified, "misses"), 0);
    assert_eq!(cache_num(&verified, "verified_hits"), total);

    let mut refresh_args = args_ref.clone();
    refresh_args.push("--refresh");
    let (out, refreshed) = axiom_json(&refresh_args);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(cache_num(&refreshed, "hits"), 0);
    assert_eq!(cache_num(&refreshed, "misses"), total);
    assert_eq!(cache_num(&refreshed, "writes"), total);

    let fresh_cache = temp.path().join("disabled-cache");
    let fresh_text = fresh_cache.to_string_lossy().into_owned();
    let mut off_args = args.clone();
    off_args.retain(|arg| arg != &cache_text && arg != "--cache");
    off_args.push("--cache".into());
    off_args.push(fresh_text.clone());
    off_args.push("--no-cache".into());
    let off_refs: Vec<&str> = off_args.iter().map(String::as_str).collect();
    let (out, disabled) = axiom_json(&off_refs);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!bool_value(field(field(&disabled, "cache"), "enabled")));
    assert_eq!(cache_num(&disabled, "hits"), 0);
    assert_eq!(cache_num(&disabled, "misses"), 0);
    assert_eq!(cache_num(&disabled, "writes"), 0);
    assert!(
        !fresh_cache.exists(),
        "--no-cache must not create the cache directory"
    );

    let exe1 = temp.path().join("cold.exe");
    let exe2 = temp.path().join("warm.exe");
    let exe3 = temp.path().join("nocache.exe");
    let compile_args = |out: &Path, cache_flag: Option<&str>| {
        let mut args = vec![
            "compile".to_string(),
            source_text.clone(),
            "--z3".to_string(),
            z3.clone(),
            "--out".to_string(),
            out.to_string_lossy().into_owned(),
        ];
        if let Some(dir) = cache_flag {
            args.push("--cache".into());
            args.push(dir.to_string());
        }
        args
    };
    let compile = temp.path().join("compile-cache");
    let compile_text = compile.to_string_lossy().into_owned();
    for (out, flags) in [
        (&exe1, Some(compile_text.as_str())),
        (&exe2, Some(compile_text.as_str())),
        (&exe3, None),
    ] {
        let args = compile_args(out, flags);
        let refs: Vec<&str> = args.iter().map(String::as_str).collect();
        let result = Command::new(env!("CARGO_BIN_EXE_axiom"))
            .args(&refs)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
    let bytes1 = fs::read(&exe1).unwrap();
    assert_eq!(bytes1, fs::read(&exe2).unwrap());
    assert_eq!(bytes1, fs::read(&exe3).unwrap());
}

#[test]
fn body_edit_misses_only_its_own_obligations() {
    let Some(z3) = z3() else { return };
    let temp = Temp::new();
    let source = temp.path().join("body_edit.ax");
    fs::write(&source, CACHE_SOURCE).unwrap();
    let cache = temp.path().join("cache");
    let cache_text = cache.to_string_lossy().into_owned();
    let args = cache_check_args(&temp, &source, &z3, &cache_text, &[]);
    let args_ref: Vec<&str> = args.iter().map(String::as_str).collect();
    let (out, cold) = axiom_json(&args_ref);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let cold_misses = cache_num(&cold, "misses");

    let edited = CACHE_SOURCE.replacen("    body x\n", "    body x + 0\n", 1);
    fs::write(&source, edited).unwrap();
    let (out, after) = axiom_json(&args_ref);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let misses = cache_num(&after, "misses");
    assert!(misses > 0, "edited leaf must miss: {after:?}");
    assert!(cold_misses > 0);
    assert!(
        cache_num(&after, "hits") > 0,
        "other functions must stay cached: {after:?}"
    );
}

#[test]
fn changed_check_selects_edits_and_warns_without_baseline() {
    let Some(z3) = z3() else { return };
    let temp = Temp::new();
    let source = temp.path().join("changed.ax");
    fs::write(&source, CACHE_SOURCE).unwrap();
    let cache = temp.path().join("cache");
    let cache_text = cache.to_string_lossy().into_owned();
    let args = cache_check_args(&temp, &source, &z3, &cache_text, &["--changed"]);
    let args_ref: Vec<&str> = args.iter().map(String::as_str).collect();

    let (out, first) = axiom_json(&args_ref);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let warning = str_value(field(field(&first, "selection"), "warning"));
    assert!(warning.contains("no baseline"), "{warning}");
    let baseline_first = field(field(&first, "selection"), "baseline");
    assert!(matches!(baseline_first, Json::Null));
    assert_eq!(
        selection_strings(&first, "selected"),
        vec!["leaf".to_string(), "mid".to_string(), "main".to_string()]
    );

    let (out, noop) = axiom_json(&args_ref);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(selection_strings(&noop, "selected").is_empty());
    assert_eq!(cache_num(&noop, "misses"), 0);
    let baseline = str_value(field(field(&noop, "selection"), "baseline"));
    assert_eq!(baseline.len(), 64);

    let edited_body = CACHE_SOURCE.replacen("    body x\n", "    body x + 0\n", 1);
    fs::write(&source, &edited_body).unwrap();
    let (out, body_changed) = axiom_json(&args_ref);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        selection_strings(&body_changed, "selected"),
        vec!["leaf".to_string()]
    );
    assert_eq!(
        str_value(field(field(&body_changed, "selection"), "baseline")),
        baseline
    );
    assert!(cache_num(&body_changed, "misses") > 0);

    let edited_contract = edited_body.replacen(
        "    ensure result == x\n",
        "    ensure result == x\n    ensure result >= x\n",
        1,
    );
    fs::write(&source, edited_contract).unwrap();
    let (out, contract_changed) = axiom_json(&args_ref);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        selection_strings(&contract_changed, "selected"),
        vec!["leaf".to_string(), "mid".to_string()]
    );
    assert!(cache_num(&contract_changed, "misses") > 0);
}

#[test]
fn targeted_check_and_unknown_symbol_exit_codes() {
    let Some(z3) = z3() else { return };
    let temp = Temp::new();
    let source = temp.path().join("targets.ax");
    fs::write(&source, CACHE_SOURCE).unwrap();
    let cache = temp.path().join("cache");
    let cache_text = cache.to_string_lossy().into_owned();
    let source_text = source.to_string_lossy().into_owned();
    let args = [
        "check",
        &source_text,
        "leaf",
        "--z3",
        &z3,
        "--cache",
        &cache_text,
        "--format=json",
    ];
    let (out, targeted) = axiom_json(&args);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        selection_strings(&targeted, "selected"),
        vec!["leaf".to_string()]
    );
    assert!(!bool_value(field(
        field(&targeted, "selection"),
        "changed_only"
    )));
    // leaf's VC is the same whether checked alone or as part of the full module.
    let full_args = [
        "check",
        &source_text,
        "--z3",
        &z3,
        "--cache",
        &cache_text,
        "--format=json",
        "--stats",
    ];
    let (out, full) = axiom_json(&full_args);
    assert!(out.status.success());
    assert!(cache_num(&full, "hits") > 0);

    let unknown_args = [
        "check",
        &source_text,
        "does_not_exist",
        "--z3",
        &z3,
        "--cache",
        &cache_text,
        "--format=json",
    ];
    let (out, rejected) = axiom_json(&unknown_args);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(str_value(field(&rejected, "status")), "rejected");
    let diagnostic = &field(&rejected, "diagnostics").as_array().unwrap()[0];
    assert_eq!(str_value(field(diagnostic, "code")), "AX5202");
    assert_eq!(str_value(field(diagnostic, "kind")), "InvalidInput");
    assert_eq!(str_value(field(diagnostic, "file")), source_text);

    let text_out = Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args(["check", &source_text, "does_not_exist", "--z3", &z3])
        .output()
        .unwrap();
    assert_eq!(text_out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&text_out.stderr).contains("unknown symbol"),
        "{}",
        String::from_utf8_lossy(&text_out.stderr)
    );
}

#[test]
fn cache_admin_inventory_lru_prune_clear_and_damage() {
    use std::time::{Duration, SystemTime};
    let Some(z3) = z3() else { return };
    let temp = Temp::new();
    let store = CacheStore::new(temp.path().join("lru"));
    let mut entries = Vec::new();
    for seed in 0..3 {
        let query = format!("(assert (>= x {seed}))\n(check-sat)\n");
        let fp = fingerprint(
            &format!("(declare-const x Int)\n{query}"),
            ENCODING_VERSION,
            &solver(),
        )
        .unwrap();
        let entry = CacheEntry::new(&fp, Verdict::Unsat, None, true);
        store.put(&entry).unwrap();
        entries.push(entry);
    }
    let now = SystemTime::now();
    for (index, entry) in entries.iter().enumerate() {
        let path = store.entry_path(&entry.key);
        let stamp = now - Duration::from_secs((3 - index) as u64 * 60);
        let file = fs::OpenOptions::new().write(true).open(&path).unwrap();
        file.set_modified(stamp).unwrap();
    }
    let sizes: Vec<u64> = entries
        .iter()
        .map(|entry| fs::metadata(store.entry_path(&entry.key)).unwrap().len())
        .collect();
    let max_bytes = sizes[1] + sizes[2] + 1;
    let mutation = prune_cache(store.dir(), max_bytes);
    assert_eq!(mutation.removed, 1);
    assert_eq!(mutation.freed_bytes, sizes[0]);
    assert!(!store.entry_path(&entries[0].key).exists());
    assert!(store.entry_path(&entries[1].key).exists());
    assert!(store.entry_path(&entries[2].key).exists());
    let inv = inventory(store.dir());
    assert_eq!(inv.entries, 2);
    assert_eq!(inv.invalid_entries, 0);
    let cleared = clear_cache(store.dir());
    assert_eq!(cleared.removed, 2);
    assert_eq!(inventory(store.dir()).entries, 0);

    let source = temp.path().join("admin.ax");
    fs::write(&source, CACHE_SOURCE).unwrap();
    let cache = temp.path().join("cli-cache");
    let cache_text = cache.to_string_lossy().into_owned();
    let source_text = source.to_string_lossy().into_owned();
    let check_args = [
        "check",
        &source_text,
        "--z3",
        &z3,
        "--cache",
        &cache_text,
        "--format=json",
        "--stats",
    ];
    let (out, first) = axiom_json(&check_args);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(cache_num(&first, "misses") > 0);
    let stats_args = ["cache", "stats", "--cache", &cache_text, "--format=json"];
    let (out, stats) = axiom_json(&stats_args);
    assert!(out.status.success());
    assert!(num_value(field(&stats, "entries")) > 0);
    assert_eq!(num_value(field(&stats, "baselines")), 1);

    let entry_files: Vec<PathBuf> = files_in(&cache)
        .into_iter()
        .filter(|path| path.extension().is_some_and(|ext| ext == "json"))
        .filter(|path| !path.to_string_lossy().contains("baselines"))
        .collect();
    assert!(!entry_files.is_empty());
    fs::write(&entry_files[0], "{truncated").unwrap();
    let (out, after_damage) = axiom_json(&check_args);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(cache_num(&after_damage, "misses") > 0);

    let exe_before = temp.path().join("before.exe");
    let exe_after = temp.path().join("after.exe");
    for out_path in [&exe_before, &exe_after] {
        let out_text = out_path.to_string_lossy().into_owned();
        let result = Command::new(env!("CARGO_BIN_EXE_axiom"))
            .args([
                "compile",
                &source_text,
                "--z3",
                &z3,
                "--cache",
                &cache_text,
                "--out",
                &out_text,
            ])
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let clear_args = ["cache", "clear", "--cache", &cache_text];
        let clear = Command::new(env!("CARGO_BIN_EXE_axiom"))
            .args(clear_args)
            .output()
            .unwrap();
        assert!(clear.status.success());
    }
    assert_eq!(
        fs::read(&exe_before).unwrap(),
        fs::read(&exe_after).unwrap()
    );
    let (_, after_clear) = axiom_json(&stats_args);
    assert_eq!(num_value(field(&after_clear, "entries")), 0);
}

#[test]
fn warm_run_with_proof_queries_is_fully_cached() {
    let Some(z3) = z3() else { return };
    let temp = Temp::new();
    let cache = temp.path().join("cache");
    let cache_text = cache.to_string_lossy().into_owned();
    let args = [
        "check",
        "examples/binary_search.ax",
        "--z3",
        &z3,
        "--cache",
        &cache_text,
        "--format=json",
        "--stats",
    ];
    let (out, cold) = axiom_json(&args);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let total = cache_num(&cold, "misses") + cache_num(&cold, "hits");
    let (out, warm) = axiom_json(&args);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(cache_num(&warm, "misses"), 0, "{warm:?}");
    assert_eq!(cache_num(&warm, "writes"), 0, "{warm:?}");
    assert_eq!(cache_num(&warm, "hits"), total, "{warm:?}");
}

#[test]
fn solver_metadata_avoids_reinvoking_binary_on_warm_runs() {
    let temp = Temp::new();
    // A non-executable file would fail `--version` if the warm path tried to spawn it.
    let binary = temp.path().join("fake-z3.bin");
    let bytes = b"not a real executable";
    fs::write(&binary, bytes).unwrap();
    let sha = sha256_hex(bytes);
    let dir = temp.path().join("cache");
    fs::create_dir_all(dir.join("solvers")).unwrap();
    fs::write(
        dir.join("solvers").join(format!("{sha}.version")),
        "4.13.0\n",
    )
    .unwrap();
    let config = CacheConfig {
        mode: CacheMode::ReadWrite,
        dir: dir.clone(),
    };
    let mut session = CacheSession::new(config, false);
    let id = session.solver(binary.to_str().unwrap()).unwrap();
    assert_eq!(id.version, "4.13.0");
    assert_eq!(id.binary_sha256, sha);
    assert!(inventory(&dir).metadata >= 1);
}

fn cache_entry_documents(dir: &Path) -> Vec<(PathBuf, Json)> {
    files_in(dir)
        .into_iter()
        .filter(|path| path.extension().is_some_and(|ext| ext == "json"))
        .filter_map(|path| {
            let text = fs::read_to_string(&path).ok()?;
            let doc = Json::parse(&text).ok()?;
            let object = doc.as_object().ok()?;
            let schema = object.get("schema")?.as_str().ok()?;
            (schema == SCHEMA).then_some((path, doc))
        })
        .collect()
}

fn json_get<'a>(value: &'a Json, key: &str) -> &'a Json {
    value
        .as_object()
        .unwrap_or_else(|_| panic!("expected JSON object for {key}"))
        .get(key)
        .unwrap_or_else(|| panic!("missing JSON field {key}"))
}

const REFUTED_SOURCE: &str = "\
fn cost(x: Integer) -> Integer
    ensure result > 0
    body x
";

#[test]
fn confirmed_sat_witness_is_cached_reused_and_verified() {
    let Some(z3) = z3() else { return };
    let temp = Temp::new();
    let source = temp.path().join("refuted.ax");
    fs::write(&source, REFUTED_SOURCE).unwrap();
    let cache = temp.path().join("cache");
    let cache_text = cache.to_string_lossy().into_owned();
    let args = cache_check_args(&temp, &source, &z3, &cache_text, &[]);
    let args_ref: Vec<&str> = args.iter().map(String::as_str).collect();

    let (out, cold) = axiom_json(&args_ref);
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let diagnostics = field(&cold, "diagnostics").as_array().unwrap();
    assert_eq!(diagnostics.len(), 1, "{cold:?}");
    let diagnostic = &diagnostics[0];
    assert_eq!(str_value(field(diagnostic, "code")), "AX4101");
    assert_eq!(str_value(field(diagnostic, "kind")), "Refuted");
    assert_eq!(str_value(field(diagnostic, "obligation")), "Postcondition");
    assert_eq!(str_value(field(diagnostic, "symbol")), "cost");
    let inputs = field(field(diagnostic, "counterexample"), "inputs");
    assert!(
        str_value(field(inputs, "x")).parse::<i128>().is_ok(),
        "counterexample input must be a decimal string: {cold:?}"
    );
    assert!(cache_num(&cold, "misses") > 0);
    assert_eq!(cache_num(&cold, "writes"), cache_num(&cold, "misses"));
    assert_eq!(cache_num(&cold, "reused_refuted"), 0);

    let entries = cache_entry_documents(&cache);
    let mut sat_entries: Vec<(PathBuf, Json)> = entries
        .into_iter()
        .filter(|(_, doc)| str_value(json_get(doc, "verdict")) == "sat")
        .collect();
    assert_eq!(sat_entries.len(), 1, "expected one confirmed sat entry");
    let (sat_path, sat_doc) = sat_entries.remove(0);
    assert!(matches!(json_get(&sat_doc, "confirmed"), Json::Bool(true)));
    let witness = json_get(&sat_doc, "witness");
    assert!(witness != &Json::Null);
    let witness_inputs = json_get(witness, "inputs");
    assert!(
        str_value(field(witness_inputs, "x"))
            .parse::<i128>()
            .is_ok()
    );
    let witness_outputs = json_get(witness, "outputs");
    assert!(
        str_value(field(witness_outputs, "result"))
            .parse::<i128>()
            .is_ok()
    );

    let (out, warm) = axiom_json(&args_ref);
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(field(&warm, "diagnostics"), field(&cold, "diagnostics"));
    assert_eq!(cache_num(&warm, "hits"), cache_num(&cold, "misses"));
    assert_eq!(cache_num(&warm, "misses"), 0, "{warm:?}");
    assert_eq!(cache_num(&warm, "writes"), 0, "{warm:?}");
    assert!(cache_num(&warm, "reused_refuted") >= 1, "{warm:?}");

    let mut verified_args = args_ref.clone();
    verified_args.push("--verify-cache");
    let (out, verified) = axiom_json(&verified_args);
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(field(&verified, "diagnostics"), field(&cold, "diagnostics"));
    assert!(cache_num(&verified, "verified_hits") >= 1, "{verified:?}");
    assert!(cache_num(&verified, "reused_refuted") >= 1, "{verified:?}");

    let mut tampered = CacheEntry::from_json(&fs::read_to_string(&sat_path).unwrap()).unwrap();
    tampered.witness = Some(Json::object([
        ("inputs", Json::object([("x", Json::String("100".into()))])),
        (
            "outputs",
            Json::object([("result", Json::String("100".into()))]),
        ),
    ]));
    tampered.seal();
    let store = CacheStore::new(&cache);
    store.put(&tampered).unwrap();

    let (out, recovered) = axiom_json(&args_ref);
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        field(&recovered, "diagnostics"),
        field(&cold, "diagnostics")
    );
    assert!(cache_num(&recovered, "misses") >= 1, "{recovered:?}");

    store.put(&tampered).unwrap();
    let (out, mismatch) = axiom_json(&verified_args);
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mismatch_diag = &field(&mismatch, "diagnostics").as_array().unwrap()[0];
    assert_eq!(str_value(field(mismatch_diag, "code")), "AX5000");
    assert_eq!(str_value(field(mismatch_diag, "kind")), "Internal");
    assert!(
        str_value(field(mismatch_diag, "message")).contains("cached sat witness"),
        "{mismatch:?}"
    );
}

#[test]
fn unconfirmed_sat_is_not_cached() {
    let Some(z3) = z3() else { return };
    let temp = Temp::new();
    let source = temp.path().join("unconfirmed.ax");
    fs::write(
        &source,
        "\
entry fn probe() -> Integer
    ensure text_index_of(\"abc\", \"z\") == -1
    body 1
",
    )
    .unwrap();
    let cache = temp.path().join("cache");
    let cache_text = cache.to_string_lossy().into_owned();
    let args = cache_check_args(&temp, &source, &z3, &cache_text, &[]);
    let args_ref: Vec<&str> = args.iter().map(String::as_str).collect();

    let (out, cold) = axiom_json(&args_ref);
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let cold_diagnostics = field(&cold, "diagnostics");
    assert_eq!(
        str_value(field(&cold_diagnostics.as_array().unwrap()[0], "kind")),
        "Refuted"
    );
    assert!(
        cache_entry_documents(&cache)
            .iter()
            .all(|(_, doc)| str_value(json_get(doc, "verdict")) == "unsat"),
        "unconfirmed sat must not be written to cache"
    );

    let (out, warm) = axiom_json(&args_ref);
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(field(&warm, "diagnostics"), cold_diagnostics);
    assert!(cache_num(&warm, "misses") >= 1, "{warm:?}");
    assert_eq!(cache_num(&warm, "reused_refuted"), 0);
    assert!(
        cache_entry_documents(&cache)
            .iter()
            .all(|(_, doc)| str_value(json_get(doc, "verdict")) == "unsat")
    );
}

#[test]
fn baseline_roundtrip_is_atomic_and_preserves_hashes() {
    let temp = Temp::new();
    let mut baseline = Baseline::new("snap");
    baseline.symbols.insert(
        "f".into(),
        SymbolHashes {
            contract: "c".into(),
            body: "b".into(),
        },
    );
    axiom::cache::save_baseline(temp.path(), "root.ax", &baseline).unwrap();
    let loaded = load_baseline(temp.path(), "root.ax").unwrap();
    assert_eq!(loaded, baseline);
    assert!(
        files_in(temp.path())
            .iter()
            .all(|path| !path.to_string_lossy().contains(".tmp"))
    );
}
