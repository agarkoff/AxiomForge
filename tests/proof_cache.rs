use axiom::cache::{
    CacheConfig, CacheEntry, CacheMode, CacheStore, ENCODING_VERSION, Json, SCHEMA, SolverId,
    Verdict, canonicalize_query, fingerprint, sha256_hex,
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
