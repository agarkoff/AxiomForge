//! Proof-cache core: canonical VC fingerprints, solver identity and atomic
//! `axiom.proof-cache.v1` storage. The cache is an optimization only and never
//! changes verification verdicts or the verified artifact.
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

pub const SCHEMA: &str = "axiom.proof-cache.v1";
pub const ENCODING_VERSION: &str = "axiom-vc-v1";

static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheError(String);

impl CacheError {
    pub fn new(message: impl Into<String>) -> Self {
        Self(message.into())
    }
}

impl fmt::Display for CacheError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for CacheError {}

impl From<io::Error> for CacheError {
    fn from(error: io::Error) -> Self {
        Self(error.to_string())
    }
}

impl From<String> for CacheError {
    fn from(error: String) -> Self {
        Self(error)
    }
}

pub type CacheResult<T> = Result<T, CacheError>;

pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

fn valid_key(key: &str) -> bool {
    key.len() == 64 && key.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CacheMode {
    ReadWrite,
    Refresh,
    Disabled,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheConfig {
    pub mode: CacheMode,
    pub dir: PathBuf,
}

impl CacheConfig {
    pub fn resolve(cli_dir: Option<&str>, no_cache: bool, refresh: bool) -> Self {
        let dir = cli_dir
            .filter(|dir| !dir.is_empty())
            .map(PathBuf::from)
            .or_else(|| {
                std::env::var_os("AXIOM_CACHE")
                    .filter(|value| !value.is_empty())
                    .map(PathBuf::from)
            })
            .unwrap_or_else(default_cache_dir);
        let mode = if no_cache {
            CacheMode::Disabled
        } else if refresh {
            CacheMode::Refresh
        } else {
            CacheMode::ReadWrite
        };
        Self { mode, dir }
    }

    pub fn enabled(&self) -> bool {
        self.mode != CacheMode::Disabled
    }

    pub fn reads(&self) -> bool {
        self.mode == CacheMode::ReadWrite
    }

    pub fn writes(&self) -> bool {
        self.mode != CacheMode::Disabled
    }

    pub fn store(&self) -> Option<CacheStore> {
        self.enabled().then(|| CacheStore::new(&self.dir))
    }
}

pub fn default_cache_dir() -> PathBuf {
    if cfg!(windows) {
        std::env::var_os("LOCALAPPDATA")
            .filter(|value| !value.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(std::env::temp_dir)
            .join("axiom")
            .join("cache")
    } else if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME").filter(|value| !value.is_empty()) {
        PathBuf::from(xdg).join("axiom")
    } else if let Some(home) = std::env::var_os("HOME").filter(|value| !value.is_empty()) {
        PathBuf::from(home).join(".cache").join("axiom")
    } else {
        std::env::temp_dir().join("axiom-cache")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolverId {
    pub name: String,
    pub version: String,
    pub binary_sha256: String,
    pub logic: String,
    pub options: Vec<String>,
}

impl SolverId {
    pub fn new(
        name: &str,
        version: &str,
        binary_sha256: &str,
        logic: &str,
        options: &[&str],
    ) -> Self {
        let mut options = options
            .iter()
            .map(|option| (*option).to_string())
            .collect::<Vec<_>>();
        options.sort();
        options.dedup();
        Self {
            name: name.to_string(),
            version: version.to_string(),
            binary_sha256: binary_sha256.to_string(),
            logic: logic.to_string(),
            options,
        }
    }

    pub fn solver_id(&self) -> String {
        let material = format!(
            "{}\n{}\n{}\n{}\n",
            self.name, self.version, self.binary_sha256, self.logic
        );
        sha256_hex(material.as_bytes())
    }

    pub fn logic_opts_digest(&self) -> String {
        sha256_hex(self.options.join("\n").as_bytes())
    }

    fn to_json(&self) -> Json {
        Json::object([
            ("name", Json::String(self.name.clone())),
            ("version", Json::String(self.version.clone())),
            ("binary_sha256", Json::String(self.binary_sha256.clone())),
            ("logic", Json::String(self.logic.clone())),
            (
                "options",
                Json::Array(
                    self.options
                        .iter()
                        .map(|option| Json::String(option.clone()))
                        .collect(),
                ),
            ),
        ])
    }

    fn from_json(value: &Json) -> CacheResult<Self> {
        let map = value.as_object()?;
        let name = field_string(map, "name")?;
        let version = field_string(map, "version")?;
        let binary_sha256 = field_string(map, "binary_sha256")?;
        let logic = field_string(map, "logic")?;
        let options = map
            .get("options")
            .ok_or_else(|| CacheError::new("solver.options missing"))?
            .as_array()?
            .iter()
            .map(|value| value.as_str().map(str::to_string))
            .collect::<CacheResult<Vec<_>>>()?;
        let refs = options.iter().map(String::as_str).collect::<Vec<_>>();
        Ok(Self::new(&name, &version, &binary_sha256, &logic, &refs))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Unsat,
    Sat,
}

impl Verdict {
    fn as_str(self) -> &'static str {
        match self {
            Self::Unsat => "unsat",
            Self::Sat => "sat",
        }
    }

    fn parse(text: &str) -> CacheResult<Self> {
        match text {
            "unsat" => Ok(Self::Unsat),
            "sat" => Ok(Self::Sat),
            other => Err(CacheError::new(format!("unknown cache verdict {other:?}"))),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fingerprint {
    pub key: String,
    pub vc_digest: String,
    pub encoding: String,
    pub solver: SolverId,
    pub canonical_query: String,
}

pub fn compute_key(vc_digest: &str, encoding: &str, solver: &SolverId) -> String {
    let mut material = String::new();
    material.push_str(SCHEMA);
    material.push_str(vc_digest);
    material.push_str(encoding);
    material.push_str(&solver.solver_id());
    material.push_str(&solver.logic_opts_digest());
    sha256_hex(material.as_bytes())
}

pub fn fingerprint(query: &str, encoding: &str, solver: &SolverId) -> CacheResult<Fingerprint> {
    let canonical_query = canonicalize_query(query)?;
    let vc_digest = sha256_hex(canonical_query.as_bytes());
    let key = compute_key(&vc_digest, encoding, solver);
    Ok(Fingerprint {
        key,
        vc_digest,
        encoding: encoding.to_string(),
        solver: solver.clone(),
        canonical_query,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheEntry {
    pub schema: String,
    pub key: String,
    pub vc_digest: String,
    pub encoding: String,
    pub solver: SolverId,
    pub verdict: Verdict,
    pub witness: Option<Json>,
    pub confirmed: bool,
    pub created_at: String,
    pub entry_digest: String,
}

impl CacheEntry {
    pub fn new(fp: &Fingerprint, verdict: Verdict, witness: Option<Json>, confirmed: bool) -> Self {
        let mut entry = Self {
            schema: SCHEMA.to_string(),
            key: fp.key.clone(),
            vc_digest: fp.vc_digest.clone(),
            encoding: fp.encoding.clone(),
            solver: fp.solver.clone(),
            verdict,
            witness,
            confirmed,
            created_at: now_utc_iso8601(),
            entry_digest: String::new(),
        };
        entry.seal();
        entry
    }

    pub fn seal(&mut self) {
        self.entry_digest = self.compute_digest();
    }

    pub fn compute_digest(&self) -> String {
        let canonical = Json::object([
            ("schema", Json::String(self.schema.clone())),
            ("key", Json::String(self.key.clone())),
            ("vc_digest", Json::String(self.vc_digest.clone())),
            ("encoding", Json::String(self.encoding.clone())),
            ("solver", self.solver.to_json()),
            ("verdict", Json::String(self.verdict.as_str().to_string())),
            ("witness", self.witness.clone().unwrap_or(Json::Null)),
            ("confirmed", Json::Bool(self.confirmed)),
        ])
        .to_json();
        sha256_hex(canonical.as_bytes())
    }

    pub fn is_valid(&self) -> bool {
        if self.schema != SCHEMA || !valid_key(&self.key) || !valid_key(&self.vc_digest) {
            return false;
        }
        if self.entry_digest != self.compute_digest() {
            return false;
        }
        match self.verdict {
            Verdict::Unsat => self.confirmed && self.witness.is_none(),
            Verdict::Sat => {
                self.confirmed && matches!(&self.witness, Some(witness) if *witness != Json::Null)
            }
        }
    }

    pub fn to_json(&self) -> String {
        Json::object([
            ("schema", Json::String(self.schema.clone())),
            ("key", Json::String(self.key.clone())),
            ("vc_digest", Json::String(self.vc_digest.clone())),
            ("encoding", Json::String(self.encoding.clone())),
            ("solver", self.solver.to_json()),
            ("verdict", Json::String(self.verdict.as_str().to_string())),
            ("witness", self.witness.clone().unwrap_or(Json::Null)),
            ("confirmed", Json::Bool(self.confirmed)),
            ("created_at", Json::String(self.created_at.clone())),
            ("entry_digest", Json::String(self.entry_digest.clone())),
        ])
        .to_json()
    }

    pub fn from_json(text: &str) -> CacheResult<Self> {
        let value = Json::parse(text)?;
        let map = value.as_object()?;
        let schema = field_string(map, "schema")?;
        let key = field_string(map, "key")?;
        let vc_digest = field_string(map, "vc_digest")?;
        let encoding = field_string(map, "encoding")?;
        let solver = SolverId::from_json(
            map.get("solver")
                .ok_or_else(|| CacheError::new("entry.solver missing"))?,
        )?;
        let verdict = Verdict::parse(&field_string(map, "verdict")?)?;
        let witness = match map.get("witness") {
            Some(Json::Null) | None => None,
            Some(value) => Some(value.clone()),
        };
        let confirmed = match map.get("confirmed") {
            Some(Json::Bool(value)) => *value,
            Some(_) => return Err(CacheError::new("entry.confirmed must be bool")),
            None => return Err(CacheError::new("entry.confirmed missing")),
        };
        let created_at = field_string(map, "created_at")?;
        let entry_digest = field_string(map, "entry_digest")?;
        Ok(Self {
            schema,
            key,
            vc_digest,
            encoding,
            solver,
            verdict,
            witness,
            confirmed,
            created_at,
            entry_digest,
        })
    }
}

fn field_string(map: &BTreeMap<String, Json>, name: &str) -> CacheResult<String> {
    map.get(name)
        .ok_or_else(|| CacheError::new(format!("missing field {name}")))?
        .as_str()
        .map(str::to_string)
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CacheCounters {
    pub hits: u64,
    pub misses: u64,
    pub writes: u64,
    pub reused_refuted: u64,
    pub verified_hits: u64,
}

pub struct CacheSession {
    config: CacheConfig,
    store: Option<CacheStore>,
    verify: bool,
    solver: Option<SolverId>,
    counters: CacheCounters,
}

impl CacheSession {
    pub fn new(config: CacheConfig, verify: bool) -> Self {
        let store = config.enabled().then(|| CacheStore::new(&config.dir));
        Self {
            config,
            store,
            verify,
            solver: None,
            counters: CacheCounters::default(),
        }
    }

    pub fn config(&self) -> &CacheConfig {
        &self.config
    }

    pub fn enabled(&self) -> bool {
        self.config.enabled()
    }

    pub fn reads(&self) -> bool {
        self.config.reads()
    }

    pub fn writes(&self) -> bool {
        self.config.writes()
    }

    pub fn verify_hits(&self) -> bool {
        self.verify
    }

    pub fn counters(&self) -> &CacheCounters {
        &self.counters
    }

    pub fn solver(&mut self, z3: &str) -> CacheResult<SolverId> {
        if self.solver.is_none() {
            let bytes = fs::read(z3)
                .map_err(|e| CacheError::new(format!("cannot read solver binary {z3}: {e}")))?;
            let binary_sha256 = sha256_hex(&bytes);
            let meta_path = self
                .config
                .dir
                .join("solvers")
                .join(format!("{binary_sha256}.version"));
            let version = match fs::read_to_string(&meta_path)
                .ok()
                .map(|text| text.trim().to_string())
                .filter(|version| !version.is_empty())
            {
                Some(version) => version,
                None => {
                    let version = probe_solver_version(z3)?;
                    let _ = write_small_atomic(&meta_path, &format!("{version}\n"));
                    version
                }
            };
            self.solver = Some(SolverId::new("z3", &version, &binary_sha256, "ALL", &[]));
        }
        Ok(self
            .solver
            .clone()
            .expect("solver identity initialized above"))
    }

    pub fn lookup(&self, fp: &Fingerprint) -> Option<CacheEntry> {
        self.store.as_ref()?.lookup(fp)
    }

    pub fn put(&self, entry: &CacheEntry) -> CacheResult<()> {
        self.store
            .as_ref()
            .ok_or_else(|| CacheError::new("proof cache is disabled"))?
            .put(entry)
    }

    /// Negative memo for optional proof queries: a completed `sat` answer means
    /// this guard is not provable, so caching it never claims a proof and only
    /// avoids repeating the same optional solver call.
    pub fn proof_sat_lookup(&self, fp: &Fingerprint) -> bool {
        self.config.reads() && self.store.as_ref().is_some_and(|store| store.proof_sat(fp))
    }

    pub fn put_proof_sat(&self, fp: &Fingerprint) {
        if let Some(store) = &self.store {
            let _ = store.put_proof_sat(fp);
        }
    }

    pub fn record_hit(&mut self) {
        self.counters.hits = self.counters.hits.saturating_add(1);
    }

    pub fn record_reused_refuted(&mut self) {
        self.counters.reused_refuted = self.counters.reused_refuted.saturating_add(1);
    }

    pub fn record_miss(&mut self) {
        self.counters.misses = self.counters.misses.saturating_add(1);
    }

    pub fn record_write(&mut self) {
        self.counters.writes = self.counters.writes.saturating_add(1);
    }

    pub fn record_verified_hit(&mut self) {
        self.counters.verified_hits = self.counters.verified_hits.saturating_add(1);
    }
}

fn probe_solver_version(path: &str) -> CacheResult<String> {
    let output = std::process::Command::new(path)
        .arg("--version")
        .output()
        .map_err(|e| CacheError::new(format!("cannot run solver {path} --version: {e}")))?;
    if !output.status.success() {
        return Err(CacheError::new(format!(
            "solver {path} --version failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let line = stdout.lines().next().unwrap_or("").trim();
    let version = line
        .strip_prefix("Z3 version ")
        .unwrap_or(line)
        .split_whitespace()
        .next()
        .unwrap_or("")
        .to_string();
    if version.is_empty() {
        return Err(CacheError::new(format!(
            "solver {path} --version produced no version"
        )));
    }
    Ok(version)
}

fn write_small_atomic(path: &Path, data: &str) -> CacheResult<()> {
    let parent = path
        .parent()
        .ok_or_else(|| CacheError::new("metadata path has no parent directory"))?;
    fs::create_dir_all(parent)?;
    let tmp = parent.join(format!(
        ".{}.{}.{}.tmp",
        path.file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("meta"),
        std::process::id(),
        NEXT_TEMP.fetch_add(1, Ordering::Relaxed)
    ));
    let written = (|| -> io::Result<()> {
        let mut file = fs::File::create(&tmp)?;
        file.write_all(data.as_bytes())?;
        file.sync_all()?;
        drop(file);
        #[cfg(windows)]
        if path.exists() {
            fs::remove_file(path)?;
        }
        fs::rename(&tmp, path)?;
        Ok(())
    })();
    if written.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    written.map_err(CacheError::from)
}

pub fn identify_solver(path: &str) -> CacheResult<SolverId> {
    let bytes = fs::read(path)
        .map_err(|e| CacheError::new(format!("cannot read solver binary {path}: {e}")))?;
    let binary_sha256 = sha256_hex(&bytes);
    let version = probe_solver_version(path)?;
    Ok(SolverId::new("z3", &version, &binary_sha256, "ALL", &[]))
}

pub struct CacheStore {
    dir: PathBuf,
}

impl CacheStore {
    pub fn new(dir: impl Into<PathBuf>) -> Self {
        Self { dir: dir.into() }
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn entry_path(&self, key: &str) -> PathBuf {
        let prefix = key.get(..2).unwrap_or(key);
        self.dir.join(prefix).join(format!("{key}.json"))
    }

    fn touch(&self, key: &str) {
        let path = self.entry_path(key);
        if let Ok(file) = fs::OpenOptions::new().write(true).open(path) {
            let _ = file.set_modified(SystemTime::now());
        }
    }

    pub fn load(&self, key: &str) -> Option<CacheEntry> {
        if !valid_key(key) {
            return None;
        }
        let text = fs::read_to_string(self.entry_path(key)).ok()?;
        let entry = CacheEntry::from_json(&text).ok()?;
        if entry.key == key && entry.is_valid() {
            self.touch(key);
            Some(entry)
        } else {
            None
        }
    }

    pub fn lookup(&self, fp: &Fingerprint) -> Option<CacheEntry> {
        let entry = self.load(&fp.key)?;
        (entry.vc_digest == fp.vc_digest
            && entry.encoding == fp.encoding
            && entry.solver == fp.solver)
            .then_some(entry)
    }

    fn proof_sat_path(&self, key: &str) -> PathBuf {
        self.dir.join("proof-sat").join(format!("{key}.sat"))
    }

    pub fn proof_sat(&self, fp: &Fingerprint) -> bool {
        if !valid_key(&fp.key) {
            return false;
        }
        fs::read_to_string(self.proof_sat_path(&fp.key))
            .ok()
            .is_some_and(|text| text.trim() == fp.vc_digest)
    }

    pub fn put_proof_sat(&self, fp: &Fingerprint) -> CacheResult<()> {
        if !valid_key(&fp.key) {
            return Err(CacheError::new("invalid cache key"));
        }
        write_small_atomic(
            &self.proof_sat_path(&fp.key),
            &format!("{}\n", fp.vc_digest),
        )
    }

    pub fn put(&self, entry: &CacheEntry) -> CacheResult<()> {
        if !valid_key(&entry.key) {
            return Err(CacheError::new("invalid cache key"));
        }
        if !entry.is_valid() {
            return Err(CacheError::new("refusing to store invalid cache entry"));
        }
        let path = self.entry_path(&entry.key);
        let parent = path
            .parent()
            .ok_or_else(|| CacheError::new("cache entry has no parent directory"))?;
        fs::create_dir_all(parent)?;
        let tmp = parent.join(format!(
            ".{}.{}.{}.tmp",
            entry.key,
            std::process::id(),
            NEXT_TEMP.fetch_add(1, Ordering::Relaxed)
        ));
        let data = entry.to_json();
        let written = (|| -> io::Result<()> {
            let mut file = fs::File::create(&tmp)?;
            file.write_all(data.as_bytes())?;
            file.sync_all()?;
            drop(file);
            #[cfg(windows)]
            if path.exists() {
                fs::remove_file(&path)?;
            }
            fs::rename(&tmp, &path)?;
            Ok(())
        })();
        if written.is_err() {
            let _ = fs::remove_file(&tmp);
        }
        written.map_err(CacheError::from)
    }
}

// ---------------------------------------------------------------------------
// Incremental check baseline (`--changed`)
// ---------------------------------------------------------------------------

pub const BASELINE_SCHEMA: &str = "axiom.check-baseline.v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolHashes {
    pub contract: String,
    pub body: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Baseline {
    pub schema: String,
    pub snapshot: String,
    pub symbols: BTreeMap<String, SymbolHashes>,
}

impl Baseline {
    pub fn new(snapshot: impl Into<String>) -> Self {
        Self {
            schema: BASELINE_SCHEMA.to_string(),
            snapshot: snapshot.into(),
            symbols: BTreeMap::new(),
        }
    }

    pub fn to_json(&self) -> String {
        let symbols = self
            .symbols
            .iter()
            .map(|(name, hashes)| {
                (
                    name.clone(),
                    Json::object([
                        ("contract", Json::String(hashes.contract.clone())),
                        ("body", Json::String(hashes.body.clone())),
                    ]),
                )
            })
            .collect();
        Json::object([
            ("schema", Json::String(self.schema.clone())),
            ("snapshot", Json::String(self.snapshot.clone())),
            ("symbols", Json::Object(symbols)),
        ])
        .to_json()
    }

    pub fn from_json(text: &str) -> CacheResult<Self> {
        let value = Json::parse(text)?;
        let map = value.as_object()?;
        let schema = field_string(map, "schema")?;
        if schema != BASELINE_SCHEMA {
            return Err(CacheError::new("unsupported baseline schema"));
        }
        let snapshot = field_string(map, "snapshot")?;
        let symbol_values = map
            .get("symbols")
            .ok_or_else(|| CacheError::new("baseline.symbols missing"))?
            .as_object()?;
        let mut symbols = BTreeMap::new();
        for (name, value) in symbol_values {
            let fields = value.as_object()?;
            symbols.insert(
                name.clone(),
                SymbolHashes {
                    contract: field_string(fields, "contract")?,
                    body: field_string(fields, "body")?,
                },
            );
        }
        Ok(Self {
            schema,
            snapshot,
            symbols,
        })
    }
}

pub fn baseline_key(root_path: &str) -> String {
    let path = Path::new(root_path);
    let absolute = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map(|dir| dir.join(path))
            .unwrap_or_else(|_| path.to_path_buf())
    };
    let canonical = fs::canonicalize(&absolute).unwrap_or(absolute);
    sha256_hex(canonical.to_string_lossy().as_bytes())
}

pub const TEST_BASELINE_SCHEMA: &str = "axiom.test-selection.v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestBaseline {
    pub schema: String,
    pub snapshot: String,
    pub symbols: BTreeMap<String, SymbolHashes>,
    pub tests: BTreeMap<String, SymbolHashes>,
}

fn symbol_map_json(map: &BTreeMap<String, SymbolHashes>) -> Json {
    Json::Object(
        map.iter()
            .map(|(name, hashes)| {
                (
                    name.clone(),
                    Json::object([
                        ("contract", Json::String(hashes.contract.clone())),
                        ("body", Json::String(hashes.body.clone())),
                    ]),
                )
            })
            .collect(),
    )
}

fn parse_symbol_map(value: &Json) -> CacheResult<BTreeMap<String, SymbolHashes>> {
    let mut symbols = BTreeMap::new();
    for (name, value) in value.as_object()? {
        let fields = value.as_object()?;
        symbols.insert(
            name.clone(),
            SymbolHashes {
                contract: field_string(fields, "contract")?,
                body: field_string(fields, "body")?,
            },
        );
    }
    Ok(symbols)
}

impl TestBaseline {
    pub fn new(snapshot: impl Into<String>) -> Self {
        Self {
            schema: TEST_BASELINE_SCHEMA.to_string(),
            snapshot: snapshot.into(),
            symbols: BTreeMap::new(),
            tests: BTreeMap::new(),
        }
    }

    pub fn to_json(&self) -> String {
        Json::object([
            ("schema", Json::String(self.schema.clone())),
            ("snapshot", Json::String(self.snapshot.clone())),
            ("symbols", symbol_map_json(&self.symbols)),
            ("tests", symbol_map_json(&self.tests)),
        ])
        .to_json()
    }

    pub fn from_json(text: &str) -> CacheResult<Self> {
        let value = Json::parse(text)?;
        let map = value.as_object()?;
        let schema = field_string(map, "schema")?;
        if schema != TEST_BASELINE_SCHEMA {
            return Err(CacheError::new("unsupported test baseline schema"));
        }
        let snapshot = field_string(map, "snapshot")?;
        let symbols = parse_symbol_map(
            map.get("symbols")
                .ok_or_else(|| CacheError::new("test baseline.symbols missing"))?,
        )?;
        let tests = parse_symbol_map(
            map.get("tests")
                .ok_or_else(|| CacheError::new("test baseline.tests missing"))?,
        )?;
        Ok(Self {
            schema,
            snapshot,
            symbols,
            tests,
        })
    }
}

pub fn baseline_path(dir: &Path, root_path: &str) -> PathBuf {
    dir.join("baselines")
        .join(format!("{}.json", baseline_key(root_path)))
}

pub fn test_baseline_path(dir: &Path, root_path: &str) -> PathBuf {
    dir.join("test-baselines")
        .join(format!("{}.json", baseline_key(root_path)))
}

pub fn load_test_baseline(dir: &Path, root_path: &str) -> Option<TestBaseline> {
    let text = fs::read_to_string(test_baseline_path(dir, root_path)).ok()?;
    TestBaseline::from_json(&text).ok()
}

pub fn save_test_baseline(dir: &Path, root_path: &str, baseline: &TestBaseline) -> CacheResult<()> {
    if baseline.schema != TEST_BASELINE_SCHEMA || baseline.snapshot.is_empty() {
        return Err(CacheError::new("refusing to store invalid test baseline"));
    }
    write_small_atomic(&test_baseline_path(dir, root_path), &baseline.to_json())
}

pub fn load_baseline(dir: &Path, root_path: &str) -> Option<Baseline> {
    let path = baseline_path(dir, root_path);
    let text = fs::read_to_string(path).ok()?;
    Baseline::from_json(&text).ok()
}

pub fn save_baseline(dir: &Path, root_path: &str, baseline: &Baseline) -> CacheResult<()> {
    if baseline.schema != BASELINE_SCHEMA || baseline.snapshot.is_empty() {
        return Err(CacheError::new("refusing to store invalid baseline"));
    }
    let path = baseline_path(dir, root_path);
    let parent = path
        .parent()
        .ok_or_else(|| CacheError::new("baseline has no parent directory"))?;
    fs::create_dir_all(parent)?;
    let tmp = parent.join(format!(
        ".baseline.{}.{}.tmp",
        std::process::id(),
        NEXT_TEMP.fetch_add(1, Ordering::Relaxed)
    ));
    let data = baseline.to_json();
    let written = (|| -> io::Result<()> {
        let mut file = fs::File::create(&tmp)?;
        file.write_all(data.as_bytes())?;
        file.sync_all()?;
        drop(file);
        #[cfg(windows)]
        if path.exists() {
            fs::remove_file(&path)?;
        }
        fs::rename(&tmp, &path)?;
        Ok(())
    })();
    if written.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    written.map_err(CacheError::from)
}

// ---------------------------------------------------------------------------
// Cache observability: inventory, LRU pruning and clearing (V5)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CacheInventory {
    pub entries: u64,
    pub invalid_entries: u64,
    pub baselines: u64,
    pub metadata: u64,
    pub temp_files: u64,
    pub bytes: u64,
}

impl CacheInventory {
    pub fn json(&self) -> String {
        format!(
            "{{\"entries\":{},\"invalid_entries\":{},\"baselines\":{},\"metadata\":{},\"temp_files\":{},\"bytes\":{}}}",
            self.entries,
            self.invalid_entries,
            self.baselines,
            self.metadata,
            self.temp_files,
            self.bytes
        )
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CacheMutation {
    pub removed: u64,
    pub freed_bytes: u64,
    pub remaining_files: u64,
    pub remaining_bytes: u64,
}

impl CacheMutation {
    pub fn json(&self) -> String {
        format!(
            "{{\"removed\":{},\"freed_bytes\":{},\"remaining_files\":{},\"remaining_bytes\":{}}}",
            self.removed, self.freed_bytes, self.remaining_files, self.remaining_bytes
        )
    }
}

#[derive(Clone, Debug)]
struct ManagedFile {
    path: PathBuf,
    size: u64,
    modified: Option<SystemTime>,
    kind: ManagedKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ManagedKind {
    Entry,
    Baseline,
    Metadata,
    Temp,
}

fn managed_files(dir: &Path) -> Vec<ManagedFile> {
    let mut out = Vec::new();
    let Ok(read) = fs::read_dir(dir) else {
        return out;
    };
    for entry in read.flatten() {
        let path = entry.path();
        if !path.is_dir() {
            continue;
        }
        let Some(dir_name) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        let is_shard = dir_name.len() == 2
            && dir_name
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
        let is_baselines = dir_name == "baselines" || dir_name == "test-baselines";
        let is_solvers = dir_name == "solvers";
        let is_proof_sat = dir_name == "proof-sat";
        if !is_shard && !is_baselines && !is_solvers && !is_proof_sat {
            continue;
        }
        let Ok(files) = fs::read_dir(&path) else {
            continue;
        };
        for file in files.flatten() {
            let file_path = file.path();
            if !file_path.is_file() {
                continue;
            }
            let Some(name) = file_path.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            let kind = if name.starts_with('.') && name.ends_with(".tmp") {
                ManagedKind::Temp
            } else if is_shard {
                if let Some(key) = name.strip_suffix(".json")
                    && valid_key(key)
                    && key.starts_with(dir_name)
                {
                    ManagedKind::Entry
                } else {
                    continue;
                }
            } else if is_baselines && name.ends_with(".json") {
                ManagedKind::Baseline
            } else if is_solvers || (is_proof_sat && name.ends_with(".sat")) {
                ManagedKind::Metadata
            } else {
                continue;
            };
            let meta = match file.metadata() {
                Ok(meta) => meta,
                Err(_) => continue,
            };
            out.push(ManagedFile {
                path: file_path,
                size: meta.len(),
                modified: meta.modified().ok(),
                kind,
            });
        }
    }
    out.sort_by(|a, b| a.path.cmp(&b.path));
    out
}

fn entry_valid_without_touch(path: &Path, key: &str) -> bool {
    let Ok(text) = fs::read_to_string(path) else {
        return false;
    };
    let Ok(entry) = CacheEntry::from_json(&text) else {
        return false;
    };
    entry.key == key && entry.is_valid()
}

pub fn inventory(dir: &Path) -> CacheInventory {
    let mut inventory = CacheInventory::default();
    for file in managed_files(dir) {
        inventory.bytes = inventory.bytes.saturating_add(file.size);
        match file.kind {
            ManagedKind::Entry => {
                let key = file
                    .path
                    .file_stem()
                    .and_then(|stem| stem.to_str())
                    .unwrap_or("");
                if entry_valid_without_touch(&file.path, key) {
                    inventory.entries += 1;
                } else {
                    inventory.invalid_entries += 1;
                }
            }
            ManagedKind::Baseline => inventory.baselines += 1,
            ManagedKind::Metadata => inventory.metadata += 1,
            ManagedKind::Temp => inventory.temp_files += 1,
        }
    }
    inventory
}

fn cleanup_empty_dirs(dir: &Path) {
    let Ok(read) = fs::read_dir(dir) else {
        return;
    };
    for entry in read.flatten() {
        let path = entry.path();
        if !path.is_dir() {
            continue;
        }
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let managed = name == "baselines"
            || name == "test-baselines"
            || name == "solvers"
            || name == "proof-sat"
            || (name.len() == 2 && name.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
        if managed
            && fs::read_dir(&path)
                .map(|mut it| it.next().is_none())
                .unwrap_or(false)
        {
            let _ = fs::remove_dir(&path);
        }
    }
}

pub fn prune_cache(dir: &Path, max_bytes: u64) -> CacheMutation {
    let mut files = managed_files(dir);
    let mut total: u64 = files.iter().map(|file| file.size).sum();
    files.sort_by(|a, b| {
        a.modified
            .cmp(&b.modified)
            .then_with(|| a.path.cmp(&b.path))
    });
    let mut mutation = CacheMutation::default();
    let mut idx = 0;
    while total > max_bytes && idx < files.len() {
        let file = &files[idx];
        if fs::remove_file(&file.path).is_ok() {
            total = total.saturating_sub(file.size);
            mutation.removed += 1;
            mutation.freed_bytes = mutation.freed_bytes.saturating_add(file.size);
            files.remove(idx);
        } else {
            idx += 1;
        }
    }
    mutation.remaining_files = files.len() as u64;
    mutation.remaining_bytes = total;
    cleanup_empty_dirs(dir);
    mutation
}

pub fn clear_cache(dir: &Path) -> CacheMutation {
    let files = managed_files(dir);
    let mut mutation = CacheMutation::default();
    for file in &files {
        if fs::remove_file(&file.path).is_ok() {
            mutation.removed += 1;
            mutation.freed_bytes = mutation.freed_bytes.saturating_add(file.size);
        }
    }
    cleanup_empty_dirs(dir);
    mutation
}

// ---------------------------------------------------------------------------
// Canonical SMT-LIB query normalization
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum SExpr {
    Atom(String),
    Str(String),
    List(Vec<SExpr>),
}

impl SExpr {
    fn render(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    fn write(&self, out: &mut String) {
        match self {
            Self::Atom(atom) => out.push_str(atom),
            Self::Str(inner) => {
                out.push('"');
                out.push_str(inner);
                out.push('"');
            }
            Self::List(items) => {
                out.push('(');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    item.write(out);
                }
                out.push(')');
            }
        }
    }

    fn as_atom(&self) -> Option<&str> {
        match self {
            Self::Atom(atom) => Some(atom),
            _ => None,
        }
    }
}

struct SexprParser<'a> {
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> SexprParser<'a> {
    fn parse(text: &'a str) -> CacheResult<Vec<SExpr>> {
        let mut parser = Self {
            text,
            bytes: text.as_bytes(),
            pos: 0,
        };
        let mut commands = Vec::new();
        loop {
            parser.skip_ws();
            if parser.pos >= parser.bytes.len() {
                break;
            }
            let expr = parser.expr()?;
            if !matches!(expr, SExpr::List(_)) {
                return Err(CacheError::new("SMT-LIB top-level form must be a list"));
            }
            commands.push(expr);
        }
        Ok(commands)
    }

    fn skip_ws(&mut self) {
        loop {
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
                self.pos += 1;
            }
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b';' {
                while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                    self.pos += 1;
                }
                continue;
            }
            break;
        }
    }

    fn expr(&mut self) -> CacheResult<SExpr> {
        self.skip_ws();
        let byte = *self
            .bytes
            .get(self.pos)
            .ok_or_else(|| CacheError::new("unexpected end of SMT-LIB query"))?;
        match byte {
            b'(' => {
                self.pos += 1;
                let mut items = Vec::new();
                loop {
                    self.skip_ws();
                    match self.bytes.get(self.pos).copied() {
                        Some(b')') => {
                            self.pos += 1;
                            break;
                        }
                        Some(_) => items.push(self.expr()?),
                        None => {
                            return Err(CacheError::new("unterminated SMT-LIB list"));
                        }
                    }
                }
                Ok(SExpr::List(items))
            }
            b')' => Err(CacheError::new("unexpected ')' in SMT-LIB query")),
            b'"' => self.string(),
            b'|' => self.quoted_symbol(),
            _ => Ok(SExpr::Atom(self.atom()?)),
        }
    }

    fn string(&mut self) -> CacheResult<SExpr> {
        self.pos += 1;
        let mut inner = String::new();
        loop {
            if self.pos >= self.bytes.len() {
                return Err(CacheError::new("unterminated SMT-LIB string"));
            }
            if self.bytes[self.pos] == b'"' {
                if self.bytes.get(self.pos + 1) == Some(&b'"') {
                    inner.push_str("\"\"");
                    self.pos += 2;
                } else {
                    self.pos += 1;
                    break;
                }
            } else {
                let ch = self.text[self.pos..]
                    .chars()
                    .next()
                    .ok_or_else(|| CacheError::new("invalid UTF-8 in SMT-LIB string"))?;
                inner.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Ok(SExpr::Str(inner))
    }

    fn quoted_symbol(&mut self) -> CacheResult<SExpr> {
        let start = self.pos;
        self.pos += 1;
        loop {
            if self.pos >= self.bytes.len() {
                return Err(CacheError::new("unterminated quoted SMT-LIB symbol"));
            }
            if self.bytes[self.pos] == b'|' {
                self.pos += 1;
                break;
            }
            if self.bytes[self.pos] == b'\\' && self.pos + 1 < self.bytes.len() {
                self.pos += 2;
            } else {
                self.pos += 1;
            }
        }
        Ok(SExpr::Atom(self.text[start..self.pos].to_string()))
    }

    fn atom(&mut self) -> CacheResult<String> {
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_whitespace() || matches!(b, b'(' | b')' | b';' | b'"') {
                break;
            }
            self.pos += 1;
        }
        if start == self.pos {
            return Err(CacheError::new("empty SMT-LIB atom"));
        }
        Ok(self.text[start..self.pos].to_string())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeclKind {
    Const,
    Fun,
    Defun,
}

#[derive(Clone)]
struct DeclInfo {
    kind: DeclKind,
    params: Vec<String>,
    body: Option<SExpr>,
}

fn parse_decl(command: &SExpr, name_out: &mut String, info_out: &mut DeclInfo) -> bool {
    let SExpr::List(items) = command else {
        return false;
    };
    let Some(head) = items.first().and_then(SExpr::as_atom) else {
        return false;
    };
    let kind = match head {
        "declare-const" if items.len() == 3 => DeclKind::Const,
        "declare-fun" if items.len() >= 4 => DeclKind::Fun,
        "define-fun" | "define-fun-rec" if items.len() == 5 => DeclKind::Defun,
        _ => return false,
    };
    let Some(name) = items.get(1).and_then(SExpr::as_atom) else {
        return false;
    };
    *name_out = name.to_string();
    let mut params = Vec::new();
    let mut body = None;
    if kind == DeclKind::Defun {
        if let Some(SExpr::List(bindings)) = items.get(2) {
            for binding in bindings {
                if let SExpr::List(parts) = binding
                    && let Some(param) = parts.first().and_then(SExpr::as_atom)
                {
                    params.push(param.to_string());
                }
            }
        }
        body = items.get(4).cloned();
    }
    *info_out = DeclInfo { kind, params, body };
    true
}

fn is_resource_option(command: &SExpr) -> bool {
    matches!(
        command,
        SExpr::List(items)
            if items.first().and_then(SExpr::as_atom) == Some("set-option")
                && matches!(
                    items.get(1).and_then(SExpr::as_atom),
                    Some(":timeout" | ":memory_max_size")
                )
    )
}

// Name-independent structural key used to order assertions before assigning
// canonical names, so reordering equivalent assertions does not change the key.
fn erased_key(expr: &SExpr, decls: &HashMap<String, DeclInfo>, bound: &[String]) -> String {
    match expr {
        SExpr::Atom(name) => {
            if bound.iter().any(|b| b == name) || decls.contains_key(name) {
                "_".into()
            } else {
                name.clone()
            }
        }
        SExpr::Str(inner) => format!("\"{inner}\""),
        SExpr::List(items) => {
            let head = items.first().and_then(SExpr::as_atom);
            if matches!(head, Some("forall" | "exists"))
                && items.len() == 3
                && let SExpr::List(bindings) = &items[1]
            {
                let mut inner_bound = bound.to_vec();
                let mut parts = Vec::with_capacity(bindings.len());
                for binding in bindings {
                    if let SExpr::List(parts_b) = binding
                        && let Some(name) = parts_b.first().and_then(SExpr::as_atom)
                    {
                        inner_bound.push(name.to_string());
                        let mut rendered = vec!["_".to_string()];
                        for extra in parts_b.iter().skip(1) {
                            rendered.push(erased_key(extra, decls, bound));
                        }
                        parts.push(format!("({})", rendered.join(" ")));
                    } else {
                        parts.push(erased_key(binding, decls, bound));
                    }
                }
                let body = erased_key(&items[2], decls, &inner_bound);
                return format!("({} ({}) {})", head.unwrap(), parts.join(" "), body);
            }
            if head == Some("let")
                && items.len() == 3
                && let SExpr::List(bindings) = &items[1]
            {
                let mut inner_bound = bound.to_vec();
                let mut parts = Vec::with_capacity(bindings.len());
                for binding in bindings {
                    if let SExpr::List(parts_b) = binding
                        && let Some(name) = parts_b.first().and_then(SExpr::as_atom)
                    {
                        let value = parts_b
                            .get(1)
                            .map(|value| erased_key(value, decls, bound))
                            .unwrap_or_else(|| "true".into());
                        parts.push(format!("(_ {value})"));
                        inner_bound.push(name.to_string());
                    } else {
                        parts.push(erased_key(binding, decls, bound));
                    }
                }
                let body = erased_key(&items[2], decls, &inner_bound);
                return format!("(let ({}) {body})", parts.join(" "));
            }
            let rendered = items
                .iter()
                .map(|item| erased_key(item, decls, bound))
                .collect::<Vec<_>>()
                .join(" ");
            format!("({rendered})")
        }
    }
}

struct NameAssigner<'a> {
    decls: &'a HashMap<String, DeclInfo>,
    map: HashMap<String, String>,
    next_const: usize,
    next_fun: usize,
    expanding: HashSet<String>,
}

impl<'a> NameAssigner<'a> {
    fn new(decls: &'a HashMap<String, DeclInfo>) -> Self {
        Self {
            decls,
            map: HashMap::new(),
            next_const: 0,
            next_fun: 0,
            expanding: HashSet::new(),
        }
    }

    fn assign_expr(&mut self, expr: &SExpr, bound: &mut Vec<String>) {
        match expr {
            SExpr::Atom(name) => {
                if bound.iter().any(|b| b == name) {
                    return;
                }
                let Some(decl) = self.decls.get(name) else {
                    return;
                };
                if !self.map.contains_key(name) {
                    let canonical = match decl.kind {
                        DeclKind::Const => {
                            let id = self.next_const;
                            self.next_const += 1;
                            format!("vc_c{id}")
                        }
                        DeclKind::Fun | DeclKind::Defun => {
                            let id = self.next_fun;
                            self.next_fun += 1;
                            format!("vc_f{id}")
                        }
                    };
                    self.map.insert(name.clone(), canonical);
                    if let Some(body) = &decl.body
                        && self.expanding.insert(name.clone())
                    {
                        let old_len = bound.len();
                        bound.extend(decl.params.iter().cloned());
                        self.assign_expr(body, bound);
                        bound.truncate(old_len);
                        self.expanding.remove(name);
                    }
                }
            }
            SExpr::Str(_) => {}
            SExpr::List(items) => {
                let head = items.first().and_then(SExpr::as_atom);
                if matches!(head, Some("forall" | "exists"))
                    && items.len() == 3
                    && let SExpr::List(bindings) = &items[1]
                {
                    let old_len = bound.len();
                    for binding in bindings {
                        if let SExpr::List(parts) = binding
                            && let Some(name) = parts.first().and_then(SExpr::as_atom)
                        {
                            bound.push(name.to_string());
                        }
                    }
                    self.assign_expr(&items[2], bound);
                    bound.truncate(old_len);
                } else if head == Some("let")
                    && items.len() == 3
                    && let SExpr::List(bindings) = &items[1]
                {
                    let old_len = bound.len();
                    for binding in bindings {
                        if let SExpr::List(parts) = binding
                            && let Some(value) = parts.get(1)
                        {
                            self.assign_expr(value, bound);
                        }
                    }
                    for binding in bindings {
                        if let SExpr::List(parts) = binding
                            && let Some(name) = parts.first().and_then(SExpr::as_atom)
                        {
                            bound.push(name.to_string());
                        }
                    }
                    self.assign_expr(&items[2], bound);
                    bound.truncate(old_len);
                } else {
                    for item in items {
                        self.assign_expr(item, bound);
                    }
                }
            }
        }
    }
}

struct Renamer<'a> {
    map: &'a HashMap<String, String>,
    next_bound: usize,
}

impl Renamer<'_> {
    fn expr(&mut self, expr: &SExpr, env: &mut Vec<(String, String)>) -> SExpr {
        match expr {
            SExpr::Atom(name) => {
                if let Some((_, canonical)) = env.iter().rev().find(|(old, _)| old == name) {
                    return SExpr::Atom(canonical.clone());
                }
                SExpr::Atom(self.map.get(name).cloned().unwrap_or_else(|| name.clone()))
            }
            SExpr::Str(inner) => SExpr::Str(inner.clone()),
            SExpr::List(items) => {
                let head = items.first().and_then(SExpr::as_atom);
                if matches!(head, Some("forall" | "exists"))
                    && items.len() == 3
                    && let SExpr::List(bindings) = &items[1]
                {
                    let old_len = env.len();
                    let mut new_bindings = Vec::with_capacity(bindings.len());
                    for binding in bindings {
                        if let SExpr::List(parts) = binding
                            && let Some(name) = parts.first().and_then(SExpr::as_atom)
                        {
                            let canonical = format!("vc_b{}", self.next_bound);
                            self.next_bound += 1;
                            env.push((name.to_string(), canonical.clone()));
                            let mut rebuilt = vec![SExpr::Atom(canonical)];
                            rebuilt.extend(parts.iter().skip(1).cloned());
                            new_bindings.push(SExpr::List(rebuilt));
                        } else {
                            new_bindings.push(binding.clone());
                        }
                    }
                    let body = self.expr(&items[2], env);
                    let result = SExpr::List(vec![
                        SExpr::Atom(head.unwrap().to_string()),
                        SExpr::List(new_bindings),
                        body,
                    ]);
                    env.truncate(old_len);
                    return result;
                }
                if head == Some("let")
                    && items.len() == 3
                    && let SExpr::List(bindings) = &items[1]
                {
                    let old_len = env.len();
                    let mut new_bindings = Vec::with_capacity(bindings.len());
                    let mut pending = Vec::new();
                    for binding in bindings {
                        if let SExpr::List(parts) = binding
                            && let Some(name) = parts.first().and_then(SExpr::as_atom)
                        {
                            let value = parts
                                .get(1)
                                .map(|value| self.expr(value, env))
                                .unwrap_or(SExpr::Atom("true".into()));
                            let canonical = format!("vc_b{}", self.next_bound);
                            self.next_bound += 1;
                            pending.push((name.to_string(), canonical.clone()));
                            new_bindings.push(SExpr::List(vec![SExpr::Atom(canonical), value]));
                        } else {
                            new_bindings.push(binding.clone());
                        }
                    }
                    env.extend(pending);
                    let body = self.expr(&items[2], env);
                    let result = SExpr::List(vec![
                        SExpr::Atom("let".into()),
                        SExpr::List(new_bindings),
                        body,
                    ]);
                    env.truncate(old_len);
                    return result;
                }
                SExpr::List(items.iter().map(|item| self.expr(item, env)).collect())
            }
        }
    }
}

fn collect_datatype_command_symbols(command: &SExpr, out: &mut Vec<String>) {
    let SExpr::List(items) = command else {
        return;
    };
    let Some(head) = items.first().and_then(SExpr::as_atom) else {
        return;
    };
    match head {
        "declare-sort" | "define-sort" => {
            if let Some(name) = items.get(1).and_then(SExpr::as_atom) {
                out.push(name.to_string());
            }
        }
        "declare-datatype" => {
            if let Some(name) = items.get(1).and_then(SExpr::as_atom) {
                out.push(name.to_string());
            }
            if let Some(SExpr::List(ctors)) = items.get(2) {
                for ctor in ctors {
                    match ctor {
                        SExpr::Atom(name) => out.push(name.clone()),
                        SExpr::List(parts) => {
                            if let Some(name) = parts.first().and_then(SExpr::as_atom) {
                                out.push(name.to_string());
                            }
                            for selector in parts.iter().skip(1) {
                                if let SExpr::List(sel) = selector
                                    && let Some(name) = sel.first().and_then(SExpr::as_atom)
                                {
                                    out.push(name.to_string());
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        "declare-datatypes" => {
            if let Some(SExpr::List(sorts)) = items.get(1) {
                for sort in sorts {
                    if let SExpr::List(parts) = sort
                        && let Some(name) = parts.first().and_then(SExpr::as_atom)
                    {
                        out.push(name.to_string());
                    }
                }
            }
            if let Some(SExpr::List(defs)) = items.get(2) {
                for def in defs {
                    let SExpr::List(ctors) = def else {
                        continue;
                    };
                    for ctor in ctors {
                        match ctor {
                            SExpr::Atom(name) => out.push(name.clone()),
                            SExpr::List(parts) => {
                                if let Some(name) = parts.first().and_then(SExpr::as_atom) {
                                    out.push(name.to_string());
                                }
                                for selector in parts.iter().skip(1) {
                                    if let SExpr::List(sel) = selector
                                        && let Some(name) = sel.first().and_then(SExpr::as_atom)
                                    {
                                        out.push(name.to_string());
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

pub fn canonicalize_query(query: &str) -> CacheResult<String> {
    let commands = SexprParser::parse(query)?;
    let mut decls: HashMap<String, DeclInfo> = HashMap::new();
    let mut commands_without_options = Vec::with_capacity(commands.len());
    for command in commands {
        if is_resource_option(&command) {
            continue;
        }
        let mut name = String::new();
        let mut info = DeclInfo {
            kind: DeclKind::Fun,
            params: Vec::new(),
            body: None,
        };
        if parse_decl(&command, &mut name, &mut info) {
            decls.insert(name, info);
        }
        commands_without_options.push(command);
    }

    let mut dt_symbols = Vec::new();
    for command in &commands_without_options {
        collect_datatype_command_symbols(command, &mut dt_symbols);
    }
    let mut dt_map: HashMap<String, String> = HashMap::new();
    for symbol in &dt_symbols {
        if !dt_map.contains_key(symbol) {
            let canonical = format!("vc_d{}", dt_map.len());
            dt_map.insert(symbol.clone(), canonical);
        }
    }
    let mut sort_decls = decls.clone();
    for symbol in &dt_symbols {
        sort_decls
            .entry(symbol.clone())
            .or_insert_with(|| DeclInfo {
                kind: DeclKind::Const,
                params: Vec::new(),
                body: None,
            });
    }

    let mut ordered_non_decls: Vec<&SExpr> = commands_without_options
        .iter()
        .filter(|command| {
            let mut name = String::new();
            let mut info = DeclInfo {
                kind: DeclKind::Fun,
                params: Vec::new(),
                body: None,
            };
            !parse_decl(command, &mut name, &mut info)
        })
        .collect();
    ordered_non_decls.sort_by(|a, b| {
        let ka = erased_key(a, &sort_decls, &[]);
        let kb = erased_key(b, &sort_decls, &[]);
        ka.cmp(&kb)
    });

    let mut assigner = NameAssigner::new(&decls);
    let mut bound = Vec::new();
    for command in &ordered_non_decls {
        assigner.assign_expr(command, &mut bound);
    }
    for (name, canonical) in &dt_map {
        assigner
            .map
            .entry(name.clone())
            .or_insert_with(|| canonical.clone());
    }

    let mut renamer = Renamer {
        map: &assigner.map,
        next_bound: 0,
    };
    let mut declarations = Vec::new();
    let mut assertions = Vec::new();
    let mut others = Vec::new();
    let mut checks = Vec::new();
    for command in &commands_without_options {
        let SExpr::List(items) = command else {
            continue;
        };
        let head = items.first().and_then(SExpr::as_atom);
        if let Some(head) = head {
            match head {
                "assert" => {
                    let mut env = Vec::new();
                    assertions.push(renamer.expr(command, &mut env).render());
                    continue;
                }
                "check-sat" | "check-sat-assuming" => {
                    let mut env = Vec::new();
                    checks.push(renamer.expr(command, &mut env).render());
                    continue;
                }
                "declare-const" if items.len() == 3 => {
                    let Some(name) = items[1].as_atom() else {
                        return Err(CacheError::new("declare-const name must be a symbol"));
                    };
                    let Some(canonical) = assigner.map.get(name) else {
                        continue;
                    };
                    let mut env = Vec::new();
                    let sort = renamer.expr(&items[2], &mut env);
                    declarations.push(
                        SExpr::List(vec![
                            SExpr::Atom("declare-const".into()),
                            SExpr::Atom(canonical.clone()),
                            sort,
                        ])
                        .render(),
                    );
                    continue;
                }
                "declare-fun" if items.len() >= 4 => {
                    let Some(name) = items[1].as_atom() else {
                        return Err(CacheError::new("declare-fun name must be a symbol"));
                    };
                    let Some(canonical) = assigner.map.get(name) else {
                        continue;
                    };
                    let mut declaration = vec![
                        SExpr::Atom("declare-fun".into()),
                        SExpr::Atom(canonical.clone()),
                    ];
                    for extra in &items[2..] {
                        let mut env = Vec::new();
                        declaration.push(renamer.expr(extra, &mut env));
                    }
                    declarations.push(SExpr::List(declaration).render());
                    continue;
                }
                "define-fun" | "define-fun-rec" if items.len() == 5 => {
                    let Some(name) = items[1].as_atom() else {
                        return Err(CacheError::new("define-fun name must be a symbol"));
                    };
                    let Some(canonical) = assigner.map.get(name) else {
                        continue;
                    };
                    let mut env = Vec::new();
                    let mut params = Vec::new();
                    if let SExpr::List(bindings) = &items[2] {
                        for binding in bindings {
                            if let SExpr::List(parts) = binding
                                && let Some(param) = parts.first().and_then(SExpr::as_atom)
                            {
                                let bound_name = format!("vc_p{}", renamer.next_bound);
                                renamer.next_bound += 1;
                                env.push((param.to_string(), bound_name.clone()));
                                let mut rebuilt = vec![SExpr::Atom(bound_name)];
                                for extra in parts.iter().skip(1) {
                                    let mut extra_env = Vec::new();
                                    rebuilt.push(renamer.expr(extra, &mut extra_env));
                                }
                                params.push(SExpr::List(rebuilt));
                            } else {
                                params.push(binding.clone());
                            }
                        }
                    }
                    let body = renamer.expr(&items[4], &mut env);
                    let mut sort_env = Vec::new();
                    let return_sort = renamer.expr(&items[3], &mut sort_env);
                    declarations.push(
                        SExpr::List(vec![
                            SExpr::Atom(head.to_string()),
                            SExpr::Atom(canonical.clone()),
                            SExpr::List(params),
                            return_sort,
                            body,
                        ])
                        .render(),
                    );
                    continue;
                }
                _ => {}
            }
        }
        if matches!(
            head,
            Some("declare-datatype" | "declare-datatypes" | "declare-sort" | "define-sort")
        ) {
            // Datatype/sort declarations are canonicalized through the same
            // symbol map so renaming a source type does not change the key.
            let mut env = Vec::new();
            declarations.push(renamer.expr(command, &mut env).render());
        } else {
            let mut env = Vec::new();
            others.push(renamer.expr(command, &mut env).render());
        }
    }
    declarations.sort();
    assertions.sort();
    others.sort();
    checks.sort();
    let mut output = Vec::new();
    output.extend(declarations);
    output.extend(assertions);
    output.extend(others);
    output.extend(checks);
    Ok(output.join("\n"))
}

// ---------------------------------------------------------------------------
// Archive metadata
// ---------------------------------------------------------------------------

fn now_utc_iso8601() -> String {
    let seconds = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_secs())
        .unwrap_or(0);
    let days = (seconds / 86_400) as i64;
    let rem = seconds % 86_400;
    let (year, month, day) = civil_from_days(days);
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z",
        rem / 3600,
        (rem % 3600) / 60,
        rem % 60
    )
}

fn civil_from_days(days: i64) -> (i64, u32, u32) {
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let year = yoe as i64 + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let month = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    let year = if month <= 2 { year + 1 } else { year };
    (year, month, day)
}

// ---------------------------------------------------------------------------
// Minimal canonical JSON value used by cache entries and witnesses
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<Json>),
    Object(BTreeMap<String, Json>),
}

impl Json {
    pub fn object<const N: usize>(entries: [(&str, Json); N]) -> Self {
        Self::Object(
            entries
                .into_iter()
                .map(|(key, value)| (key.to_string(), value))
                .collect(),
        )
    }

    pub fn as_object(&self) -> CacheResult<&BTreeMap<String, Json>> {
        match self {
            Self::Object(map) => Ok(map),
            _ => Err(CacheError::new("expected JSON object")),
        }
    }

    pub fn as_array(&self) -> CacheResult<&[Json]> {
        match self {
            Self::Array(items) => Ok(items),
            _ => Err(CacheError::new("expected JSON array")),
        }
    }

    pub fn as_str(&self) -> CacheResult<&str> {
        match self {
            Self::String(value) => Ok(value),
            _ => Err(CacheError::new("expected JSON string")),
        }
    }

    pub fn to_json(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    fn write(&self, out: &mut String) {
        match self {
            Self::Null => out.push_str("null"),
            Self::Bool(value) => out.push_str(if *value { "true" } else { "false" }),
            Self::Number(value) => out.push_str(value),
            Self::String(value) => {
                out.push('"');
                for ch in value.chars() {
                    match ch {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\t' => out.push_str("\\t"),
                        ch if (ch as u32) < 0x20 => {
                            out.push_str(&format!("\\u{:04x}", ch as u32));
                        }
                        ch => out.push(ch),
                    }
                }
                out.push('"');
            }
            Self::Array(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write(out);
                }
                out.push(']');
            }
            Self::Object(map) => {
                out.push('{');
                for (i, (key, value)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    Json::String(key.clone()).write(out);
                    out.push(':');
                    value.write(out);
                }
                out.push('}');
            }
        }
    }

    pub fn parse(text: &str) -> CacheResult<Self> {
        let mut parser = JsonParser {
            bytes: text.as_bytes(),
            text,
            pos: 0,
        };
        let value = parser.value()?;
        parser.skip_ws();
        if parser.pos != parser.bytes.len() {
            return Err(CacheError::new("trailing data in JSON"));
        }
        Ok(value)
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    text: &'a str,
    pos: usize,
}

impl JsonParser<'_> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn value(&mut self) -> CacheResult<Json> {
        self.skip_ws();
        match self.bytes.get(self.pos).copied() {
            Some(b'n') => {
                self.literal(b"null")?;
                Ok(Json::Null)
            }
            Some(b't') => {
                self.literal(b"true")?;
                Ok(Json::Bool(true))
            }
            Some(b'f') => {
                self.literal(b"false")?;
                Ok(Json::Bool(false))
            }
            Some(b'"') => Ok(Json::String(self.string()?)),
            Some(b'[') => {
                self.pos += 1;
                self.skip_ws();
                let mut items = Vec::new();
                if self.bytes.get(self.pos) == Some(&b']') {
                    self.pos += 1;
                    return Ok(Json::Array(items));
                }
                loop {
                    items.push(self.value()?);
                    self.skip_ws();
                    match self.bytes.get(self.pos).copied() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            break;
                        }
                        _ => return Err(CacheError::new("bad JSON array")),
                    }
                }
                Ok(Json::Array(items))
            }
            Some(b'{') => {
                self.pos += 1;
                self.skip_ws();
                let mut map = BTreeMap::new();
                if self.bytes.get(self.pos) == Some(&b'}') {
                    self.pos += 1;
                    return Ok(Json::Object(map));
                }
                loop {
                    self.skip_ws();
                    if self.bytes.get(self.pos) != Some(&b'"') {
                        return Err(CacheError::new("JSON object key must be string"));
                    }
                    let key = self.string()?;
                    self.skip_ws();
                    if self.bytes.get(self.pos) != Some(&b':') {
                        return Err(CacheError::new("missing ':' in JSON object"));
                    }
                    self.pos += 1;
                    let value = self.value()?;
                    if map.insert(key.clone(), value).is_some() {
                        return Err(CacheError::new(format!("duplicate JSON key {key:?}")));
                    }
                    self.skip_ws();
                    match self.bytes.get(self.pos).copied() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            break;
                        }
                        _ => return Err(CacheError::new("bad JSON object")),
                    }
                }
                Ok(Json::Object(map))
            }
            Some(b'-') | Some(b'0'..=b'9') => {
                let start = self.pos;
                if self.bytes.get(self.pos) == Some(&b'-') {
                    self.pos += 1;
                }
                while self.pos < self.bytes.len()
                    && matches!(
                        self.bytes[self.pos],
                        b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-'
                    )
                {
                    self.pos += 1;
                }
                if start == self.pos {
                    return Err(CacheError::new("bad JSON number"));
                }
                Ok(Json::Number(self.text[start..self.pos].to_string()))
            }
            _ => Err(CacheError::new("unexpected JSON value")),
        }
    }

    fn literal(&mut self, expected: &[u8]) -> CacheResult<()> {
        if self.bytes.get(self.pos..self.pos + expected.len()) == Some(expected) {
            self.pos += expected.len();
            Ok(())
        } else {
            Err(CacheError::new("bad JSON literal"))
        }
    }

    fn string(&mut self) -> CacheResult<String> {
        self.pos += 1;
        let mut out = String::new();
        loop {
            if self.pos >= self.bytes.len() {
                return Err(CacheError::new("unterminated JSON string"));
            }
            match self.bytes[self.pos] {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let escape = *self
                        .bytes
                        .get(self.pos)
                        .ok_or_else(|| CacheError::new("unterminated JSON escape"))?;
                    self.pos += 1;
                    match escape {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.hex4()?;
                            if (0xd800..=0xdbff).contains(&code)
                                && self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u")
                            {
                                self.pos += 2;
                                let low = self.hex4()?;
                                if (0xdc00..=0xdfff).contains(&low) {
                                    let scalar = 0x10000
                                        + ((code as u32 - 0xd800) << 10)
                                        + (low as u32 - 0xdc00);
                                    if let Some(ch) = char::from_u32(scalar) {
                                        out.push(ch);
                                    } else {
                                        return Err(CacheError::new("bad JSON surrogate pair"));
                                    }
                                } else {
                                    return Err(CacheError::new("bad JSON surrogate pair"));
                                }
                            } else if let Some(ch) = char::from_u32(code as u32) {
                                out.push(ch);
                            } else {
                                return Err(CacheError::new("bad JSON unicode escape"));
                            }
                        }
                        _ => return Err(CacheError::new("bad JSON escape")),
                    }
                }
                _ => {
                    let ch = self.text[self.pos..]
                        .chars()
                        .next()
                        .ok_or_else(|| CacheError::new("invalid UTF-8 in JSON string"))?;
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
    }

    fn hex4(&mut self) -> CacheResult<u16> {
        let slice = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| CacheError::new("short JSON unicode escape"))?;
        self.pos += 4;
        let text = std::str::from_utf8(slice).map_err(|_| CacheError::new("bad JSON unicode"))?;
        u16::from_str_radix(text, 16).map_err(|_| CacheError::new("bad JSON unicode"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_roundtrip_escapes_and_sorted_keys() {
        let json = Json::object([
            ("b", Json::Bool(true)),
            ("a", Json::String("x\"y\\z\n".into())),
            (
                "c",
                Json::Array(vec![Json::Null, Json::Number("12".into())]),
            ),
        ]);
        let text = json.to_json();
        assert_eq!(
            text,
            "{\"a\":\"x\\\"y\\\\z\\n\",\"b\":true,\"c\":[null,12]}"
        );
        assert_eq!(Json::parse(&text).unwrap(), json);
    }

    #[test]
    fn created_at_has_iso_shape() {
        let stamp = now_utc_iso8601();
        assert_eq!(stamp.len(), 20, "{stamp}");
        assert!(stamp.ends_with('Z'));
        assert_eq!(&stamp[4..5], "-");
        assert_eq!(&stamp[10..11], "T");
    }
}
