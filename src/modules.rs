//! Stage 6a.1: multi-module loading, import resolution, constants and linking.
//!
//! The linker resolves imports relative to the importing file, checks the import
//! graph and constant dependencies, mangles imported declarations, inlines
//! constants, and turns the program into one verifiable `Module`.
use super::*;
use crate::proofs::{ProofEntry, ProofKind, ProofSet};
use crate::registry;
use std::collections::{BTreeMap as Map, BTreeSet};
use std::fs::File;
use std::io::Read;
use std::path::Path;

const SOURCE_ARTIFACT_MAGIC: &str = "AXIOM_VERIFIED_V3\n";

pub(super) fn snapshot_sha256(program: &LoadedProgram) -> String {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(b"AXIOM_SOURCE_SNAPSHOT_V1\n");
    bytes.extend_from_slice(&(program.root as u64).to_le_bytes());
    bytes.extend_from_slice(&(program.modules.len() as u64).to_le_bytes());
    for module in &program.modules {
        bytes.extend_from_slice(&(module.name.len() as u64).to_le_bytes());
        bytes.extend_from_slice(module.name.as_bytes());
        bytes.extend_from_slice(&(module.imports.len() as u64).to_le_bytes());
        for (alias, target) in &module.imports {
            bytes.extend_from_slice(&(alias.len() as u64).to_le_bytes());
            bytes.extend_from_slice(alias.as_bytes());
            bytes.extend_from_slice(&(*target as u64).to_le_bytes());
        }
        bytes.extend_from_slice(&(module.source.len() as u64).to_le_bytes());
        bytes.extend_from_slice(module.source.as_bytes());
    }
    super::sha256_hex(&bytes)
}

#[derive(Clone, Debug)]
pub(super) struct SourceModule {
    pub name: String,
    pub path: String,
    pub source: String,
    /// Byte/line/column span of the complete module source.
    pub span: Span,
    /// Alias in the importing module -> index of the imported module.
    pub imports: Vec<(String, usize)>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct LoadedProgram {
    pub modules: Vec<SourceModule>,
    pub root: usize,
}

#[derive(Clone, Debug)]
pub(super) struct ModuleMeta {
    pub name: String,
    pub file: String,
    pub chain: String,
    pub prefix: String,
    pub span: Span,
}

pub(super) struct LinkedProgram {
    pub module: Module,
    pub modules: Vec<ModuleMeta>,
}

fn read_limited(path: &Path, limit: usize) -> R<String> {
    let mut source = String::new();
    File::open(path)
        .map_err(|error| Diagnostic::from(format!("cannot read {}: {error}", path.display())))?
        .take(limit as u64 + 1)
        .read_to_string(&mut source)
        .map_err(|error| Diagnostic::from(format!("cannot read {}: {error}", path.display())))?;
    if source.len() > limit {
        return Err(Diagnostic::from(format!(
            "source {} exceeds source limit of {limit} bytes",
            path.display()
        )));
    }
    Ok(source)
}

fn locate_load_error(error: Diagnostic, module: &str, file: &str, fallback: Span) -> Diagnostic {
    const DEFAULT_SPAN: Span = Span {
        start: Position {
            line: 1,
            column: 1,
            byte: 0,
        },
        end: Position {
            line: 1,
            column: 1,
            byte: 0,
        },
    };
    let mut error = error.coerce_kind(super::outcome::Kind::Module);
    error.set_file_if_missing(file);
    error.set_module_if_missing(module);
    error.with_span(if fallback.is_empty() {
        DEFAULT_SPAN
    } else {
        fallback
    })
}

struct Loader {
    modules: Vec<SourceModule>,
    by_key: Map<String, usize>,
    stack: Vec<(String, String, String, Span)>,
    total: usize,
    limit: usize,
    all_errors: bool,
    errors: Vec<Diagnostic>,
    structural_failed: bool,
}

impl Loader {
    fn record_error(&mut self, error: Diagnostic) -> Diagnostic {
        if self.all_errors {
            self.errors.push(error.clone());
        }
        error
    }
    fn chain_with(&self, display: &str) -> String {
        let mut parts: Vec<&str> = self
            .stack
            .iter()
            .map(|(_, _, path, _)| path.as_str())
            .collect();
        parts.push(display);
        parts.join(" -> ")
    }
    fn visit(&mut self, path: &Path, via: Option<(String, String, Span)>) -> R<usize> {
        budget::tick()?;
        let key = std::fs::canonicalize(path)
            .unwrap_or_else(|_| path.to_path_buf())
            .to_string_lossy()
            .to_string();
        if let Some(&index) = self.by_key.get(&key) {
            return Ok(index);
        }
        if let Some(position) = self.stack.iter().position(|(k, _, _, _)| k == &key) {
            let mut names: Vec<String> = self.stack[position..]
                .iter()
                .map(|(_, name, _, _)| name.clone())
                .collect();
            names.push(self.stack[position].1.clone());
            let (_, current_name, current_path, current_span) =
                self.stack.last().expect("stack current").clone();
            let (attach_name, attach_path, attach_span) =
                via.unwrap_or((current_name, current_path, current_span));
            let error = Diagnostic::module(format!("import cycle: {}", names.join(" -> ")))
                .context(format!("{attach_name} ({attach_path})"));
            let located = locate_load_error(error, &attach_name, &attach_path, attach_span);
            self.structural_failed = true;
            return Err(self.record_error(located));
        }
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| {
                Diagnostic::module(format!("invalid module file name {}", path.display()))
            })?
            .to_string();
        let display = path.to_string_lossy().to_string();
        if !ident(&stem) {
            let error = Diagnostic::module(format!(
                "invalid module file name {stem}: module name must be an identifier"
            ))
            .context(display.clone());
            let fallback = via.as_ref().map(|(_, _, span)| *span).unwrap_or_default();
            let located = locate_load_error(error, &stem, &display, fallback);
            self.structural_failed = true;
            return Err(self.record_error(located));
        }
        let remaining = self.limit.saturating_sub(self.total);
        let source = match read_limited(path, remaining) {
            Ok(source) => source,
            Err(e) => {
                let chain = self.chain_with(&display);
                let context = if chain == display {
                    format!("{stem} ({display})")
                } else {
                    format!("{stem} ({chain})")
                };
                let e = e.context(context);
                let fallback = via.as_ref().map(|(_, _, span)| *span).unwrap_or_default();
                let located = locate_load_error(e, &stem, &display, fallback);
                self.structural_failed = true;
                return Err(self.record_error(located));
            }
        };
        self.total += source.len();
        let parsed = if self.all_errors {
            let (parsed, errors) = parse_module_all(&source);
            let chain = self.chain_with(&display);
            for e in errors {
                let span = e.span().unwrap_or_else(|| source_full_span(&source));
                let e = locate_load_error(e, &stem, &display, span);
                let e = if chain == display {
                    e.context(format!("{stem} ({display})"))
                } else {
                    e.context(format!("{stem} ({chain})"))
                };
                self.errors.push(e);
            }
            parsed
        } else {
            parse_module(&source).map_err(|e| {
                let e = e.coerce_kind(super::outcome::Kind::Module);
                let span = e.span().unwrap_or_else(|| source_full_span(&source));
                let e = locate_load_error(e, &stem, &display, span);
                e.context(format!("{stem} ({display})"))
            })?
        };
        let module_span = parsed.span;
        self.stack
            .push((key.clone(), stem.clone(), display.clone(), module_span));
        let parent = path.parent().unwrap_or_else(|| Path::new("."));
        let mut imports = Vec::new();
        for import in &parsed.imports {
            let target_path = parent.join(format!("{}.ax", import.name));
            if !target_path.is_file() {
                let chain = self
                    .stack
                    .iter()
                    .map(|(_, _, path, _)| path.as_str())
                    .collect::<Vec<_>>()
                    .join(" -> ");
                let context = if chain == display {
                    format!("{stem} ({display})")
                } else {
                    format!("{stem} ({chain})")
                };
                let error = Diagnostic::module(format!(
                    "cannot import '{}': file not found: {}",
                    import.name,
                    target_path.display()
                ))
                .context(context);
                let located = locate_load_error(error, &stem, &display, import.loc.span);
                if self.all_errors {
                    self.errors.push(located);
                    self.structural_failed = true;
                    continue;
                }
                self.stack.pop();
                return Err(located);
            }
            let target = match self.visit(
                &target_path,
                Some((stem.clone(), display.clone(), import.loc.span)),
            ) {
                Ok(target) => target,
                Err(error) => {
                    if self.all_errors {
                        continue;
                    }
                    self.stack.pop();
                    return Err(error);
                }
            };
            imports.push((import.alias.clone(), target));
        }
        self.stack.pop();
        let index = self.modules.len();
        self.modules.push(SourceModule {
            name: stem,
            path: display,
            source,
            span: module_span,
            imports,
        });
        self.by_key.insert(key, index);
        Ok(index)
    }
}

pub(super) fn load_program(root_path: &str, source_limit: usize) -> R<LoadedProgram> {
    let mut loader = Loader {
        modules: Vec::new(),
        by_key: Map::new(),
        stack: Vec::new(),
        total: 0,
        limit: source_limit,
        all_errors: false,
        errors: Vec::new(),
        structural_failed: false,
    };
    let root = loader.visit(Path::new(root_path), None)?;
    Ok(LoadedProgram {
        modules: loader.modules,
        root,
    })
}

pub(super) struct LoadAll {
    pub program: LoadedProgram,
    pub errors: Vec<Diagnostic>,
    pub structural_failed: bool,
}

pub(super) fn load_program_all(root_path: &str, source_limit: usize) -> LoadAll {
    let mut loader = Loader {
        modules: Vec::new(),
        by_key: Map::new(),
        stack: Vec::new(),
        total: 0,
        limit: source_limit,
        all_errors: true,
        errors: Vec::new(),
        structural_failed: false,
    };
    let root = match loader.visit(Path::new(root_path), None) {
        Ok(root) => root,
        Err(error) => {
            if loader.errors.is_empty() {
                loader.errors.push(error);
            }
            0
        }
    };
    LoadAll {
        program: LoadedProgram {
            modules: loader.modules,
            root,
        },
        errors: loader.errors,
        structural_failed: loader.structural_failed,
    }
}

fn encode_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(bytes);
    out.push(b'\n');
}

pub(super) fn sanitize_for_artifact(program: &LoadedProgram) -> LoadedProgram {
    let modules = program
        .modules
        .iter()
        .map(|module| {
            let mut source = module.source.clone();
            let mut spans = Vec::new();
            if let Ok(parsed) = parse_module(&module.source) {
                for test in &parsed.tests {
                    let start = test.loc.span.start.byte;
                    let end = test.loc.span.end.byte;
                    if start < end && end <= module.source.len() {
                        spans.push((start, end));
                    }
                }
            }
            spans.sort_unstable_by(|a, b| b.0.cmp(&a.0));
            for (start, end) in spans {
                source.replace_range(start..end, "");
            }
            let mut clean = module.clone();
            clean.span = source_full_span(&source);
            clean.source = source;
            clean
        })
        .collect();
    LoadedProgram {
        modules,
        root: program.root,
    }
}

pub(super) fn encode_artifact(program: &LoadedProgram, bodies: &str, proofs: &ProofSet) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(SOURCE_ARTIFACT_MAGIC.as_bytes());
    out.extend_from_slice(format!("root {}\n", program.root).as_bytes());
    out.extend_from_slice(format!("modules {}\n", program.modules.len()).as_bytes());
    for module in &program.modules {
        out.extend_from_slice(
            format!(
                "module {} {} {} {}\n",
                module.name.len(),
                module.path.len(),
                module.imports.len(),
                module.source.len()
            )
            .as_bytes(),
        );
        encode_bytes(&mut out, module.name.as_bytes());
        encode_bytes(&mut out, module.path.as_bytes());
        for (alias, target) in &module.imports {
            out.extend_from_slice(format!("import {alias} {target}\n").as_bytes());
        }
        encode_bytes(&mut out, module.source.as_bytes());
        out.extend_from_slice(
            format!("sha256 {}\n", super::sha256_hex(module.source.as_bytes())).as_bytes(),
        );
    }
    out.extend_from_slice(format!("bodies {}\n", bodies.len()).as_bytes());
    encode_bytes(&mut out, bodies.as_bytes());
    out.extend_from_slice(
        format!(
            "proofs {} {}\n",
            proofs.entries().len(),
            proofs.snapshot_sha256()
        )
        .as_bytes(),
    );
    for entry in proofs.entries() {
        out.extend_from_slice(
            format!(
                "proof {} {} {} {}\n",
                entry.symbol,
                entry.node_id,
                entry.kind.as_str(),
                entry.snapshot_sha256
            )
            .as_bytes(),
        );
    }
    out
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn line(&mut self) -> R<&'a str> {
        let rest = &self.bytes[self.pos..];
        let pos = rest
            .iter()
            .position(|&b| b == b'\n')
            .ok_or_else(|| Diagnostic::from("truncated verified artifact"))?;
        let line = std::str::from_utf8(&rest[..pos])
            .map_err(|_| Diagnostic::from("invalid UTF-8 in artifact header"))?;
        self.pos += pos + 1;
        Ok(line)
    }
    fn exact(&mut self, len: usize) -> R<&'a [u8]> {
        if self.bytes.len().saturating_sub(self.pos) < len + 1 {
            return Err(Diagnostic::from("truncated verified artifact"));
        }
        let slice = &self.bytes[self.pos..self.pos + len];
        self.pos += len;
        if self.bytes.get(self.pos) != Some(&b'\n') {
            return Err(Diagnostic::from("malformed artifact section separator"));
        }
        self.pos += 1;
        Ok(slice)
    }
}

fn proof_artifact_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(
        super::outcome::Kind::Internal,
        format!("invalid proofs section: {}", message.into()),
    )
}

pub(super) fn decode_artifact(bytes: &[u8]) -> R<(LoadedProgram, String, ProofSet)> {
    decode_artifact_inner(bytes).map_err(|mut diagnostic| {
        if !matches!(diagnostic.kind, super::outcome::Kind::Internal) {
            diagnostic.set_kind(super::outcome::Kind::Internal);
        }
        diagnostic
    })
}

fn decode_artifact_inner(bytes: &[u8]) -> R<(LoadedProgram, String, ProofSet)> {
    if !bytes.starts_with(SOURCE_ARTIFACT_MAGIC.as_bytes()) {
        return Err(Diagnostic::new(
            super::outcome::Kind::Internal,
            "incompatible verified artifact header: expected AXIOM_VERIFIED_V3",
        ));
    }
    let mut reader = Reader {
        bytes,
        pos: SOURCE_ARTIFACT_MAGIC.len(),
    };
    let root_line = reader.line()?;
    let root: usize = root_line
        .strip_prefix("root ")
        .ok_or("missing artifact root")?
        .parse()
        .map_err(|_| "invalid artifact root")?;
    let modules_line = reader.line()?;
    let module_count: usize = modules_line
        .strip_prefix("modules ")
        .ok_or("missing artifact module count")?
        .parse()
        .map_err(|_| "invalid artifact module count")?;
    if module_count == 0 || module_count > 10_000 {
        return Err(Diagnostic::from("invalid artifact module count"));
    }
    let mut modules = Vec::with_capacity(module_count);
    for _ in 0..module_count {
        let line = reader.line()?;
        let parts: Vec<&str> = line.split_whitespace().collect();
        let ["module", name_len, path_len, imports_count, source_len] = parts.as_slice() else {
            return Err(Diagnostic::from("malformed artifact module header"));
        };
        let name_len: usize = name_len.parse().map_err(|_| "invalid module name length")?;
        let path_len: usize = path_len.parse().map_err(|_| "invalid module path length")?;
        let imports_count: usize = imports_count
            .parse()
            .map_err(|_| "invalid module import count")?;
        let source_len: usize = source_len
            .parse()
            .map_err(|_| "invalid module source length")?;
        if name_len > 1024 || path_len > 1024 * 1024 || imports_count > 10_000 {
            return Err(Diagnostic::from("artifact module sizes exceed limits"));
        }
        let name = std::str::from_utf8(reader.exact(name_len)?)
            .map_err(|_| "module name is not UTF-8")?
            .to_string();
        let path = std::str::from_utf8(reader.exact(path_len)?)
            .map_err(|_| "module path is not UTF-8")?
            .to_string();
        let mut imports = Vec::with_capacity(imports_count);
        for _ in 0..imports_count {
            let line = reader.line()?;
            let parts: Vec<&str> = line.split_whitespace().collect();
            let ["import", alias, target] = parts.as_slice() else {
                return Err(Diagnostic::from("malformed artifact import edge"));
            };
            let target: usize = target.parse().map_err(|_| "invalid import target")?;
            if !ident(alias) || target >= module_count {
                return Err(Diagnostic::from("invalid artifact import edge"));
            }
            imports.push((alias.to_string(), target));
        }
        let source_bytes = reader.exact(source_len)?;
        let source = std::str::from_utf8(source_bytes)
            .map_err(|_| "module source is not UTF-8")?
            .to_string();
        let hash_line = reader.line()?;
        let expected_hash = hash_line
            .strip_prefix("sha256 ")
            .ok_or("missing module source hash")?;
        if super::sha256_hex(source_bytes) != expected_hash {
            return Err(Diagnostic::from(
                "source snapshot hash mismatch in verified artifact",
            ));
        }
        let span = source_full_span(&source);
        modules.push(SourceModule {
            name,
            path,
            source,
            span,
            imports,
        });
    }
    let bodies_line = reader.line()?;
    let bodies_len: usize = bodies_line
        .strip_prefix("bodies ")
        .ok_or("missing artifact bodies")?
        .parse()
        .map_err(|_| "invalid artifact bodies length")?;
    let bodies_bytes = reader.exact(bodies_len)?;
    let bodies = std::str::from_utf8(bodies_bytes)
        .map_err(|_| "bodies in artifact are not UTF-8")?
        .to_string();
    let proofs_line = reader
        .line()
        .map_err(|error| proof_artifact_error(error.to_string()))?;
    let parts: Vec<&str> = proofs_line.split_whitespace().collect();
    let ["proofs", count, snapshot] = parts.as_slice() else {
        return Err(proof_artifact_error("missing proofs header"));
    };
    let count: usize = count
        .parse()
        .map_err(|_| proof_artifact_error("invalid proof count"))?;
    if count > 1_000_000 {
        return Err(proof_artifact_error("proof count exceeds limits"));
    }
    let valid_snapshot =
        snapshot.len() == 64 && snapshot.bytes().all(|byte| byte.is_ascii_hexdigit());
    if !valid_snapshot {
        return Err(proof_artifact_error("invalid snapshot hash"));
    }
    let snapshot = snapshot.to_string();
    let mut entries = Vec::with_capacity(count);
    for _ in 0..count {
        let line = reader
            .line()
            .map_err(|error| proof_artifact_error(error.to_string()))?;
        let parts: Vec<&str> = line.split_whitespace().collect();
        let ["proof", symbol, node_id, kind, entry_snapshot] = parts.as_slice() else {
            return Err(proof_artifact_error("malformed proof entry"));
        };
        if symbol.is_empty() || node_id.len() > 20 {
            return Err(proof_artifact_error("malformed proof identity"));
        }
        let node_id: u64 = node_id
            .parse()
            .map_err(|_| proof_artifact_error("invalid proof node id"))?;
        let kind =
            ProofKind::parse(kind).ok_or_else(|| proof_artifact_error("unknown proof kind"))?;
        let valid_entry_snapshot = entry_snapshot.len() == 64
            && entry_snapshot.bytes().all(|byte| byte.is_ascii_hexdigit());
        if !valid_entry_snapshot {
            return Err(proof_artifact_error("invalid entry snapshot hash"));
        }
        entries.push(ProofEntry {
            symbol: (*symbol).to_string(),
            node_id,
            kind,
            snapshot_sha256: (*entry_snapshot).to_string(),
        });
    }
    let proofs = ProofSet::from_decoded(snapshot, entries)?;
    if reader.pos != bytes.len() {
        return Err(Diagnostic::from("trailing data in verified artifact"));
    }
    if root >= modules.len() {
        return Err(Diagnostic::from("artifact root is out of range"));
    }
    Ok((LoadedProgram { modules, root }, bodies, proofs))
}

struct RawInfo {
    name: String,
    file: String,
    chain: String,
    prefix: String,
    imports: Map<String, usize>,
    funs: Map<String, String>,
    procs: Map<String, String>,
    records: Map<String, String>,
    enums: Map<String, String>,
    aliases: Map<String, Ty>,
    const_names: Vec<String>,
    const_decls: Map<String, (Ty, E)>,
    parsed: Module,
}

fn raw_error(raw: &RawInfo, message: impl Into<String>) -> Diagnostic {
    let mut diagnostic =
        Diagnostic::module(message).context(format!("module {} ({})", raw.name, raw.chain));
    diagnostic = diagnostic.with_origin(raw.file.clone(), raw.name.clone());
    diagnostic.with_span(raw.parsed.span)
}

fn mangle(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_string()
    } else {
        format!("{prefix}${name}")
    }
}

fn compute_chains(program: &LoadedProgram) -> Vec<String> {
    let mut chains = vec![String::new(); program.modules.len()];
    let mut visited = vec![false; program.modules.len()];
    fn walk(
        index: usize,
        current: &str,
        program: &LoadedProgram,
        chains: &mut [String],
        visited: &mut [bool],
    ) {
        if visited[index] {
            return;
        }
        visited[index] = true;
        let own = if current.is_empty() {
            program.modules[index].path.clone()
        } else {
            format!("{current} -> {}", program.modules[index].path)
        };
        chains[index] = own.clone();
        for &(_, target) in &program.modules[index].imports {
            if target < program.modules.len() {
                walk(target, &own, program, chains, visited);
            }
        }
    }
    if program.root < program.modules.len() {
        walk(program.root, "", program, &mut chains, &mut visited);
    }
    for (i, module) in program.modules.iter().enumerate() {
        if chains[i].is_empty() {
            chains[i] = module.path.clone();
        }
    }
    chains
}

fn check_import_cycles(program: &LoadedProgram) -> R<()> {
    fn visit(
        index: usize,
        program: &LoadedProgram,
        visiting: &mut Vec<usize>,
        done: &mut BTreeSet<usize>,
    ) -> R<()> {
        if done.contains(&index) {
            return Ok(());
        }
        if let Some(pos) = visiting.iter().position(|&i| i == index) {
            let mut names: Vec<String> = visiting[pos..]
                .iter()
                .map(|&i| program.modules[i].name.clone())
                .collect();
            names.push(program.modules[index].name.clone());
            return Err(Diagnostic::from(format!(
                "import cycle: {}",
                names.join(" -> ")
            )));
        }
        visiting.push(index);
        for &(_, target) in &program.modules[index].imports {
            if target >= program.modules.len() {
                return Err(Diagnostic::from(format!(
                    "module {} ({}) imports invalid module index {target}",
                    program.modules[index].name, program.modules[index].path
                )));
            }
            visit(target, program, visiting, done)?;
        }
        visiting.pop();
        done.insert(index);
        Ok(())
    }
    let mut visiting = Vec::new();
    let mut done = BTreeSet::new();
    visit(program.root, program, &mut visiting, &mut done)?;
    Ok(())
}

fn build_raws(program: &LoadedProgram) -> R<Vec<RawInfo>> {
    check_import_cycles(program)?;
    let chains = compute_chains(program);
    let mut name_counts: Map<String, usize> = Map::new();
    for module in &program.modules {
        *name_counts.entry(module.name.clone()).or_insert(0) += 1;
    }
    let mut raws = Vec::with_capacity(program.modules.len());
    for (index, source) in program.modules.iter().enumerate() {
        let parsed = parse_module(&source.source).map_err(|e| {
            let e = e.coerce_kind(super::outcome::Kind::Module);
            let span = e.span().unwrap_or(source.span);
            let e = locate_load_error(e, &source.name, &source.path, span);
            e.context(format!("{} ({})", source.name, chains[index]))
        })?;
        let is_root = index == program.root;
        let prefix = if is_root {
            String::new()
        } else if name_counts.get(&source.name).copied().unwrap_or(0) == 1 {
            source.name.clone()
        } else {
            format!("{}${}", source.name, index)
        };
        if !is_root && (parsed.funs.iter().any(|f| f.entry) || parsed.procs.iter().any(|p| p.entry))
        {
            return Err(Diagnostic::from("entry is only allowed in the root module")
                .context(format!("module {} ({})", source.name, chains[index])));
        }
        if !is_root && !parsed.services.is_empty() {
            let diagnostic = Diagnostic::from("service is only allowed in the root module")
                .context(format!("module {} ({})", source.name, chains[index]));
            return Err(diagnostic);
        }
        if !is_root && !parsed.concurrents.is_empty() {
            let diagnostic = Diagnostic::from("concurrent is only allowed in the root module")
                .context(format!("module {} ({})", source.name, chains[index]));
            return Err(diagnostic);
        }
        if parsed.imports.len() != source.imports.len() {
            return Err(Diagnostic::from(format!(
                "module {} ({}) import metadata does not match source",
                source.name, chains[index]
            )));
        }
        let mut imports = Map::new();
        for (decl, (alias, target)) in parsed.imports.iter().zip(&source.imports) {
            if &decl.alias != alias || *target >= program.modules.len() {
                return Err(Diagnostic::from(format!(
                    "module {} ({}) import metadata mismatch",
                    source.name, chains[index]
                )));
            }
            if program.modules[*target].name != decl.name {
                return Err(Diagnostic::from(format!(
                    "module {} ({}) imports '{}' but snapshot module is '{}'",
                    source.name, chains[index], decl.name, program.modules[*target].name
                )));
            }
            imports.insert(alias.clone(), *target);
        }
        let funs = parsed
            .funs
            .iter()
            .map(|f| (f.name.clone(), mangle(&prefix, &f.name)))
            .collect();
        let procs = parsed
            .procs
            .iter()
            .map(|p| (p.name.clone(), mangle(&prefix, &p.name)))
            .collect();
        let records = parsed
            .records
            .iter()
            .map(|r| (r.name.clone(), mangle(&prefix, &r.name)))
            .collect();
        let enums = parsed
            .enums
            .iter()
            .map(|e| (e.name.clone(), mangle(&prefix, &e.name)))
            .collect();
        let aliases = parsed.aliases.iter().cloned().collect();
        let const_names = parsed.consts.iter().map(|c| c.name.clone()).collect();
        let const_decls = parsed
            .consts
            .iter()
            .map(|c| (c.name.clone(), (c.ty.clone(), c.expr.clone())))
            .collect();
        raws.push(RawInfo {
            name: source.name.clone(),
            file: source.path.clone(),
            chain: chains[index].clone(),
            prefix,
            imports,
            funs,
            procs,
            records,
            enums,
            aliases,
            const_names,
            const_decls,
            parsed,
        });
    }
    Ok(raws)
}

fn resolve_named(
    index: usize,
    name: &str,
    raws: &[RawInfo],
    stack: &mut BTreeSet<String>,
) -> R<Ty> {
    // Built-in protocol types are never mangled by module linking.
    if name == "Json" {
        return Ok(Ty::Enum("Json".into()));
    }
    if matches!(name, "HttpRequest" | "HttpResponse" | "NetworkRequest") {
        return Ok(Ty::Record(name.into()));
    }
    if name == "NetworkError" {
        return Ok(Ty::Enum(name.into()));
    }
    if let Some(ty) = crate::testing::resolve_builtin_type(name) {
        return Ok(ty);
    }
    let raw = &raws[index];
    if let Some((alias, member)) = name.split_once('.') {
        let target = *raw
            .imports
            .get(alias)
            .ok_or_else(|| raw_error(raw, format!("unknown import alias {alias}")))?;
        let target_raw = &raws[target];
        if let Some(mangled) = target_raw.records.get(member) {
            return Ok(Ty::Record(mangled.clone()));
        }
        if let Some(mangled) = target_raw.enums.get(member) {
            return Ok(Ty::Enum(mangled.clone()));
        }
        if let Some(alias_ty) = target_raw.aliases.get(member) {
            let key = format!("{target}:{member}");
            if !stack.insert(key.clone()) {
                return Err(raw_error(target_raw, format!("cyclic type alias {member}")));
            }
            let resolved = resolve_ty(target, alias_ty, raws, stack);
            stack.remove(&key);
            return resolved;
        }
        return Err(raw_error(raw, format!("unknown type {alias}.{member}")));
    }
    if let Some(mangled) = raw.records.get(name) {
        return Ok(Ty::Record(mangled.clone()));
    }
    if let Some(mangled) = raw.enums.get(name) {
        return Ok(Ty::Enum(mangled.clone()));
    }
    if let Some(alias_ty) = raw.aliases.get(name) {
        let key = format!("{index}:{name}");
        if !stack.insert(key.clone()) {
            return Err(raw_error(raw, format!("cyclic type alias {name}")));
        }
        let resolved = resolve_ty(index, alias_ty, raws, stack);
        stack.remove(&key);
        return resolved;
    }
    Err(raw_error(raw, format!("unknown type {name}")))
}

fn resolve_ty(index: usize, ty: &Ty, raws: &[RawInfo], stack: &mut BTreeSet<String>) -> R<Ty> {
    Ok(match ty {
        Ty::Bool => Ty::Bool,
        Ty::Int(l, h) => Ty::Int(l.clone(), h.clone()),
        Ty::Text => Ty::Text,
        Ty::Bytes => Ty::Bytes,
        Ty::Array(inner) => Ty::Array(Box::new(resolve_ty(index, inner, raws, stack)?)),
        Ty::Slice(inner) => Ty::Slice(Box::new(resolve_ty(index, inner, raws, stack)?)),
        Ty::Option(inner) => Ty::Option(Box::new(resolve_ty(index, inner, raws, stack)?)),
        Ty::Result(ok, err) => Ty::Result(
            Box::new(resolve_ty(index, ok, raws, stack)?),
            Box::new(resolve_ty(index, err, raws, stack)?),
        ),
        Ty::List(inner) => Ty::List(Box::new(resolve_ty(index, inner, raws, stack)?)),
        Ty::Map(key, value) => Ty::Map(
            Box::new(resolve_ty(index, key, raws, stack)?),
            Box::new(resolve_ty(index, value, raws, stack)?),
        ),
        Ty::Set(inner) => Ty::Set(Box::new(resolve_ty(index, inner, raws, stack)?)),
        Ty::Task(inner) => Ty::Task(Box::new(resolve_ty(index, inner, raws, stack)?)),
        Ty::Channel(inner) => Ty::Channel(Box::new(resolve_ty(index, inner, raws, stack)?)),
        Ty::View(inner) => Ty::View(Box::new(resolve_ty(index, inner, raws, stack)?)),
        Ty::Record(name) | Ty::Enum(name) => resolve_named(index, name, raws, stack)?,
    })
}

fn resolve_ty_new(index: usize, ty: &Ty, raws: &[RawInfo]) -> R<Ty> {
    resolve_ty(index, ty, raws, &mut BTreeSet::new())
}

fn collect_const_refs(
    x: &E,
    index: usize,
    raws: &[RawInfo],
    locals: &BTreeSet<String>,
    out: &mut Vec<String>,
) -> R<()> {
    budget::tick()?;
    let op = x.0.as_str();
    if op == "text_lit" {
        return Ok(());
    }
    if x.1.is_empty()
        && !op.starts_with("record_new:")
        && !op.starts_with("enum_new:")
        && !op.starts_with('@')
    {
        if locals.contains(op) {
            return Ok(());
        }
        let raw = &raws[index];
        if let Some((alias, member)) = op.split_once('.') {
            let target = *raw
                .imports
                .get(alias)
                .ok_or_else(|| raw_error(raw, format!("unknown import alias {alias}")))?;
            if !raws[target].const_decls.contains_key(member) {
                return Err(raw_error(raw, format!("unknown constant {op}")));
            }
        } else if raw.const_decls.contains_key(op) {
            out.push(op.to_string());
        }
        return Ok(());
    }
    if let Some(rest) = op.strip_prefix("record_new:") {
        let _ = rest;
        for pair in x.1.chunks(2) {
            if pair.len() != 2 {
                return Err("malformed record constructor".into());
            }
            collect_const_refs(&pair[1], index, raws, locals, out)?;
        }
        return Ok(());
    }
    if op.starts_with("enum_new:") {
        for arg in &x.1 {
            collect_const_refs(arg, index, raws, locals, out)?;
        }
        return Ok(());
    }
    match op {
        "field" => {
            if let Some(base) = x.1.first() {
                collect_const_refs(base, index, raws, locals, out)?;
            }
        }
        "record_update" => {
            if let Some(base) = x.1.first() {
                collect_const_refs(base, index, raws, locals, out)?;
            }
            for pair in x.1[1..].chunks(2) {
                if pair.len() == 2 {
                    collect_const_refs(&pair[1], index, raws, locals, out)?;
                }
            }
        }
        "match" => {
            if let Some(scrutinee) = x.1.first() {
                collect_const_refs(scrutinee, index, raws, locals, out)?;
            }
            for arm in &x.1[1..] {
                let rest = arm.0.strip_prefix("arm:").ok_or("malformed match arm")?;
                let (_, pats_text) = rest.split_once(':').ok_or("malformed match arm")?;
                let mut inner = locals.clone();
                if !pats_text.is_empty() {
                    for pat in pats_text.split(',') {
                        inner.insert(pat.to_string());
                    }
                }
                for body in &arm.1 {
                    collect_const_refs(body, index, raws, &inner, out)?;
                }
            }
        }
        "forall_b" | "exists_b" => {
            if x.1.len() == 4 {
                collect_const_refs(&x.1[1], index, raws, locals, out)?;
                collect_const_refs(&x.1[2], index, raws, locals, out)?;
                let mut inner = locals.clone();
                inner.insert(x.1[0].0.clone());
                collect_const_refs(&x.1[3], index, raws, &inner, out)?;
            }
        }
        "forall_u" | "exists_u" => {
            if x.1.len() == 2 {
                let mut inner = locals.clone();
                inner.insert(x.1[0].0.clone());
                collect_const_refs(&x.1[1], index, raws, &inner, out)?;
            }
        }
        _ => {
            for arg in &x.1 {
                collect_const_refs(arg, index, raws, locals, out)?;
            }
        }
    }
    Ok(())
}

fn check_constant_dependencies(index: usize, raws: &[RawInfo]) -> R<()> {
    let raw = &raws[index];
    let position: Map<&str, usize> = raw
        .const_names
        .iter()
        .enumerate()
        .map(|(i, name)| (name.as_str(), i))
        .collect();
    let mut deps: Vec<Vec<(usize, String)>> = Vec::with_capacity(raw.const_names.len());
    for name in &raw.const_names {
        let (_, expr) = raw.const_decls.get(name).expect("constant declared");
        let mut refs = Vec::new();
        collect_const_refs(expr, index, raws, &BTreeSet::new(), &mut refs)
            .map_err(|e| e.context(format!("constant {name}")))?;
        let local = refs;
        let mut resolved = Vec::with_capacity(local.len());
        for target in local {
            let dep_index = *position
                .get(target.as_str())
                .ok_or_else(|| raw_error(raw, format!("unknown constant {target}")))?;
            resolved.push((dep_index, target));
        }
        deps.push(resolved);
    }
    fn visit(
        node: usize,
        deps: &[Vec<(usize, String)>],
        raw: &RawInfo,
        state: &mut [u8],
        stack: &mut Vec<usize>,
    ) -> R<()> {
        if state[node] == 2 {
            return Ok(());
        }
        if state[node] == 1 {
            let start = stack.iter().position(|&n| n == node).unwrap_or(0);
            let mut chain: Vec<String> = stack[start..]
                .iter()
                .map(|&i| raw.const_names[i].clone())
                .collect();
            chain.push(raw.const_names[node].clone());
            return Err(raw_error(
                raw,
                format!("constant dependency cycle: {}", chain.join(" -> ")),
            ));
        }
        state[node] = 1;
        stack.push(node);
        for &(target, _) in &deps[node] {
            visit(target, deps, raw, state, stack)?;
        }
        stack.pop();
        state[node] = 2;
        Ok(())
    }
    let mut state = vec![0u8; raw.const_names.len()];
    for i in 0..raw.const_names.len() {
        let mut stack = Vec::new();
        visit(i, &deps, raw, &mut state, &mut stack)?;
    }
    for (i, name) in raw.const_names.iter().enumerate() {
        for (dep_index, target) in &deps[i] {
            if *dep_index > i {
                return Err(raw_error(
                    raw,
                    format!("constant {name} references later constant {target}"),
                ));
            }
        }
    }
    Ok(())
}

fn resolve_call_name(index: usize, name: &str, raws: &[RawInfo]) -> R<String> {
    if registry::is_builtin_function(name) || crate::testing::is_test_builtin_name(name) {
        return Ok(name.to_string());
    }
    let raw = &raws[index];
    if let Some((alias, member)) = name.split_once('.') {
        let target = *raw
            .imports
            .get(alias)
            .ok_or_else(|| raw_error(raw, format!("unknown import alias {alias}")))?;
        if let Some(mangled) = raws[target].funs.get(member) {
            return Ok(mangled.clone());
        }
        if raws[target].procs.contains_key(member) {
            return Err(raw_error(
                raw,
                format!("{name} is a procedure, not a pure function"),
            ));
        }
        return Err(raw_error(raw, format!("unknown function {name}")));
    }
    if let Some(mangled) = raw.funs.get(name) {
        return Ok(mangled.clone());
    }
    // Unknown names are left for the type checker to report.
    Ok(name.to_string())
}

fn translate_expr(
    x: &E,
    index: usize,
    raws: &[RawInfo],
    const_exprs: &[Map<String, E>],
    locals: &BTreeSet<String>,
) -> R<E> {
    budget::tick()?;
    let op = x.0.as_str();
    if op == "text_lit" {
        return Ok(x.clone());
    }
    if x.1.is_empty()
        && !op.starts_with("record_new:")
        && !op.starts_with("enum_new:")
        && !op.starts_with('@')
    {
        if locals.contains(op) {
            return Ok(x.clone());
        }
        let raw = &raws[index];
        if let Some((alias, member)) = op.split_once('.') {
            let target = *raw
                .imports
                .get(alias)
                .ok_or_else(|| raw_error(raw, format!("unknown import alias {alias}")))?;
            return const_exprs[target]
                .get(member)
                .cloned()
                .ok_or_else(|| raw_error(raw, format!("unknown constant {op}")));
        }
        if raw.const_decls.contains_key(op) {
            return const_exprs[index].get(op).cloned().ok_or_else(|| {
                raw_error(raw, format!("constant {op} used before its definition"))
            });
        }
        return Ok(x.clone());
    }
    if let Some(name) = op.strip_prefix('@') {
        let resolved = resolve_call_name(index, name, raws)?;
        let args =
            x.1.iter()
                .map(|a| translate_expr(a, index, raws, const_exprs, locals))
                .collect::<R<Vec<_>>>()?;
        return Ok(e(&format!("@{resolved}"), args));
    }
    if let Some(name) = op.strip_prefix("record_new:") {
        let raw = &raws[index];
        let resolved = resolve_named(index, name, raws, &mut BTreeSet::new())?;
        let Ty::Record(mangled) = resolved else {
            return Err(raw_error(raw, format!("{name} is not a record type")));
        };
        if !x.1.len().is_multiple_of(2) {
            return Err(raw_error(raw, "malformed record constructor"));
        }
        let mut args = Vec::new();
        for pair in x.1.chunks(2) {
            args.push(pair[0].clone());
            args.push(translate_expr(&pair[1], index, raws, const_exprs, locals)?);
        }
        return Ok(e(&format!("record_new:{mangled}"), args));
    }
    if let Some(rest) = op.strip_prefix("enum_new:") {
        let raw = &raws[index];
        let (name, variant) = rest
            .split_once(':')
            .ok_or_else(|| raw_error(raw, "malformed enum constructor"))?;
        let resolved = resolve_named(index, name, raws, &mut BTreeSet::new())?;
        let Ty::Enum(mangled) = resolved else {
            return Err(raw_error(raw, format!("{name} is not an enum type")));
        };
        let args =
            x.1.iter()
                .map(|a| translate_expr(a, index, raws, const_exprs, locals))
                .collect::<R<Vec<_>>>()?;
        return Ok(e(&format!("enum_new:{mangled}:{variant}"), args));
    }
    match op {
        "field" => {
            if x.1.len() != 2 {
                return Err(raw_error(&raws[index], "malformed field access"));
            }
            let base = translate_expr(&x.1[0], index, raws, const_exprs, locals)?;
            Ok(e("field", vec![base, x.1[1].clone()]))
        }
        "record_update" => {
            if x.1.is_empty() || !(x.1.len() - 1).is_multiple_of(2) {
                return Err(raw_error(&raws[index], "malformed record update"));
            }
            let mut args = Vec::new();
            args.push(translate_expr(&x.1[0], index, raws, const_exprs, locals)?);
            for pair in x.1[1..].chunks(2) {
                args.push(pair[0].clone());
                args.push(translate_expr(&pair[1], index, raws, const_exprs, locals)?);
            }
            Ok(e("record_update", args))
        }
        "match" => {
            if x.1.len() < 2 {
                return Err(raw_error(&raws[index], "malformed match"));
            }
            let mut args = Vec::new();
            args.push(translate_expr(&x.1[0], index, raws, const_exprs, locals)?);
            for arm in &x.1[1..] {
                let rest = arm
                    .0
                    .strip_prefix("arm:")
                    .ok_or_else(|| raw_error(&raws[index], "malformed match arm"))?;
                let (_, pats_text) = rest
                    .split_once(':')
                    .ok_or_else(|| raw_error(&raws[index], "malformed match arm"))?;
                let mut inner = locals.clone();
                if !pats_text.is_empty() {
                    for pat in pats_text.split(',') {
                        inner.insert(pat.to_string());
                    }
                }
                if arm.1.len() != 1 {
                    return Err(raw_error(&raws[index], "malformed match arm"));
                }
                let body = translate_expr(&arm.1[0], index, raws, const_exprs, &inner)?;
                args.push(e(&arm.0, vec![body]));
            }
            Ok(e("match", args))
        }
        "forall_b" | "exists_b" => {
            if x.1.len() != 4 {
                return Err(raw_error(&raws[index], "malformed bounded quantifier"));
            }
            let lo = translate_expr(&x.1[1], index, raws, const_exprs, locals)?;
            let hi = translate_expr(&x.1[2], index, raws, const_exprs, locals)?;
            let mut inner = locals.clone();
            inner.insert(x.1[0].0.clone());
            let body = translate_expr(&x.1[3], index, raws, const_exprs, &inner)?;
            Ok(e(op, vec![x.1[0].clone(), lo, hi, body]))
        }
        "forall_u" | "exists_u" => {
            if x.1.len() != 2 {
                return Err(raw_error(&raws[index], "malformed unbounded quantifier"));
            }
            let mut inner = locals.clone();
            inner.insert(x.1[0].0.clone());
            let body = translate_expr(&x.1[1], index, raws, const_exprs, &inner)?;
            Ok(e(op, vec![x.1[0].clone(), body]))
        }
        _ => {
            let args =
                x.1.iter()
                    .map(|a| translate_expr(a, index, raws, const_exprs, locals))
                    .collect::<R<Vec<_>>>()?;
            Ok(e(op, args))
        }
    }
}

fn translate_stmts(
    stmts: &[Stmt],
    index: usize,
    raws: &[RawInfo],
    const_exprs: &[Map<String, E>],
    locals: &BTreeSet<String>,
) -> R<Vec<Stmt>> {
    let mut scope = locals.clone();
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        budget::tick()?;
        let translated = match stmt {
            Stmt::Let {
                name,
                ty,
                init,
                mutable,
            } => {
                let init = translate_expr(init, index, raws, const_exprs, &scope)?;
                let ty = resolve_ty_new(index, ty, raws)?;
                scope.insert(name.clone());
                Stmt::Let {
                    name: name.clone(),
                    ty,
                    init,
                    mutable: *mutable,
                }
            }
            Stmt::Assign { name, value } => Stmt::Assign {
                name: name.clone(),
                value: translate_expr(value, index, raws, const_exprs, &scope)?,
            },
            Stmt::IndexAssign {
                array,
                index: idx_expr,
                value,
                ..
            } => Stmt::IndexAssign {
                array: array.clone(),
                index: translate_expr(idx_expr, index, raws, const_exprs, &scope)?,
                value: translate_expr(value, index, raws, const_exprs, &scope)?,
                node: 0,
            },
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => Stmt::If {
                cond: translate_expr(cond, index, raws, const_exprs, &scope)?,
                then_body: translate_stmts(then_body, index, raws, const_exprs, &scope)?,
                else_body: translate_stmts(else_body, index, raws, const_exprs, &scope)?,
            },
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
            } => Stmt::While {
                cond: translate_expr(cond, index, raws, const_exprs, &scope)?,
                invariants: invariants
                    .iter()
                    .map(|x| translate_expr(x, index, raws, const_exprs, &scope))
                    .collect::<R<Vec<_>>>()?,
                decreases: decreases
                    .iter()
                    .map(|x| translate_expr(x, index, raws, const_exprs, &scope))
                    .collect::<R<Vec<_>>>()?,
                body: translate_stmts(body, index, raws, const_exprs, &scope)?,
            },
            Stmt::Assert(cond, span, node) => Stmt::Assert(
                translate_expr(cond, index, raws, const_exprs, &scope)?,
                *span,
                *node,
            ),
            Stmt::Return(value) => Stmt::Return(
                value
                    .as_ref()
                    .map(|x| translate_expr(x, index, raws, const_exprs, &scope))
                    .transpose()?,
            ),
            Stmt::Block(body) => {
                Stmt::Block(translate_stmts(body, index, raws, const_exprs, &scope)?)
            }
            Stmt::Provide { bindings, body } => {
                let mut translated = Vec::with_capacity(bindings.len());
                for (effect, provider) in bindings {
                    translated.push((
                        effect.clone(),
                        translate_expr(provider, index, raws, const_exprs, &scope)?,
                    ));
                }
                Stmt::Provide {
                    bindings: translated,
                    body: translate_stmts(body, index, raws, const_exprs, &scope)?,
                }
            }
            Stmt::Call { proc, args, mode } => {
                let raw = &raws[index];
                let proc = if let Some((alias, member)) = proc.split_once('.') {
                    let target = *raw
                        .imports
                        .get(alias)
                        .ok_or_else(|| raw_error(raw, format!("unknown import alias {alias}")))?;
                    if let Some(mangled) = raws[target].procs.get(member) {
                        mangled.clone()
                    } else {
                        return Err(raw_error(
                            raw,
                            format!("unknown procedure {alias}.{member}"),
                        ));
                    }
                } else if raws[index].procs.contains_key(proc) {
                    raw.procs[proc].clone()
                } else {
                    proc.clone()
                };
                let args = args
                    .iter()
                    .map(|a| translate_expr(a, index, raws, const_exprs, &scope))
                    .collect::<R<Vec<_>>>()?;
                let mode = match mode {
                    CallMode::Bind { name, ty, mutable } => {
                        let ty = resolve_ty_new(index, ty, raws)?;
                        scope.insert(name.clone());
                        CallMode::Bind {
                            name: name.clone(),
                            ty,
                            mutable: *mutable,
                        }
                    }
                    CallMode::Assign { name } => CallMode::Assign { name: name.clone() },
                    CallMode::Discard => CallMode::Discard,
                };
                Stmt::Call { proc, args, mode }
            }
            Stmt::Spawn {
                name,
                ty,
                mutable,
                proc,
                args,
            } => {
                let raw = &raws[index];
                let proc = if let Some((alias, member)) = proc.split_once('.') {
                    let target = *raw
                        .imports
                        .get(alias)
                        .ok_or_else(|| raw_error(raw, format!("unknown import alias {alias}")))?;
                    raws[target]
                        .procs
                        .get(member)
                        .cloned()
                        .ok_or_else(|| raw_error(raw, format!("unknown procedure {alias}.{member}")))?
                } else if raw.procs.contains_key(proc) {
                    raws[index].procs[proc].clone()
                } else {
                    proc.clone()
                };
                let ty = match ty {
                    Some(ty) => Some(resolve_ty_new(index, ty, raws)?),
                    None => None,
                };
                let args = args
                    .iter()
                    .map(|a| translate_expr(a, index, raws, const_exprs, &scope))
                    .collect::<R<Vec<_>>>()?;
                if let Some(name) = name {
                    scope.insert(name.clone());
                }
                Stmt::Spawn {
                    name: name.clone(),
                    ty,
                    mutable: *mutable,
                    proc,
                    args,
                }
            }
            Stmt::Break => Stmt::Break,
            Stmt::Continue => Stmt::Continue,
        };
        out.push(translated);
    }
    Ok(out)
}

fn needs_node_id(op: &str) -> bool {
    matches!(
        op,
        "index"
            | "+"
            | "-"
            | "*"
            | "/"
            | "%"
            | "neg"
            | "<"
            | "<="
            | ">"
            | ">="
            | "=="
            | "!="
            | "@slice"
    )
}

fn assign_expr_node_ids(x: &mut E, next: &mut u64) {
    if x.0 == "text_lit" {
        return;
    }
    if needs_node_id(&x.0) {
        let id = *next;
        *next += 1;
        x.0 = format!("{}#{id}", x.0);
    }
    match x.0.as_str() {
        "field" => {
            assign_expr_node_ids(&mut x.1[0], next);
            return;
        }
        s if s.starts_with("record_new:") => {
            for i in (1..x.1.len()).step_by(2) {
                assign_expr_node_ids(&mut x.1[i], next);
            }
            return;
        }
        "record_update" => {
            assign_expr_node_ids(&mut x.1[0], next);
            for i in (2..x.1.len()).step_by(2) {
                assign_expr_node_ids(&mut x.1[i], next);
            }
            return;
        }
        "forall_b" | "exists_b" => {
            for i in 1..x.1.len() {
                assign_expr_node_ids(&mut x.1[i], next);
            }
            return;
        }
        "forall_u" | "exists_u" => {
            if x.1.len() > 1 {
                assign_expr_node_ids(&mut x.1[1], next);
            }
            return;
        }
        _ => {}
    }
    for child in &mut x.1 {
        assign_expr_node_ids(child, next);
    }
}

fn assign_stmt_node_ids(stmts: &mut [Stmt], next: &mut u64) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { init, .. } => assign_expr_node_ids(init, next),
            Stmt::Assign { value, .. } => assign_expr_node_ids(value, next),
            Stmt::IndexAssign {
                index, value, node, ..
            } => {
                *node = *next;
                *next += 1;
                assign_expr_node_ids(index, next);
                assign_expr_node_ids(value, next);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                assign_expr_node_ids(cond, next);
                assign_stmt_node_ids(then_body, next);
                assign_stmt_node_ids(else_body, next);
            }
            Stmt::While { cond, body, .. } => {
                assign_expr_node_ids(cond, next);
                assign_stmt_node_ids(body, next);
            }
            Stmt::Assert(cond, _, node) => {
                *node = *next;
                *next += 1;
                assign_expr_node_ids(cond, next);
            }
            Stmt::Provide { bindings, body } => {
                for (_, provider) in bindings {
                    assign_expr_node_ids(provider, next);
                }
                assign_stmt_node_ids(body, next);
            }
            Stmt::Return(Some(value)) => assign_expr_node_ids(value, next),
            Stmt::Block(body) => assign_stmt_node_ids(body, next),
            Stmt::Call { args, .. } => {
                for arg in args {
                    assign_expr_node_ids(arg, next);
                }
            }
            Stmt::Spawn { args, .. } => {
                for arg in args {
                    assign_expr_node_ids(arg, next);
                }
            }
            Stmt::Return(None) | Stmt::Break | Stmt::Continue => {}
        }
    }
}

fn assign_node_ids(module: &mut Module) {
    for f in &mut module.funs {
        if let Some(body) = &mut f.body {
            let mut next = 1;
            assign_expr_node_ids(body, &mut next);
        }
    }
    for p in &mut module.procs {
        let mut next = 1;
        assign_stmt_node_ids(&mut p.body, &mut next);
    }
}

fn translate_concurrent(
    decl: &ConcurrentDecl,
    index: usize,
    raws: &[RawInfo],
    const_exprs: &[Map<String, E>],
) -> R<ConcurrentDecl> {
    let raw = &raws[index];
    let state = resolve_ty_new(index, &decl.state, raws)?;
    let locals: BTreeSet<String> = ["state".to_string()].into_iter().collect();
    let tr = |x: &E| translate_expr(x, index, raws, const_exprs, &locals);
    let mut loc = decl.loc.clone();
    loc.set_origin(&raw.file, &raw.name, &raw.chain);
    let invariants = decl.invariants.iter().map(tr).collect::<R<Vec<_>>>()?;
    let terminal = decl.terminal.as_ref().map(tr).transpose()?;
    let mut tasks = Vec::with_capacity(decl.tasks.len());
    for task in &decl.tasks {
        let rely = task.rely.as_ref().map(tr).transpose()?;
        let guarantee = task.guarantee.as_ref().map(tr).transpose()?;
        let mut tloc = task.loc.clone();
        tloc.set_origin(&raw.file, &raw.name, &raw.chain);
        tasks.push(TaskDecl {
            name: task.name.clone(),
            environment: task.environment,
            actions: task
                .actions
                .iter()
                .map(|a| {
                    let mut aloc = a.loc.clone();
                    aloc.set_origin(&raw.file, &raw.name, &raw.chain);
                    ActionDecl {
                        func: a.func.clone(),
                        maps: a.maps.clone(),
                        loc: aloc,
                    }
                })
                .collect(),
            rely,
            guarantee,
            loc: tloc,
        });
    }
    let abstract_ty = decl
        .abstract_ty
        .as_ref()
        .map(|ty| resolve_ty_new(index, ty, raws))
        .transpose()?;
    let mut liveness = Vec::with_capacity(decl.liveness.len());
    for item in &decl.liveness {
        let mut lloc = item.loc.clone();
        lloc.set_origin(&raw.file, &raw.name, &raw.chain);
        liveness.push(LivenessDecl {
            name: item.name.clone(),
            from: tr(&item.from)?,
            to: tr(&item.to)?,
            measure: tr(&item.measure)?,
            fairness: item.fairness.clone(),
            loc: lloc,
        });
    }
    Ok(ConcurrentDecl {
        name: decl.name.clone(),
        state,
        init: decl.init.clone(),
        invariants,
        terminal,
        tasks,
        abstract_ty,
        abstract_init: decl.abstract_init.clone(),
        relation: decl.relation.clone(),
        liveness,
        loc,
    })
}

pub(super) fn link_program(program: &LoadedProgram) -> R<LinkedProgram> {
    let raws = build_raws(program)?;
    let n = raws.len();
    let mut const_exprs: Vec<Map<String, E>> = vec![Map::new(); n];
    let mut const_tys: Vec<Map<String, Ty>> = vec![Map::new(); n];
    let has_consts = raws.iter().any(|raw| !raw.const_names.is_empty());

    for index in 0..n {
        check_constant_dependencies(index, &raws)?;
        let raw = &raws[index];
        for name in &raw.const_names {
            let (raw_ty, raw_expr) = raw
                .const_decls
                .get(name)
                .ok_or_else(|| raw_error(raw, format!("unknown constant {name}")))?;
            let ty = resolve_ty_new(index, raw_ty, &raws)?;
            let expr = translate_expr(raw_expr, index, &raws, &const_exprs, &BTreeSet::new())
                .map_err(|e| e.context(format!("constant {name}")))?;
            let wrapped = e(&format!("@typed:{}", encode_ty(&ty)), vec![expr]);
            const_tys[index].insert(name.clone(), ty);
            const_exprs[index].insert(name.clone(), wrapped);
        }
    }

    let mut combined = Module::default();
    for index in 0..n {
        let raw = &raws[index];
        for record in &raw.parsed.records {
            let mut fields = Vec::with_capacity(record.fields.len());
            for (field, ty) in &record.fields {
                fields.push((field.clone(), resolve_ty_new(index, ty, &raws)?));
            }
            let field_names: BTreeSet<String> =
                fields.iter().map(|(name, _)| name.clone()).collect();
            let invariants = record
                .invariants
                .iter()
                .map(|inv| translate_expr(inv, index, &raws, &const_exprs, &field_names))
                .collect::<R<Vec<_>>>()?;
            let mut loc = record.loc.clone();
            loc.set_origin(&raw.file, &raw.name, &raw.chain);
            combined.records.push(RecordDecl {
                name: raw.records[&record.name].clone(),
                fields,
                invariants,
                loc,
            });
        }
        for decl in &raw.parsed.enums {
            let mut variants = Vec::with_capacity(decl.variants.len());
            for (variant, payload) in &decl.variants {
                let payload = payload
                    .iter()
                    .map(|ty| resolve_ty_new(index, ty, &raws))
                    .collect::<R<Vec<_>>>()?;
                variants.push((variant.clone(), payload));
            }
            let mut loc = decl.loc.clone();
            loc.set_origin(&raw.file, &raw.name, &raw.chain);
            combined.enums.push(EnumDecl {
                name: raw.enums[&decl.name].clone(),
                variants,
                loc,
            });
        }
        for function in &raw.parsed.funs {
            let args = function
                .args
                .iter()
                .map(|(name, ty)| Ok((name.clone(), resolve_ty_new(index, ty, &raws)?)))
                .collect::<R<Vec<_>>>()?;
            let out = resolve_ty_new(index, &function.out, &raws)?;
            let locals: BTreeSet<String> =
                function.args.iter().map(|(name, _)| name.clone()).collect();
            let p = translate_expr(&function.p, index, &raws, &const_exprs, &locals)?;
            let q = translate_expr(&function.q, index, &raws, &const_exprs, &locals)?;
            let decreases = function
                .decreases
                .as_ref()
                .map(|x| translate_expr(x, index, &raws, &const_exprs, &locals))
                .transpose()?;
            let body = function
                .body
                .as_ref()
                .map(|x| translate_expr(x, index, &raws, &const_exprs, &locals))
                .transpose()?;
            let mut loc = function.loc.clone();
            loc.set_origin(&raw.file, &raw.name, &raw.chain);
            combined.funs.push(Fun {
                name: raw.funs[&function.name].clone(),
                args,
                out,
                p,
                q,
                decreases,
                body,
                entry: function.entry,
                loc,
            });
        }
        for proc in &raw.parsed.procs {
            let args = proc
                .args
                .iter()
                .map(|(name, ty)| Ok((name.clone(), resolve_ty_new(index, ty, &raws)?)))
                .collect::<R<Vec<_>>>()?;
            let out = proc
                .out
                .as_ref()
                .map(|ty| resolve_ty_new(index, ty, &raws))
                .transpose()?;
            let locals: BTreeSet<String> = proc.args.iter().map(|(name, _)| name.clone()).collect();
            let p = translate_expr(&proc.p, index, &raws, &const_exprs, &locals)?;
            let q = translate_expr(&proc.q, index, &raws, &const_exprs, &locals)?;
            let decreases = proc
                .decreases
                .as_ref()
                .map(|x| translate_expr(x, index, &raws, &const_exprs, &locals))
                .transpose()?;
            let body = translate_stmts(&proc.body, index, &raws, &const_exprs, &locals)?;
            let mut loc = proc.loc.clone();
            loc.set_origin(&raw.file, &raw.name, &raw.chain);
            combined.procs.push(Proc {
                name: raw.procs[&proc.name].clone(),
                args,
                out,
                p,
                q,
                decreases,
                reads: proc.reads.clone(),
                modifies: proc.modifies.clone(),
                effects: proc.effects.clone(),
                body,
                entry: proc.entry,
                external: proc.external,
                loc,
            });
        }
    }

    for index in 0..n {
        let raw = &raws[index];
        for test in &raw.parsed.tests {
            let body = translate_stmts(&test.body, index, &raws, &const_exprs, &BTreeSet::new())?;
            let mut loc = test.loc.clone();
            loc.set_origin(&raw.file, &raw.name, &raw.chain);
            combined.tests.push(TestDecl {
                name: test.name.clone(),
                effects: test.effects.clone(),
                body,
                loc,
            });
        }
    }

    if let Some(raw) = raws.get(program.root) {
        for service in &raw.parsed.services {
            let key = resolve_ty_new(program.root, &service.key, &raws)?;
            let mut loc = service.loc.clone();
            loc.set_origin(&raw.file, &raw.name, &raw.chain);
            combined.services.push(ServiceDecl {
                name: service.name.clone(),
                handler: service.handler.clone(),
                key,
                loc,
            });
        }
        for decl in &raw.parsed.concurrents {
            let translated = translate_concurrent(decl, program.root, &raws, &const_exprs)?;
            combined.concurrents.push(translated);
        }
    }

    if has_consts {
        for index in 0..n {
            let raw = &raws[index];
            for name in &raw.const_names {
                let ty = const_tys[index]
                    .get(name)
                    .ok_or_else(|| raw_error(raw, format!("missing constant {name}")))?;
                let expr = const_exprs[index]
                    .get(name)
                    .ok_or_else(|| raw_error(raw, format!("missing constant {name}")))?;
                let loc = raw
                    .parsed
                    .consts
                    .iter()
                    .find(|c| c.name == *name)
                    .map(|c| {
                        let mut loc = c.loc.clone();
                        loc.set_origin(&raw.file, &raw.name, &raw.chain);
                        loc
                    })
                    .unwrap_or_default();
                combined.funs.push(Fun {
                    name: format!("{}$const${name}", raw.prefix),
                    args: vec![],
                    out: ty.clone(),
                    p: leaf("true"),
                    q: leaf("true"),
                    decreases: None,
                    body: Some(expr.clone()),
                    entry: false,
                    loc,
                });
            }
        }
    }

    let modules = raws
        .iter()
        .map(|raw| ModuleMeta {
            name: raw.name.clone(),
            file: raw.file.clone(),
            chain: raw.chain.clone(),
            prefix: raw.prefix.clone(),
            span: raw.parsed.span,
        })
        .collect();
    assign_node_ids(&mut combined);
    Ok(LinkedProgram {
        module: combined,
        modules,
    })
}

fn module_error(
    source: &SourceModule,
    chain: &str,
    span: Span,
    message: impl Into<String>,
) -> Diagnostic {
    let span = if span.is_empty() { source.span } else { span };
    Diagnostic::module(message)
        .context(format!("module {} ({chain})", source.name))
        .with_origin(source.path.clone(), source.name.clone())
        .with_span(span)
}

fn build_raws_all(program: &LoadedProgram) -> (Vec<RawInfo>, Vec<Diagnostic>) {
    let mut errors = Vec::new();
    if let Err(error) = check_import_cycles(program) {
        let diagnostic = program
            .modules
            .get(program.root)
            .map(|source| module_error(source, &source.path, source.span, error.to_string()))
            .unwrap_or(error);
        errors.push(diagnostic);
        return (Vec::new(), errors);
    }
    let chains = compute_chains(program);
    let mut name_counts: Map<String, usize> = Map::new();
    for module in &program.modules {
        *name_counts.entry(module.name.clone()).or_insert(0) += 1;
    }
    let mut raws = Vec::with_capacity(program.modules.len());
    for (index, source) in program.modules.iter().enumerate() {
        let (parsed, _parse_errors) = parse_module_all(&source.source);
        let is_root = index == program.root;
        let prefix = if is_root {
            String::new()
        } else if name_counts.get(&source.name).copied().unwrap_or(0) == 1 {
            source.name.clone()
        } else {
            format!("{}${}", source.name, index)
        };
        let mut valid = true;
        if !is_root && (parsed.funs.iter().any(|f| f.entry) || parsed.procs.iter().any(|p| p.entry))
        {
            errors.push(module_error(
                source,
                &chains[index],
                source.span,
                "entry is only allowed in the root module",
            ));
            valid = false;
        }
        if !is_root && !parsed.services.is_empty() {
            errors.push(module_error(
                source,
                &chains[index],
                source.span,
                "service is only allowed in the root module",
            ));
            valid = false;
        }
        if !is_root && !parsed.concurrents.is_empty() {
            errors.push(module_error(
                source,
                &chains[index],
                source.span,
                "concurrent is only allowed in the root module",
            ));
            valid = false;
        }
        if parsed.imports.len() != source.imports.len() {
            errors.push(module_error(
                source,
                &chains[index],
                source.span,
                format!(
                    "module {} ({}) import metadata does not match source",
                    source.name, chains[index]
                ),
            ));
            valid = false;
        }
        let mut imports = Map::new();
        if valid {
            for (decl, (alias, target)) in parsed.imports.iter().zip(&source.imports) {
                if &decl.alias != alias || *target >= program.modules.len() {
                    errors.push(module_error(
                        source,
                        &chains[index],
                        source.span,
                        format!(
                            "module {} ({}) import metadata mismatch",
                            source.name, chains[index]
                        ),
                    ));
                    valid = false;
                    break;
                }
                if program.modules[*target].name != decl.name {
                    errors.push(module_error(
                        source,
                        &chains[index],
                        source.span,
                        format!(
                            "module {} ({}) imports '{}' but snapshot module is '{}'",
                            source.name, chains[index], decl.name, program.modules[*target].name
                        ),
                    ));
                    valid = false;
                    break;
                }
                imports.insert(alias.clone(), *target);
            }
        }
        if !valid {
            continue;
        }
        let funs = parsed
            .funs
            .iter()
            .map(|f| (f.name.clone(), mangle(&prefix, &f.name)))
            .collect();
        let procs = parsed
            .procs
            .iter()
            .map(|p| (p.name.clone(), mangle(&prefix, &p.name)))
            .collect();
        let records = parsed
            .records
            .iter()
            .map(|r| (r.name.clone(), mangle(&prefix, &r.name)))
            .collect();
        let enums = parsed
            .enums
            .iter()
            .map(|e| (e.name.clone(), mangle(&prefix, &e.name)))
            .collect();
        let aliases = parsed.aliases.iter().cloned().collect();
        let const_names = parsed.consts.iter().map(|c| c.name.clone()).collect();
        let const_decls = parsed
            .consts
            .iter()
            .map(|c| (c.name.clone(), (c.ty.clone(), c.expr.clone())))
            .collect();
        raws.push(RawInfo {
            name: source.name.clone(),
            file: source.path.clone(),
            chain: chains[index].clone(),
            prefix,
            imports,
            funs,
            procs,
            records,
            enums,
            aliases,
            const_names,
            const_decls,
            parsed,
        });
    }
    (raws, errors)
}

pub(super) fn link_program_all(
    program: &LoadedProgram,
) -> (Option<LinkedProgram>, Vec<Diagnostic>) {
    let (raws, mut errors) = build_raws_all(program);
    let n = raws.len();
    let mut const_exprs: Vec<Map<String, E>> = vec![Map::new(); n];
    let mut const_tys: Vec<Map<String, Ty>> = vec![Map::new(); n];
    let has_consts = raws.iter().any(|raw| !raw.const_names.is_empty());

    for index in 0..n {
        let deps_ok = match check_constant_dependencies(index, &raws) {
            Ok(()) => true,
            Err(error) => {
                errors.push(error);
                false
            }
        };
        let raw = &raws[index];
        for name in &raw.const_names {
            let (raw_ty, raw_expr) = match raw.const_decls.get(name) {
                Some(decl) => decl,
                None => {
                    errors.push(raw_error(raw, format!("unknown constant {name}")));
                    continue;
                }
            };
            if !deps_ok {
                continue;
            }
            let ty = match resolve_ty_new(index, raw_ty, &raws) {
                Ok(ty) => ty,
                Err(error) => {
                    errors.push(error);
                    continue;
                }
            };
            let expr = match translate_expr(raw_expr, index, &raws, &const_exprs, &BTreeSet::new())
                .map_err(|e| e.context(format!("constant {name}")))
            {
                Ok(expr) => expr,
                Err(error) => {
                    errors.push(error);
                    continue;
                }
            };
            let wrapped = e(&format!("@typed:{}", encode_ty(&ty)), vec![expr]);
            const_tys[index].insert(name.clone(), ty);
            const_exprs[index].insert(name.clone(), wrapped);
        }
    }

    let mut combined = Module::default();
    for index in 0..n {
        let raw = &raws[index];
        for record in &raw.parsed.records {
            let built = (|| -> R<RecordDecl> {
                let mut fields = Vec::with_capacity(record.fields.len());
                for (field, ty) in &record.fields {
                    fields.push((field.clone(), resolve_ty_new(index, ty, &raws)?));
                }
                let field_names: BTreeSet<String> =
                    fields.iter().map(|(name, _)| name.clone()).collect();
                let invariants = record
                    .invariants
                    .iter()
                    .map(|inv| translate_expr(inv, index, &raws, &const_exprs, &field_names))
                    .collect::<R<Vec<_>>>()?;
                let mut loc = record.loc.clone();
                loc.set_origin(&raw.file, &raw.name, &raw.chain);
                Ok(RecordDecl {
                    name: raw.records[&record.name].clone(),
                    fields,
                    invariants,
                    loc,
                })
            })();
            match built {
                Ok(record) => combined.records.push(record),
                Err(error) => errors.push(error),
            }
        }
        for decl in &raw.parsed.enums {
            let built = (|| -> R<EnumDecl> {
                let mut variants = Vec::with_capacity(decl.variants.len());
                for (variant, payload) in &decl.variants {
                    let payload = payload
                        .iter()
                        .map(|ty| resolve_ty_new(index, ty, &raws))
                        .collect::<R<Vec<_>>>()?;
                    variants.push((variant.clone(), payload));
                }
                let mut loc = decl.loc.clone();
                loc.set_origin(&raw.file, &raw.name, &raw.chain);
                Ok(EnumDecl {
                    name: raw.enums[&decl.name].clone(),
                    variants,
                    loc,
                })
            })();
            match built {
                Ok(decl) => combined.enums.push(decl),
                Err(error) => errors.push(error),
            }
        }
        for function in &raw.parsed.funs {
            let built = (|| -> R<Fun> {
                let args = function
                    .args
                    .iter()
                    .map(|(name, ty)| Ok((name.clone(), resolve_ty_new(index, ty, &raws)?)))
                    .collect::<R<Vec<_>>>()?;
                let out = resolve_ty_new(index, &function.out, &raws)?;
                let locals: BTreeSet<String> =
                    function.args.iter().map(|(name, _)| name.clone()).collect();
                let p = translate_expr(&function.p, index, &raws, &const_exprs, &locals)?;
                let q = translate_expr(&function.q, index, &raws, &const_exprs, &locals)?;
                let decreases = function
                    .decreases
                    .as_ref()
                    .map(|x| translate_expr(x, index, &raws, &const_exprs, &locals))
                    .transpose()?;
                let body = function
                    .body
                    .as_ref()
                    .map(|x| translate_expr(x, index, &raws, &const_exprs, &locals))
                    .transpose()?;
                let mut loc = function.loc.clone();
                loc.set_origin(&raw.file, &raw.name, &raw.chain);
                Ok(Fun {
                    name: raw.funs[&function.name].clone(),
                    args,
                    out,
                    p,
                    q,
                    decreases,
                    body,
                    entry: function.entry,
                    loc,
                })
            })();
            match built {
                Ok(function) => combined.funs.push(function),
                Err(error) => errors.push(error),
            }
        }
        for proc in &raw.parsed.procs {
            let built = (|| -> R<Proc> {
                let args = proc
                    .args
                    .iter()
                    .map(|(name, ty)| Ok((name.clone(), resolve_ty_new(index, ty, &raws)?)))
                    .collect::<R<Vec<_>>>()?;
                let out = proc
                    .out
                    .as_ref()
                    .map(|ty| resolve_ty_new(index, ty, &raws))
                    .transpose()?;
                let locals: BTreeSet<String> =
                    proc.args.iter().map(|(name, _)| name.clone()).collect();
                let p = translate_expr(&proc.p, index, &raws, &const_exprs, &locals)?;
                let q = translate_expr(&proc.q, index, &raws, &const_exprs, &locals)?;
                let decreases = proc
                    .decreases
                    .as_ref()
                    .map(|x| translate_expr(x, index, &raws, &const_exprs, &locals))
                    .transpose()?;
                let body = translate_stmts(&proc.body, index, &raws, &const_exprs, &locals)?;
                let mut loc = proc.loc.clone();
                loc.set_origin(&raw.file, &raw.name, &raw.chain);
                Ok(Proc {
                    name: raw.procs[&proc.name].clone(),
                    args,
                    out,
                    p,
                    q,
                    decreases,
                    reads: proc.reads.clone(),
                    modifies: proc.modifies.clone(),
                    effects: proc.effects.clone(),
                    body,
                    entry: proc.entry,
                    external: proc.external,
                    loc,
                })
            })();
            match built {
                Ok(proc) => combined.procs.push(proc),
                Err(error) => errors.push(error),
            }
        }
    }

    if let Some(raw) = raws.get(program.root) {
        for service in &raw.parsed.services {
            let built = (|| -> R<ServiceDecl> {
                let key = resolve_ty_new(program.root, &service.key, &raws)?;
                let mut loc = service.loc.clone();
                loc.set_origin(&raw.file, &raw.name, &raw.chain);
                Ok(ServiceDecl {
                    name: service.name.clone(),
                    handler: service.handler.clone(),
                    key,
                    loc,
                })
            })();
            match built {
                Ok(service) => combined.services.push(service),
                Err(error) => errors.push(error),
            }
        }
        for decl in &raw.parsed.concurrents {
            match translate_concurrent(decl, program.root, &raws, &const_exprs) {
                Ok(translated) => combined.concurrents.push(translated),
                Err(error) => errors.push(error),
            }
        }
    }

    if has_consts {
        for index in 0..n {
            let raw = &raws[index];
            for name in &raw.const_names {
                let (Some(ty), Some(expr)) = (
                    const_tys[index].get(name).cloned(),
                    const_exprs[index].get(name).cloned(),
                ) else {
                    continue;
                };
                let loc = raw
                    .parsed
                    .consts
                    .iter()
                    .find(|c| c.name == *name)
                    .map(|c| {
                        let mut loc = c.loc.clone();
                        loc.set_origin(&raw.file, &raw.name, &raw.chain);
                        loc
                    })
                    .unwrap_or_default();
                combined.funs.push(Fun {
                    name: format!("{}$const${name}", raw.prefix),
                    args: vec![],
                    out: ty,
                    p: leaf("true"),
                    q: leaf("true"),
                    decreases: None,
                    body: Some(expr),
                    entry: false,
                    loc,
                });
            }
        }
    }

    for index in 0..n {
        let raw = &raws[index];
        for test in &raw.parsed.tests {
            match translate_stmts(&test.body, index, &raws, &const_exprs, &BTreeSet::new()) {
                Ok(body) => {
                    let mut loc = test.loc.clone();
                    loc.set_origin(&raw.file, &raw.name, &raw.chain);
                    combined.tests.push(TestDecl {
                        name: test.name.clone(),
                        effects: test.effects.clone(),
                        body,
                        loc,
                    });
                }
                Err(error) => errors.push(error),
            }
        }
    }

    let modules = raws
        .iter()
        .map(|raw| ModuleMeta {
            name: raw.name.clone(),
            file: raw.file.clone(),
            chain: raw.chain.clone(),
            prefix: raw.prefix.clone(),
            span: raw.parsed.span,
        })
        .collect();
    assign_node_ids(&mut combined);
    (
        Some(LinkedProgram {
            module: combined,
            modules,
        }),
        errors,
    )
}

pub(super) fn annotate_diagnostic(
    mut diagnostic: Diagnostic,
    modules: &[ModuleMeta],
) -> Diagnostic {
    let text = format!(
        "{} {}",
        diagnostic.message.as_ref(),
        diagnostic.context_items().join(" ")
    );
    let mut matched = None;
    for meta in modules {
        if !meta.prefix.is_empty() && text.contains(&format!("{}${}", meta.prefix, "")) {
            matched = Some(meta);
            break;
        }
    }
    if matched.is_none()
        && let Some(file) = diagnostic.file()
    {
        matched = modules.iter().find(|meta| meta.file == file);
    }
    if let Some(meta) = matched {
        diagnostic = diagnostic.context(format!("module {} ({})", meta.name, meta.chain));
    } else if let Some(root) = modules.iter().find(|meta| meta.prefix.is_empty()) {
        diagnostic = diagnostic.context(format!("module {} ({})", root.name, root.chain));
        matched = Some(root);
    }
    if let Some(meta) = matched {
        diagnostic.set_file_if_missing(meta.file.clone());
        diagnostic.set_module_if_missing(meta.name.clone());
        if !diagnostic.has_span() {
            diagnostic.set_span_if_missing(meta.span);
        }
    }
    diagnostic
}

pub(super) fn annotate_root_error(mut diagnostic: Diagnostic, path: &str) -> Diagnostic {
    if diagnostic.file().is_some() && diagnostic.module_name().is_some() && diagnostic.has_span() {
        return diagnostic;
    }
    let module = Path::new(path)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");
    diagnostic.set_file_if_missing(path);
    diagnostic.set_module_if_missing(module);
    if !diagnostic.has_span() {
        let span = std::fs::read_to_string(path)
            .map(|source| source_full_span(&source))
            .unwrap_or(Span {
                start: Position {
                    line: 1,
                    column: 1,
                    byte: 0,
                },
                end: Position {
                    line: 1,
                    column: 1,
                    byte: 0,
                },
            });
        diagnostic.set_span_if_missing(span);
    }
    diagnostic
}

pub(super) fn annotate_program_error(
    mut diagnostic: Diagnostic,
    program: &LoadedProgram,
) -> Diagnostic {
    if diagnostic.file().is_some() && diagnostic.module_name().is_some() && diagnostic.has_span() {
        return diagnostic;
    }
    let mut matched = program.modules.iter().find(|module| {
        diagnostic
            .context_items()
            .iter()
            .any(|c| c.starts_with(&format!("{} (", module.name)))
    });
    if matched.is_none() {
        matched = program.modules.get(program.root);
    }
    if let Some(module) = matched {
        diagnostic.set_file_if_missing(module.path.clone());
        diagnostic.set_module_if_missing(module.name.clone());
        if !diagnostic.has_span() {
            diagnostic.set_span_if_missing(module.span);
        }
    }
    if matches!(diagnostic.kind, super::outcome::Kind::InvalidInput) {
        diagnostic.set_kind(super::outcome::Kind::Module);
    }
    diagnostic
}

#[cfg(test)]
pub(super) fn artifact_magic() -> &'static str {
    SOURCE_ARTIFACT_MAGIC
}
