//! Offline registry and project navigation: `axiom map`, `axiom show` and
//! `axiom search`.
//!
//! They read only the registry tables and parsed module sources; no SMT solver
//! is started and no verified artifact or source snapshot is written.
use super::*;
use crate::outcome::json_string;
use crate::registry::{self, BuiltinKind, EffectSpec};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub(super) struct ToolError {
    pub code: i32,
    pub diagnostic: Diagnostic,
}

impl ToolError {
    fn usage(message: impl Into<String>) -> Self {
        Self {
            code: 2,
            diagnostic: Diagnostic::new(Kind::InvalidInput, message),
        }
    }
    fn not_found(message: impl Into<String>) -> Self {
        Self {
            code: 1,
            diagnostic: Diagnostic::new(Kind::InvalidInput, message),
        }
    }
    fn input(diagnostic: Diagnostic) -> Self {
        Self {
            code: 2,
            diagnostic,
        }
    }
    fn message_input(message: impl Into<String>) -> Self {
        Self::input(Diagnostic::new(Kind::InvalidInput, message))
    }
}

pub(super) fn main(args: Vec<String>) -> i32 {
    let json = super::args_format_json(&args);
    match run(&args) {
        Ok(()) => 0,
        Err(error) => {
            if json {
                super::write_stdout_json(&outcome::document("rejected", &[error.diagnostic], None));
            } else {
                eprintln!("error: {}", error.diagnostic);
            }
            error.code
        }
    }
}

#[derive(Clone)]
struct Entry {
    name: String,
    kind: String,
    signature: String,
    effects: Vec<String>,
    contracts: Vec<String>,
    ops: Vec<String>,
    docs: String,
    limits: String,
    since: String,
    module: String,
    file: String,
    entry: bool,
    expanded: Option<String>,
}

impl Entry {
    fn from_builtin(b: &registry::Builtin) -> Self {
        Self {
            name: b.name.into(),
            kind: match b.kind {
                BuiltinKind::Function => "fn".into(),
                BuiltinKind::Proc => "proc".into(),
                BuiltinKind::Special => "spec".into(),
            },
            signature: b.signature.into(),
            effects: b.effect.map(|e| vec![e.to_string()]).unwrap_or_default(),
            contracts: b.contracts.iter().map(|s| (*s).to_string()).collect(),
            ops: vec![],
            docs: b.docs.into(),
            limits: b.limits.into(),
            since: b.since.into(),
            module: "registry".into(),
            file: String::new(),
            entry: false,
            expanded: None,
        }
    }

    fn from_type(t: &registry::BuiltinType) -> Self {
        Self {
            name: t.name.into(),
            kind: "type".into(),
            signature: t.syntax.into(),
            effects: vec![],
            contracts: vec![],
            ops: vec![],
            docs: t.docs.into(),
            limits: t.limits.into(),
            since: t.since.into(),
            module: "registry".into(),
            file: String::new(),
            entry: false,
            expanded: None,
        }
    }

    fn from_effect(e: &EffectSpec) -> Self {
        Self {
            name: e.name.into(),
            kind: "effect".into(),
            signature: "effect".into(),
            effects: vec![],
            contracts: e.contracts.iter().map(|s| (*s).to_string()).collect(),
            ops: e.ops.iter().map(|s| (*s).to_string()).collect(),
            docs: e.docs.into(),
            limits: e.limits.into(),
            since: e.since.into(),
            module: "registry".into(),
            file: String::new(),
            entry: false,
            expanded: None,
        }
    }

    fn expanded_text(&self) -> String {
        if let Some(text) = &self.expanded {
            return text.clone();
        }
        if self.module != "registry" {
            return self.signature.clone();
        }
        let mut out = self.signature.clone();
        if !self.effects.is_empty() {
            out.push_str(&format!(" [effects {}]", self.effects.join(", ")));
        }
        if !self.docs.is_empty() {
            out.push_str(&format!("\ndocs: {}", self.docs));
        }
        if !self.limits.is_empty() {
            out.push_str(&format!("\nlimits: {}", self.limits));
        }
        if !self.contracts.is_empty() {
            out.push_str(&format!("\ncontracts: {}", self.contracts.join("; ")));
        }
        if !self.since.is_empty() {
            out.push_str(&format!("\nsince: {}", self.since));
        }
        out
    }

    fn json(&self, include_expanded: bool) -> String {
        let effects = self
            .effects
            .iter()
            .map(|s| json_string(s))
            .collect::<Vec<_>>()
            .join(",");
        let contracts = self
            .contracts
            .iter()
            .map(|s| json_string(s))
            .collect::<Vec<_>>()
            .join(",");
        let mut out = format!(
            "{{\"name\":{},\"kind\":{},\"signature\":{},\"effects\":[{}],\"contracts\":[{}]",
            json_string(&self.name),
            json_string(&self.kind),
            json_string(&self.signature),
            effects,
            contracts
        );
        if self.kind == "effect" {
            let ops = self
                .ops
                .iter()
                .map(|s| json_string(s))
                .collect::<Vec<_>>()
                .join(",");
            out.push_str(&format!(",\"ops\":[{ops}]"));
        }
        out.push_str(&format!(
            ",\"docs\":{},\"limits\":{},\"since\":{},\"module\":{},\"file\":{},\"entry\":{}",
            json_string(&self.docs),
            json_string(&self.limits),
            json_string(&self.since),
            json_string(&self.module),
            json_string(&self.file),
            self.entry
        ));
        if include_expanded {
            out.push_str(&format!(
                ",\"expanded\":{}",
                json_string(&self.expanded_text())
            ));
        }
        out.push('}');
        out
    }

    fn matches(&self, pattern: Option<&str>) -> bool {
        let Some(pattern) = pattern else {
            return true;
        };
        let fields = [
            self.name.as_str(),
            self.kind.as_str(),
            self.signature.as_str(),
        ];
        fields.iter().any(|field| pattern_matches(pattern, field))
            || self
                .effects
                .iter()
                .any(|effect| pattern_matches(pattern, effect))
    }
}

fn entries_json(entries: &[Entry], include_expanded: bool) -> String {
    entries
        .iter()
        .map(|entry| entry.json(include_expanded))
        .collect::<Vec<_>>()
        .join(",")
}

fn entry_header(entry: &Entry) -> String {
    match entry.kind.as_str() {
        "type" => format!("type {} : {}", entry.name, entry.signature),
        "effect" => format!("effect {} : {}", entry.name, entry.ops.join(", ")),
        _ => {
            let prefix = if entry.entry { "entry " } else { "" };
            let mut line = format!("{prefix}{} {}", entry.kind, entry.signature);
            if !entry.effects.is_empty() {
                line.push_str(&format!(" [effects {}]", entry.effects.join(", ")));
            }
            line
        }
    }
}

fn write_entry_text(entry: &Entry, details: bool, expanded: bool, indent: &str) {
    println!("{indent}{}", entry_header(entry));
    if details {
        if !entry.docs.is_empty() {
            println!("{indent}  docs: {}", entry.docs);
        }
        if !entry.limits.is_empty() {
            println!("{indent}  limits: {}", entry.limits);
        }
        if !entry.since.is_empty() && entry.kind != "type" && entry.kind != "effect" {
            println!("{indent}  since: {}", entry.since);
        }
        for contract in &entry.contracts {
            println!("{indent}  contract: {contract}");
        }
        if entry.module != "registry" && !entry.module.is_empty() {
            println!("{indent}  module: {}", entry.module);
        }
        if !entry.file.is_empty() {
            println!("{indent}  file: {}", entry.file);
        }
    }
    if expanded {
        println!("{indent}  expanded:");
        for line in entry.expanded_text().lines() {
            println!("{indent}    {line}");
        }
    }
}

fn pattern_tokens(pattern: &str) -> Vec<(char, bool)> {
    let mut tokens: Vec<(char, bool)> = Vec::new();
    for c in pattern.chars() {
        if c == '*' {
            if let Some(last) = tokens.last_mut() {
                last.1 = true;
            } else {
                tokens.push(('\0', true));
            }
        } else if c == '.' {
            tokens.push(('\0', false));
        } else {
            tokens.push((c, false));
        }
    }
    tokens
}

fn match_here(pattern: &[(char, bool)], text: &[char], mut pi: usize, mut ti: usize) -> bool {
    while pi < pattern.len() {
        let (pc, star) = pattern[pi];
        let matches = pc == '\0' || text.get(ti).is_some_and(|c| *c == pc);
        if star {
            if match_here(pattern, text, pi + 1, ti) {
                return true;
            }
            if ti < text.len() && matches {
                ti += 1;
                continue;
            }
            return false;
        }
        if ti >= text.len() || !matches {
            return false;
        }
        pi += 1;
        ti += 1;
    }
    true
}

pub(super) fn pattern_matches(pattern: &str, text: &str) -> bool {
    let pattern = pattern_tokens(pattern);
    let text = text.chars().collect::<Vec<_>>();
    (0..=text.len()).any(|start| match_here(&pattern, &text, 0, start))
}

fn kind_matches(entry_kind: &str, filter: Option<&str>) -> bool {
    let Some(filter) = filter else {
        return true;
    };
    match filter {
        "builtin" => matches!(entry_kind, "fn" | "proc" | "spec"),
        "extern" => entry_kind == "extern proc",
        "fn" => entry_kind == "fn",
        "proc" => matches!(entry_kind, "proc" | "extern proc"),
        "type" => entry_kind == "type",
        "effect" => entry_kind == "effect",
        "record" => entry_kind == "record",
        "enum" => entry_kind == "enum",
        "const" => entry_kind == "const",
        "test" => entry_kind == "test",
        "service" => entry_kind == "service",
        _ => entry_kind == filter,
    }
}

#[derive(Clone)]
struct ProjectModule {
    name: String,
    path: String,
    source: String,
    imports: Vec<(String, String)>,
    parsed: Module,
}

struct Project {
    modules: Vec<ProjectModule>,
    roots: Vec<String>,
}

fn normalize_path(path: &str) -> String {
    let normalized = path.replace('\\', "/");
    normalized
        .strip_prefix("./")
        .unwrap_or(&normalized)
        .to_string()
}

fn wildcard_match(pattern: &str, text: &str) -> bool {
    fn go(p: &[char], t: &[char], pi: usize, ti: usize) -> bool {
        if pi == p.len() {
            return ti == t.len();
        }
        match p[pi] {
            '*' => {
                let mut next = ti;
                loop {
                    if go(p, t, pi + 1, next) {
                        return true;
                    }
                    if next == t.len() {
                        return false;
                    }
                    next += 1;
                }
            }
            '?' => ti < t.len() && go(p, t, pi + 1, ti + 1),
            c => ti < t.len() && t[ti] == c && go(p, t, pi + 1, ti + 1),
        }
    }
    let p = pattern.chars().collect::<Vec<_>>();
    let t = text.chars().collect::<Vec<_>>();
    go(&p, &t, 0, 0)
}

fn collect_ax_files(dir: &Path, out: &mut Vec<String>) -> Result<(), ToolError> {
    let read = std::fs::read_dir(dir)
        .map_err(|e| ToolError::message_input(format!("cannot read {}: {e}", dir.display())))?;
    let mut entries = Vec::new();
    for entry in read {
        let entry = entry
            .map_err(|e| ToolError::message_input(format!("cannot read {}: {e}", dir.display())))?;
        entries.push(entry);
    }
    entries.sort_by_key(|entry| entry.file_name());
    for entry in entries {
        let path = entry.path();
        if path.is_dir() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if name == "target" || name.starts_with('.') || name == "node_modules" {
                continue;
            }
            collect_ax_files(&path, out)?;
        } else if path.extension().and_then(|x| x.to_str()) == Some("ax") {
            out.push(path.to_string_lossy().to_string());
        }
    }
    Ok(())
}

fn expand_one_path(input: &str) -> Result<Vec<String>, ToolError> {
    if input.contains('*') || input.contains('?') {
        let meta = input.find(['*', '?']).expect("wildcard");
        let prefix = &input[..meta];
        let separator = prefix.rfind(['/', '\\']);
        let base = match separator {
            Some(index) => &prefix[..index],
            None => ".",
        };
        let base_path = if base.is_empty() {
            Path::new(".")
        } else {
            Path::new(base)
        };
        if !base_path.is_dir() {
            return Err(ToolError::message_input(format!(
                "cannot read {}: directory not found",
                base_path.display()
            )));
        }
        let mut candidates = Vec::new();
        collect_ax_files(base_path, &mut candidates)?;
        let pattern = normalize_path(input);
        let mut matched: Vec<String> = candidates
            .into_iter()
            .filter(|candidate| wildcard_match(&pattern, &normalize_path(candidate)))
            .collect();
        matched.sort();
        matched.dedup();
        if matched.is_empty() {
            return Err(ToolError::not_found(format!(
                "no module files match {input}"
            )));
        }
        return Ok(matched);
    }
    let path = Path::new(input);
    if !path.exists() {
        return Err(ToolError::message_input(format!(
            "cannot read {input}: no such file or directory"
        )));
    }
    if path.is_dir() {
        let mut files = Vec::new();
        collect_ax_files(path, &mut files)?;
        files.sort();
        files.dedup();
        if files.is_empty() {
            return Err(ToolError::not_found(format!(
                "no .ax modules found under {input}"
            )));
        }
        return Ok(files);
    }
    Ok(vec![input.to_string()])
}

fn expand_paths(inputs: &[String]) -> Result<Vec<String>, ToolError> {
    let mut all = Vec::new();
    for input in inputs {
        all.extend(expand_one_path(input)?);
    }
    all.sort();
    all.dedup();
    if all.is_empty() {
        return Err(ToolError::not_found("no modules found"));
    }
    Ok(all)
}

fn span_text(source: &str, span: Span) -> String {
    let start = span.start.byte.min(source.len());
    let end = span.end.byte.min(source.len());
    source
        .get(start..end)
        .unwrap_or_default()
        .trim_end()
        .to_string()
}

fn load_project_paths(inputs: &[String]) -> Result<Project, ToolError> {
    let expanded = expand_paths(inputs)?;
    let mut modules: BTreeMap<String, ProjectModule> = BTreeMap::new();
    let mut roots: Vec<String> = Vec::new();
    for input in expanded {
        let limits = budget::Limits::default();
        let program = modules::load_program(&input, limits.source_bytes)
            .map_err(|error| ToolError::input(modules::annotate_root_error(error, &input)))?;
        let root_name = program.modules[program.root].name.clone();
        if !roots.contains(&root_name) {
            roots.push(root_name);
        }
        for module in &program.modules {
            if modules.contains_key(&module.path) {
                continue;
            }
            let parsed = parse_module(&module.source).map_err(|error| {
                ToolError::input(error.context(format!("{} ({})", module.name, module.path)))
            })?;
            let imports = module
                .imports
                .iter()
                .map(|(alias, target)| (alias.clone(), program.modules[*target].name.clone()))
                .collect();
            modules.insert(
                module.path.clone(),
                ProjectModule {
                    name: module.name.clone(),
                    path: module.path.clone(),
                    source: module.source.clone(),
                    imports,
                    parsed,
                },
            );
        }
    }
    let mut modules: Vec<ProjectModule> = modules.into_values().collect();
    modules.sort_by(|a, b| (&a.name, &a.path).cmp(&(&b.name, &b.path)));
    Ok(Project { modules, roots })
}

fn type_list(args: &[(String, Ty)]) -> String {
    args.iter()
        .map(|(name, ty)| format!("{name}: {}", registry::format_ty(ty)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn entry_contracts_fun(f: &Fun) -> Vec<String> {
    let mut contracts = Vec::new();
    if f.p.to_string() != "true" {
        contracts.push(format!("requires {}", f.p));
    }
    if f.q.to_string() != "true" {
        contracts.push(format!("ensures {}", f.q));
    }
    if let Some(decreases) = &f.decreases {
        contracts.push(format!("decreases {decreases}"));
    }
    contracts
}

fn entry_contracts_proc(p: &Proc) -> Vec<String> {
    let mut contracts = Vec::new();
    if p.p.to_string() != "true" {
        contracts.push(format!("requires {}", p.p));
    }
    if !p.external && p.q.to_string() != "true" {
        contracts.push(format!("ensures {}", p.q));
    }
    if let Some(decreases) = &p.decreases {
        contracts.push(format!("decreases {decreases}"));
    }
    if !p.reads.is_empty() {
        contracts.push(format!("reads {}", p.reads.join(", ")));
    }
    if !p.modifies.is_empty() {
        contracts.push(format!("modifies {}", p.modifies.join(", ")));
    }
    contracts
}

fn build_project_entries(project: &Project) -> Vec<Entry> {
    let mut entries = Vec::new();
    for module in &project.modules {
        let parsed = &module.parsed;
        for f in &parsed.funs {
            entries.push(Entry {
                name: f.name.clone(),
                kind: "fn".into(),
                signature: format!(
                    "{}({}) -> {}",
                    f.name,
                    type_list(&f.args),
                    registry::format_ty(&f.out)
                ),
                effects: vec![],
                contracts: entry_contracts_fun(f),
                ops: vec![],
                docs: String::new(),
                limits: String::new(),
                since: String::new(),
                module: module.name.clone(),
                file: module.path.clone(),
                entry: f.entry,
                expanded: Some(span_text(&module.source, f.loc.span)),
            });
        }
        for p in &parsed.procs {
            let out = p
                .out
                .as_ref()
                .map(|ty| format!(" -> {}", registry::format_ty(ty)))
                .unwrap_or_default();
            entries.push(Entry {
                name: p.name.clone(),
                kind: if p.external { "extern proc" } else { "proc" }.into(),
                signature: format!("{}({}){out}", p.name, type_list(&p.args)),
                effects: p.effects.clone(),
                contracts: entry_contracts_proc(p),
                ops: vec![],
                docs: String::new(),
                limits: if p.external {
                    "Внешний интерфейс исполняется хост-адаптером; транспорт — AXIOM_EFFECT_HOST."
                        .into()
                } else {
                    String::new()
                },
                since: String::new(),
                module: module.name.clone(),
                file: module.path.clone(),
                entry: p.entry,
                expanded: Some(span_text(&module.source, p.loc.span)),
            });
        }
        for rec in &parsed.records {
            entries.push(Entry {
                name: rec.name.clone(),
                kind: "record".into(),
                signature: format!("{} {{ {} }}", rec.name, type_list(&rec.fields)),
                effects: vec![],
                contracts: rec
                    .invariants
                    .iter()
                    .map(|inv| format!("invariant {inv}"))
                    .collect(),
                ops: vec![],
                docs: String::new(),
                limits: String::new(),
                since: String::new(),
                module: module.name.clone(),
                file: module.path.clone(),
                entry: false,
                expanded: Some(span_text(&module.source, rec.loc.span)),
            });
        }
        for decl in &parsed.enums {
            let variants = decl
                .variants
                .iter()
                .map(|(name, payload)| {
                    if payload.is_empty() {
                        name.clone()
                    } else {
                        format!(
                            "{name}({})",
                            payload
                                .iter()
                                .map(registry::format_ty)
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    }
                })
                .collect::<Vec<_>>()
                .join(" | ");
            entries.push(Entry {
                name: decl.name.clone(),
                kind: "enum".into(),
                signature: format!("{} ::= {variants}", decl.name),
                effects: vec![],
                contracts: vec![],
                ops: vec![],
                docs: String::new(),
                limits: String::new(),
                since: String::new(),
                module: module.name.clone(),
                file: module.path.clone(),
                entry: false,
                expanded: Some(span_text(&module.source, decl.loc.span)),
            });
        }
        for c in &parsed.consts {
            entries.push(Entry {
                name: c.name.clone(),
                kind: "const".into(),
                signature: format!("{}: {} = {}", c.name, registry::format_ty(&c.ty), c.expr),
                effects: vec![],
                contracts: vec![],
                ops: vec![],
                docs: String::new(),
                limits: String::new(),
                since: String::new(),
                module: module.name.clone(),
                file: module.path.clone(),
                entry: false,
                expanded: Some(span_text(&module.source, c.loc.span)),
            });
        }
        for (name, ty) in &parsed.aliases {
            entries.push(Entry {
                name: name.clone(),
                kind: "type".into(),
                signature: registry::format_ty(ty),
                effects: vec![],
                contracts: vec![],
                ops: vec![],
                docs: String::new(),
                limits: String::new(),
                since: String::new(),
                module: module.name.clone(),
                file: module.path.clone(),
                entry: false,
                expanded: Some(format!("type {name} = {}", registry::format_ty(ty))),
            });
        }
        for service in &parsed.services {
            entries.push(Entry {
                name: service.name.clone(),
                kind: "service".into(),
                signature: format!(
                    "{} {{ handler: {}, key: {} }}",
                    service.name,
                    service.handler,
                    registry::format_ty(&service.key)
                ),
                effects: vec![],
                contracts: vec![],
                ops: vec![],
                docs: String::new(),
                limits: String::new(),
                since: String::new(),
                module: module.name.clone(),
                file: module.path.clone(),
                entry: false,
                expanded: Some(span_text(&module.source, service.loc.span)),
            });
        }
        for test in &parsed.tests {
            entries.push(Entry {
                name: test.name.clone(),
                kind: "test".into(),
                signature: format!("test \"{}\"", test.name),
                effects: test.effects.clone(),
                contracts: vec![],
                ops: vec![],
                docs: String::new(),
                limits: String::new(),
                since: String::new(),
                module: module.name.clone(),
                file: module.path.clone(),
                entry: false,
                expanded: Some(span_text(&module.source, test.loc.span)),
            });
        }
    }
    entries.sort_by(|a, b| {
        (&a.module, &a.kind, &a.name, &a.signature, &a.file).cmp(&(
            &b.module,
            &b.kind,
            &b.name,
            &b.signature,
            &b.file,
        ))
    });
    entries
}

fn load_project(inputs: &[String]) -> Result<(Project, Vec<Entry>), ToolError> {
    let project = load_project_paths(inputs)?;
    let entries = build_project_entries(&project);
    Ok((project, entries))
}

fn path_like(value: &str) -> bool {
    value.ends_with(".ax")
        || value.contains('\\')
        || value.contains('/')
        || Path::new(value).exists()
}

struct Options {
    json: bool,
    sig: bool,
    docs: bool,
    outline: bool,
    deps: bool,
    callers: bool,
    expanded: bool,
    pattern: Option<String>,
    paths: Vec<String>,
    kind: Option<String>,
    file: Option<String>,
    symbols: Vec<String>,
}

fn parse_format(value: &str) -> Result<bool, ToolError> {
    match value {
        "json" => Ok(true),
        "text" => Ok(false),
        _ => Err(ToolError::usage(format!(
            "unknown format {value}; expected text or json"
        ))),
    }
}

fn parse_options(command: &str, args: &[String]) -> Result<Options, ToolError> {
    let mut o = Options {
        json: false,
        sig: false,
        docs: false,
        outline: false,
        deps: false,
        callers: false,
        expanded: false,
        pattern: None,
        paths: Vec::new(),
        kind: None,
        file: None,
        symbols: Vec::new(),
    };
    let mut i = 1;
    while i < args.len() {
        let arg = &args[i];
        if arg == "--format=json" {
            o.json = true;
        } else if arg == "--format=text" {
            o.json = false;
        } else if arg == "--format" {
            i += 1;
            let value = args
                .get(i)
                .ok_or_else(|| ToolError::usage("missing value for --format"))?;
            o.json = parse_format(value)?;
        } else if let Some(pattern) = arg.strip_prefix("--sig=") {
            o.sig = true;
            o.pattern = Some(pattern.to_string());
        } else if arg == "--sig" {
            o.sig = true;
            if command == "map"
                && let Some(next) = args.get(i + 1)
                && !next.starts_with('-')
                && !path_like(next)
                && o.pattern.is_none()
            {
                o.pattern = Some(next.clone());
                i += 1;
            }
        } else if arg == "--docs" {
            o.docs = true;
        } else if arg == "--outline" {
            o.outline = true;
        } else if arg == "--deps" {
            o.deps = true;
        } else if arg == "--callers" {
            o.callers = true;
        } else if arg == "--expanded" {
            o.expanded = true;
        } else if arg == "--kind" {
            i += 1;
            let value = args
                .get(i)
                .ok_or_else(|| ToolError::usage("missing value for --kind"))?;
            o.kind = Some(value.clone());
        } else if arg == "--file" {
            i += 1;
            let value = args
                .get(i)
                .ok_or_else(|| ToolError::usage("missing value for --file"))?;
            o.file = Some(value.clone());
        } else if arg.starts_with('-') {
            return Err(ToolError::usage(format!("unknown option {arg}")));
        } else if command == "map" {
            o.paths.push(arg.clone());
        } else if path_like(arg) && o.file.is_none() {
            o.file = Some(arg.clone());
        } else {
            o.symbols.push(arg.clone());
        }
        i += 1;
    }
    if command == "show" && o.symbols.is_empty() {
        return Err(ToolError::usage(
            "show expects SYM... [--sig] [--docs] [--expanded] [--callers] [--file PATH]",
        ));
    }
    Ok(o)
}

fn modules_json(project: &Project) -> String {
    project
        .modules
        .iter()
        .map(|module| {
            let imports = module
                .imports
                .iter()
                .map(|(alias, target)| {
                    let file = project
                        .modules
                        .iter()
                        .find(|m| &m.name == target)
                        .map(|m| m.path.clone())
                        .unwrap_or_default();
                    format!(
                        "{{\"alias\":{},\"module\":{},\"file\":{}}}",
                        json_string(alias),
                        json_string(target),
                        json_string(&file)
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            format!(
                "{{\"name\":{},\"file\":{},\"imports\":[{}]}}",
                json_string(&module.name),
                json_string(&module.path),
                imports
            )
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn deps_json(project: &Project) -> String {
    format!(
        "{{\"schema\":\"axiom.registry.v1\",\"command\":\"map\",\"mode\":\"deps\",\"modules\":[{}]}}",
        modules_json(project)
    )
}

fn run_deps(o: &Options) -> Result<(), ToolError> {
    if o.paths.is_empty() {
        return Err(ToolError::usage("map --deps requires PATH or GLOB"));
    }
    let (project, _) = load_project(&o.paths)?;
    if o.json {
        super::write_stdout_json(&deps_json(&project));
    } else {
        for module in &project.modules {
            if module.imports.is_empty() {
                println!("{} ({})", module.name, module.path);
            } else {
                let edges = module
                    .imports
                    .iter()
                    .map(|(alias, target)| {
                        if alias == target {
                            target.clone()
                        } else {
                            format!("{target} as {alias}")
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                println!("{} ({}) -> {}", module.name, module.path, edges);
            }
        }
    }
    Ok(())
}

fn run_outline(project: &Project, entries: &[Entry], o: &Options) -> Result<(), ToolError> {
    if o.json {
        let externs = entries
            .iter()
            .filter(|e| e.kind == "extern proc")
            .cloned()
            .collect::<Vec<_>>();
        let document = format!(
            "{{\"schema\":\"axiom.registry.v1\",\"command\":\"map\",\"mode\":\"outline\",\"pattern\":{},\"builtins\":[],\"types\":[],\"effects\":[],\"symbols\":[{}],\"extern_procs\":[{}],\"modules\":[{}]}}",
            o.pattern
                .as_deref()
                .map(json_string)
                .unwrap_or_else(|| "null".into()),
            entries_json(entries, o.expanded),
            entries_json(&externs, o.expanded),
            modules_json(project)
        );
        super::write_stdout_json(&document);
    } else {
        for module in &project.modules {
            println!("module {} ({})", module.name, module.path);
            for (alias, target) in &module.imports {
                if alias == target {
                    println!("  import {target}");
                } else {
                    println!("  import {target} as {alias}");
                }
            }
            for entry in entries
                .iter()
                .filter(|entry| entry.module == module.name && entry.file == module.path)
            {
                println!("  {}", entry_header(entry));
                for contract in &entry.contracts {
                    println!("    {contract}");
                }
                if o.expanded {
                    println!("    expanded:");
                    for line in entry.expanded_text().lines() {
                        println!("      {line}");
                    }
                }
            }
        }
    }
    Ok(())
}

fn run_map(o: &Options) -> Result<(), ToolError> {
    if o.deps {
        return run_deps(o);
    }
    if !o.paths.is_empty() {
        let (project, all) = load_project(&o.paths)?;
        let entries = all
            .iter()
            .filter(|e| e.matches(o.pattern.as_deref()))
            .filter(|e| kind_matches(&e.kind, o.kind.as_deref()))
            .cloned()
            .collect::<Vec<_>>();
        if entries.is_empty() {
            return Err(ToolError::not_found("no symbols matched"));
        }
        if o.outline {
            return run_outline(&project, &entries, o);
        }
        if o.json {
            let externs = entries
                .iter()
                .filter(|e| e.kind == "extern proc")
                .cloned()
                .collect::<Vec<_>>();
            let document = format!(
                "{{\"schema\":\"axiom.registry.v1\",\"command\":\"map\",\"mode\":\"map\",\"pattern\":{},\"builtins\":[],\"types\":[],\"effects\":[],\"symbols\":[{}],\"extern_procs\":[{}]}}",
                o.pattern
                    .as_deref()
                    .map(json_string)
                    .unwrap_or_else(|| "null".into()),
                entries_json(&entries, o.expanded),
                entries_json(&externs, o.expanded)
            );
            super::write_stdout_json(&document);
        } else {
            let details = !o.sig || o.docs;
            for entry in &entries {
                write_entry_text(entry, details, o.expanded, "");
            }
        }
        return Ok(());
    }
    let builtins = registry::BUILTINS
        .iter()
        .map(Entry::from_builtin)
        .filter(|e| e.matches(o.pattern.as_deref()))
        .filter(|e| kind_matches(&e.kind, o.kind.as_deref()))
        .collect::<Vec<_>>();
    let types = registry::TYPES
        .iter()
        .map(Entry::from_type)
        .filter(|e| e.matches(o.pattern.as_deref()))
        .filter(|_| kind_matches("type", o.kind.as_deref()))
        .collect::<Vec<_>>();
    let effects = registry::EFFECTS
        .iter()
        .map(Entry::from_effect)
        .filter(|e| e.matches(o.pattern.as_deref()))
        .filter(|_| kind_matches("effect", o.kind.as_deref()))
        .collect::<Vec<_>>();
    if builtins.is_empty() && types.is_empty() && effects.is_empty() {
        return Err(ToolError::not_found("no registry entries matched"));
    }
    if o.json {
        let document = format!(
            "{{\"schema\":\"axiom.registry.v1\",\"command\":\"map\",\"mode\":\"map\",\"pattern\":{},\"builtins\":[{}],\"types\":[{}],\"effects\":[{}],\"symbols\":[],\"extern_procs\":[]}}",
            o.pattern
                .as_deref()
                .map(json_string)
                .unwrap_or_else(|| "null".into()),
            entries_json(&builtins, o.expanded),
            entries_json(&types, o.expanded),
            entries_json(&effects, o.expanded)
        );
        super::write_stdout_json(&document);
    } else {
        let details = !o.sig || o.docs;
        for entry in builtins.iter().chain(&types).chain(&effects) {
            write_entry_text(entry, details, o.expanded, "");
        }
    }
    Ok(())
}

#[derive(Clone)]
struct RawCall {
    caller: String,
    caller_kind: String,
    module: String,
    file: String,
    line: u32,
    raw: String,
}

#[derive(Clone)]
struct ResolvedTarget {
    canonical: String,
    member: String,
}

struct Caller {
    name: String,
    kind: String,
    module: String,
    file: String,
    line: u32,
    via: String,
}

fn collect_calls_expr(expr: &E, out: &mut Vec<String>) {
    if let Some(name) = expr.0.strip_prefix('@') {
        out.push(name.to_string());
    }
    for arg in &expr.1 {
        collect_calls_expr(arg, out);
    }
}

fn collect_calls_stmts(stmts: &[Stmt], out: &mut Vec<String>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { init, .. } => collect_calls_expr(init, out),
            Stmt::Assign { value, .. } => collect_calls_expr(value, out),
            Stmt::IndexAssign { index, value, .. } => {
                collect_calls_expr(index, out);
                collect_calls_expr(value, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_calls_expr(cond, out);
                collect_calls_stmts(then_body, out);
                collect_calls_stmts(else_body, out);
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                collect_calls_expr(cond, out);
                for inv in invariants {
                    collect_calls_expr(inv, out);
                }
                for dec in decreases {
                    collect_calls_expr(dec, out);
                }
                collect_calls_stmts(body, out);
            }
            Stmt::Assert(cond, _, _) => collect_calls_expr(cond, out),
            Stmt::Provide { bindings, body } => {
                for (_, provider) in bindings {
                    collect_calls_expr(provider, out);
                }
                collect_calls_stmts(body, out);
            }
            Stmt::Return(Some(value)) => collect_calls_expr(value, out),
            Stmt::Return(None) | Stmt::Break | Stmt::Continue => {}
            Stmt::Block(body) => collect_calls_stmts(body, out),
            Stmt::Call { proc, args, .. } => {
                out.push(proc.clone());
                for arg in args {
                    collect_calls_expr(arg, out);
                }
            }
            Stmt::Spawn { proc, args, .. } => {
                out.push(proc.clone());
                for arg in args {
                    collect_calls_expr(arg, out);
                }
            }
        }
    }
}

fn module_raw_calls(module: &ProjectModule) -> Vec<RawCall> {
    let mut calls = Vec::new();
    let mut push = |caller: &str, caller_kind: &str, line: u32, raws: Vec<String>| {
        for raw in raws {
            calls.push(RawCall {
                caller: caller.to_string(),
                caller_kind: caller_kind.to_string(),
                module: module.name.clone(),
                file: module.path.clone(),
                line,
                raw,
            });
        }
    };
    for f in &module.parsed.funs {
        let mut raws = Vec::new();
        collect_calls_expr(&f.p, &mut raws);
        collect_calls_expr(&f.q, &mut raws);
        if let Some(decreases) = &f.decreases {
            collect_calls_expr(decreases, &mut raws);
        }
        if let Some(body) = &f.body {
            collect_calls_expr(body, &mut raws);
        }
        push(&f.name, "fn", f.loc.span.start.line, raws);
    }
    for p in &module.parsed.procs {
        let mut raws = Vec::new();
        collect_calls_expr(&p.p, &mut raws);
        collect_calls_expr(&p.q, &mut raws);
        if let Some(decreases) = &p.decreases {
            collect_calls_expr(decreases, &mut raws);
        }
        collect_calls_stmts(&p.body, &mut raws);
        push(&p.name, "proc", p.loc.span.start.line, raws);
    }
    for rec in &module.parsed.records {
        let mut raws = Vec::new();
        for inv in &rec.invariants {
            collect_calls_expr(inv, &mut raws);
        }
        push(&rec.name, "record", rec.loc.span.start.line, raws);
    }
    for c in &module.parsed.consts {
        let mut raws = Vec::new();
        collect_calls_expr(&c.expr, &mut raws);
        push(&c.name, "const", c.loc.span.start.line, raws);
    }
    calls
}

fn resolve_call(module: &ProjectModule, raw: &str) -> ResolvedTarget {
    if let Some((alias, member)) = raw.split_once('.') {
        if let Some((_, target)) = module.imports.iter().find(|(name, _)| name == alias) {
            return ResolvedTarget {
                canonical: format!("{target}.{member}"),
                member: member.to_string(),
            };
        }
        return ResolvedTarget {
            canonical: raw.to_string(),
            member: member.to_string(),
        };
    }
    if registry::find_builtin(raw).is_some() {
        return ResolvedTarget {
            canonical: raw.to_string(),
            member: raw.to_string(),
        };
    }
    let local = module.parsed.funs.iter().any(|f| f.name == raw)
        || module.parsed.procs.iter().any(|p| p.name == raw)
        || module.parsed.consts.iter().any(|c| c.name == raw);
    ResolvedTarget {
        canonical: if local {
            format!("{}.{}", module.name, raw)
        } else {
            raw.to_string()
        },
        member: raw.to_string(),
    }
}

fn canonical_query(project: &Project, query: &str) -> String {
    let Some((prefix, member)) = query.split_once('.') else {
        return query.to_string();
    };
    for module in &project.modules {
        if project.roots.contains(&module.name)
            && let Some((_, target)) = module.imports.iter().find(|(alias, _)| alias == prefix)
        {
            return format!("{target}.{member}");
        }
    }
    query.to_string()
}

fn call_matches(project: &Project, query: &str, module: &ProjectModule, raw: &str) -> bool {
    let target = resolve_call(module, raw);
    if query.contains('.') {
        return target.canonical == canonical_query(project, query);
    }
    target.member == query
}

fn find_callers(project: &Project, query: &str) -> Vec<Caller> {
    let mut callers = Vec::new();
    let mut seen = BTreeSet::new();
    for module in &project.modules {
        for call in module_raw_calls(module) {
            if call_matches(project, query, module, &call.raw)
                && seen.insert((
                    call.module.clone(),
                    call.caller.clone(),
                    call.line,
                    call.raw.clone(),
                ))
            {
                callers.push(Caller {
                    name: call.caller,
                    kind: call.caller_kind,
                    module: call.module,
                    file: call.file,
                    line: call.line,
                    via: call.raw,
                });
            }
        }
    }
    callers.sort_by(|a, b| {
        (&a.module, &a.name, a.line, &a.via).cmp(&(&b.module, &b.name, b.line, &b.via))
    });
    callers
}

fn callers_json(reports: &[(String, String, Vec<Caller>)]) -> String {
    reports
        .iter()
        .map(|(symbol, resolved, callers)| {
            let list = callers
                .iter()
                .map(|caller| {
                    format!(
                        "{{\"name\":{},\"kind\":{},\"module\":{},\"file\":{},\"line\":{},\"via\":{}}}",
                        json_string(&caller.name),
                        json_string(&caller.kind),
                        json_string(&caller.module),
                        json_string(&caller.file),
                        caller.line,
                        json_string(&caller.via)
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            format!(
                "{{\"symbol\":{},\"resolved\":{},\"callers\":[{}]}}",
                json_string(symbol),
                json_string(resolved),
                list
            )
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn run_show(o: &Options) -> Result<(), ToolError> {
    if o.outline || o.deps {
        return Err(ToolError::usage(
            "--outline and --deps are supported only by map",
        ));
    }
    if o.callers && o.file.is_none() {
        return Err(ToolError::usage(
            "show --callers requires PATH or --file PATH",
        ));
    }
    let loaded = match &o.file {
        Some(path) => Some(load_project(std::slice::from_ref(path))?),
        None => None,
    };
    let mut found = Vec::new();
    let mut caller_reports = Vec::new();
    for symbol in &o.symbols {
        let mut matches = Vec::new();
        if let Some(b) = registry::find_builtin(symbol) {
            matches.push(Entry::from_builtin(b));
        }
        if let Some(t) = registry::find_type(symbol) {
            matches.push(Entry::from_type(t));
        }
        if let Some(e) = registry::find_effect(symbol) {
            matches.push(Entry::from_effect(e));
        }
        let mut normalized = symbol.clone();
        if let Some((project, _)) = &loaded {
            normalized = canonical_query(project, symbol);
        }
        if let Some((_, entries)) = &loaded {
            for entry in entries {
                if entry.name == *symbol
                    || format!("{}.{}", entry.module, entry.name) == *symbol
                    || entry.name == normalized
                    || format!("{}.{}", entry.module, entry.name) == normalized
                {
                    matches.push(entry.clone());
                }
            }
        }
        if matches.is_empty() {
            return Err(ToolError::not_found(format!("symbol not found: {symbol}")));
        }
        if o.callers {
            let (project, _) = loaded.as_ref().expect("checked above");
            let resolved = if symbol.contains('.') {
                normalized.clone()
            } else {
                symbol.clone()
            };
            caller_reports.push((symbol.clone(), resolved, find_callers(project, symbol)));
        }
        found.extend(matches);
    }
    if o.json {
        let callers_field = if o.callers {
            format!(",\"callers\":[{}]", callers_json(&caller_reports))
        } else {
            String::new()
        };
        let document = format!(
            "{{\"schema\":\"axiom.registry.v1\",\"command\":\"show\",\"symbols\":[{}]{}}}",
            entries_json(&found, o.expanded),
            callers_field
        );
        super::write_stdout_json(&document);
    } else {
        let details = o.docs || !(o.sig || o.expanded || o.callers);
        for entry in &found {
            write_entry_text(entry, details, o.expanded, "");
        }
        if o.callers {
            for (symbol, resolved, callers) in &caller_reports {
                println!("callers of {symbol} ({resolved}):");
                if callers.is_empty() {
                    println!("  (none)");
                }
                for caller in callers {
                    println!(
                        "  {} ({}, module {}) — {}:{} via {}",
                        caller.name,
                        caller.kind,
                        caller.module,
                        caller.file,
                        caller.line,
                        caller.via
                    );
                }
            }
        }
    }
    Ok(())
}

struct SearchOptions {
    query: String,
    json: bool,
    kind: Option<String>,
    paths: Vec<String>,
}

fn parse_search_options(args: &[String]) -> Result<SearchOptions, ToolError> {
    let mut json = false;
    let mut kind = None;
    let mut paths = Vec::new();
    let mut query: Option<String> = None;
    let mut i = 1;
    while i < args.len() {
        let arg = &args[i];
        if arg == "--format=json" {
            json = true;
        } else if arg == "--format=text" {
            json = false;
        } else if arg == "--format" {
            i += 1;
            let value = args
                .get(i)
                .ok_or_else(|| ToolError::usage("missing value for --format"))?;
            json = parse_format(value)?;
        } else if let Some(value) = arg.strip_prefix("--kind=") {
            kind = Some(value.to_string());
        } else if arg == "--kind" {
            i += 1;
            let value = args
                .get(i)
                .ok_or_else(|| ToolError::usage("missing value for --kind"))?;
            kind = Some(value.clone());
        } else if let Some(value) = arg.strip_prefix("--file=") {
            paths.push(value.to_string());
        } else if arg == "--file" {
            i += 1;
            let value = args
                .get(i)
                .ok_or_else(|| ToolError::usage("missing value for --file"))?;
            paths.push(value.clone());
        } else if arg.starts_with('-') {
            return Err(ToolError::usage(format!("unknown option {arg}")));
        } else if query.is_none() {
            query = Some(arg.clone());
        } else {
            paths.push(arg.clone());
        }
        i += 1;
    }
    let query = query.ok_or_else(|| {
        ToolError::usage("search expects KW [PATH...] [--kind KIND] [--format=text|json]")
    })?;
    if query.is_empty() {
        return Err(ToolError::usage("search keyword must not be empty"));
    }
    Ok(SearchOptions {
        query,
        json,
        kind,
        paths,
    })
}

fn search_matches(entry: &Entry, query_lower: &str) -> bool {
    if entry.name.to_lowercase().contains(query_lower) {
        return true;
    }
    if !entry.module.is_empty() {
        let qualified = format!("{}.{}", entry.module, entry.name).to_lowercase();
        if qualified.contains(query_lower) {
            return true;
        }
    }
    false
}

fn search_kind_matches(entry: &Entry, from_registry: bool, filter: Option<&str>) -> bool {
    let Some(filter) = filter else {
        return true;
    };
    if filter == "builtin" {
        return from_registry && matches!(entry.kind.as_str(), "fn" | "proc" | "spec");
    }
    kind_matches(&entry.kind, Some(filter))
}

fn run_search(args: &[String]) -> Result<(), ToolError> {
    let o = parse_search_options(args)?;
    let valid_kinds = [
        "builtin", "extern", "fn", "proc", "type", "effect", "record", "enum", "const", "test",
        "service",
    ];
    if let Some(kind) = &o.kind
        && !valid_kinds.contains(&kind.as_str())
    {
        return Err(ToolError::usage(format!("unknown kind {kind}")));
    }
    let query_lower = o.query.to_lowercase();
    let mut hits: Vec<(u8, Entry)> = Vec::new();
    let standard = registry::BUILTINS
        .iter()
        .map(Entry::from_builtin)
        .chain(registry::TYPES.iter().map(Entry::from_type))
        .chain(registry::EFFECTS.iter().map(Entry::from_effect));
    for entry in standard {
        if search_matches(&entry, &query_lower)
            && search_kind_matches(&entry, true, o.kind.as_deref())
        {
            hits.push((0, entry));
        }
    }
    let project_paths = if o.kind.as_deref() == Some("builtin") {
        Vec::new()
    } else if o.paths.is_empty() {
        let mut files = Vec::new();
        collect_ax_files(Path::new("."), &mut files)?;
        files.sort();
        files.dedup();
        files
    } else {
        o.paths.clone()
    };
    if !project_paths.is_empty() {
        let entries = if o.paths.is_empty() {
            let mut entries = Vec::new();
            for path in &project_paths {
                if let Ok((_, parsed)) = load_project(std::slice::from_ref(path)) {
                    entries.extend(parsed);
                }
            }
            entries
        } else {
            load_project(&project_paths)?.1
        };
        for entry in entries {
            if search_matches(&entry, &query_lower)
                && search_kind_matches(&entry, false, o.kind.as_deref())
            {
                hits.push((1, entry));
            }
        }
    }
    if hits.is_empty() {
        return Err(ToolError::not_found(format!(
            "no symbols match {}",
            o.query
        )));
    }
    hits.sort_by(|a, b| {
        (
            a.0,
            &a.1.module,
            &a.1.kind,
            &a.1.name,
            &a.1.signature,
            &a.1.file,
        )
            .cmp(&(
                b.0,
                &b.1.module,
                &b.1.kind,
                &b.1.name,
                &b.1.signature,
                &b.1.file,
            ))
    });
    if o.json {
        let results = hits
            .iter()
            .map(|(_, entry)| entry.json(false))
            .collect::<Vec<_>>()
            .join(",");
        let kind_json = o
            .kind
            .as_deref()
            .map(json_string)
            .unwrap_or_else(|| "null".into());
        let document = format!(
            "{{\"schema\":\"axiom.registry.v1\",\"command\":\"search\",\"query\":{},\"kind\":{},\"count\":{},\"results\":[{}]}}",
            json_string(&o.query),
            kind_json,
            hits.len(),
            results
        );
        super::write_stdout_json(&document);
    } else {
        for (_, entry) in &hits {
            write_entry_text(entry, true, false, "");
        }
    }
    Ok(())
}

fn run(args: &[String]) -> Result<(), ToolError> {
    let command = args
        .first()
        .map(String::as_str)
        .ok_or_else(|| ToolError::usage("expected map, show or search"))?;
    if command == "search" {
        return run_search(args);
    }
    if !matches!(command, "map" | "show") {
        return Err(ToolError::usage(format!("unknown command {command}")));
    }
    let options = parse_options(command, args)?;
    let valid_kinds = [
        "builtin", "extern", "fn", "proc", "type", "effect", "record", "enum", "const", "test",
        "service",
    ];
    if let Some(kind) = &options.kind
        && !valid_kinds.contains(&kind.as_str())
    {
        return Err(ToolError::usage(format!("unknown kind {kind}")));
    }
    if command == "map" {
        if options.callers {
            return Err(ToolError::usage("--callers is supported only by show"));
        }
        run_map(&options)
    } else {
        run_show(&options)
    }
}
