//! Offline registry inspection commands: `axiom map` and `axiom show`.
//!
//! They read only the registry tables and parsed module sources; no SMT solver
//! is started and no verified artifact or source snapshot is written.
use super::*;
use crate::outcome::json_string;
use crate::registry::{self, BuiltinKind, EffectSpec};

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
        }
    }

    fn json(&self) -> String {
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
            ",\"docs\":{},\"limits\":{},\"since\":{},\"module\":{},\"file\":{}}}",
            json_string(&self.docs),
            json_string(&self.limits),
            json_string(&self.since),
            json_string(&self.module),
            json_string(&self.file)
        ));
        out
    }
}

fn entries_json(entries: &[Entry]) -> String {
    entries
        .iter()
        .map(Entry::json)
        .collect::<Vec<_>>()
        .join(",")
}

fn write_entry_text(entry: &Entry, signatures_only: bool, docs: bool) {
    match entry.kind.as_str() {
        "type" => println!("type {} : {}", entry.name, entry.signature),
        "effect" => println!("effect {} : {}", entry.name, entry.ops.join(", ")),
        _ => {
            print!("{} {}", entry.kind, entry.signature);
            if !entry.effects.is_empty() {
                print!(" [effects {}]", entry.effects.join(", "));
            }
            println!();
        }
    }
    if signatures_only && !docs {
        return;
    }
    if !entry.docs.is_empty() {
        println!("  docs: {}", entry.docs);
    }
    if !entry.limits.is_empty() {
        println!("  limits: {}", entry.limits);
    }
    if !entry.since.is_empty() && entry.kind != "type" && entry.kind != "effect" {
        println!("  since: {}", entry.since);
    }
    for contract in &entry.contracts {
        println!("  contract: {contract}");
    }
    if entry.module != "registry" && !entry.module.is_empty() {
        println!("  module: {}", entry.module);
    }
    if !entry.file.is_empty() {
        println!("  file: {}", entry.file);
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

impl Entry {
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

fn kind_matches(entry_kind: &str, filter: Option<&str>) -> bool {
    let Some(filter) = filter else {
        return true;
    };
    match filter {
        "builtin" => matches!(entry_kind, "fn" | "proc" | "spec"),
        "extern" => entry_kind == "extern proc",
        "fn" => entry_kind == "fn",
        "proc" => entry_kind == "proc",
        "type" => entry_kind == "type",
        "effect" => entry_kind == "effect",
        "record" => entry_kind == "record",
        "enum" => entry_kind == "enum",
        "const" => entry_kind == "const",
        _ => entry_kind == filter,
    }
}

fn load_project_entries(path: &str) -> Result<Vec<Entry>, ToolError> {
    let limits = budget::Limits::default();
    let program = modules::load_program(path, limits.source_bytes)
        .map_err(|error| ToolError::input(modules::annotate_root_error(error, path)))?;
    let mut entries = Vec::new();
    for module in &program.modules {
        let parsed = parse_module(&module.source).map_err(|error| {
            ToolError::input(error.context(format!("{} ({})", module.name, module.path)))
        })?;
        for f in &parsed.funs {
            let args = f
                .args
                .iter()
                .map(|(name, ty)| format!("{name}: {}", registry::format_ty(ty)))
                .collect::<Vec<_>>()
                .join(", ");
            let mut contracts = Vec::new();
            if f.p.to_string() != "true" {
                contracts.push(format!("requires {}", f.p));
            }
            if f.q.to_string() != "true" {
                contracts.push(format!("ensures {}", f.q));
            }
            entries.push(Entry {
                name: f.name.clone(),
                kind: "fn".into(),
                signature: format!("{}({args}) -> {}", f.name, registry::format_ty(&f.out)),
                effects: vec![],
                contracts,
                ops: vec![],
                docs: String::new(),
                limits: String::new(),
                since: String::new(),
                module: module.name.clone(),
                file: module.path.clone(),
            });
        }
        for p in &parsed.procs {
            let args = p
                .args
                .iter()
                .map(|(name, ty)| format!("{name}: {}", registry::format_ty(ty)))
                .collect::<Vec<_>>()
                .join(", ");
            let out = p
                .out
                .as_ref()
                .map(|ty| format!(" -> {}", registry::format_ty(ty)))
                .unwrap_or_default();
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
            entries.push(Entry {
                name: p.name.clone(),
                kind: if p.external { "extern proc" } else { "proc" }.into(),
                signature: format!("{}({args}){out}", p.name),
                effects: p.effects.clone(),
                contracts,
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
            });
        }
        for rec in &parsed.records {
            let fields = rec
                .fields
                .iter()
                .map(|(name, ty)| format!("{name}: {}", registry::format_ty(ty)))
                .collect::<Vec<_>>()
                .join(", ");
            entries.push(Entry {
                name: rec.name.clone(),
                kind: "record".into(),
                signature: format!("{} {{ {fields} }}", rec.name),
                effects: vec![],
                contracts: vec![],
                ops: vec![],
                docs: String::new(),
                limits: String::new(),
                since: String::new(),
                module: module.name.clone(),
                file: module.path.clone(),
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
            });
        }
    }
    entries.sort_by(|a, b| {
        (&a.module, &a.kind, &a.name, &a.signature).cmp(&(
            &b.module,
            &b.kind,
            &b.name,
            &b.signature,
        ))
    });
    Ok(entries)
}

fn path_like(value: &str) -> bool {
    value.ends_with(".ax")
        || value.contains('\\')
        || value.contains('/')
        || std::path::Path::new(value).exists()
}

struct Options {
    json: bool,
    sig: bool,
    docs: bool,
    pattern: Option<String>,
    path: Option<String>,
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
        pattern: None,
        path: None,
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
        } else if arg == "--sig" {
            o.sig = true;
            if command == "map"
                && let Some(next) = args.get(i + 1)
                && !next.starts_with('-')
                && !path_like(next)
                && o.path.is_none()
            {
                o.pattern = Some(next.clone());
                i += 1;
            }
        } else if arg == "--docs" {
            o.docs = true;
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
            if o.path.replace(arg.clone()).is_some() {
                return Err(ToolError::usage(
                    "map expects at most one PATH in this slice",
                ));
            }
        } else if path_like(arg) && o.file.is_none() {
            o.file = Some(arg.clone());
        } else {
            o.symbols.push(arg.clone());
        }
        i += 1;
    }
    if command == "show" && o.symbols.is_empty() {
        return Err(ToolError::usage(
            "show expects SYM... [--sig] [--docs] [--file PATH]",
        ));
    }
    Ok(o)
}

fn run_map(o: &Options) -> Result<(), ToolError> {
    if let Some(path) = &o.path {
        let all = load_project_entries(path)?;
        let entries = all
            .iter()
            .filter(|e| e.matches(o.pattern.as_deref()))
            .filter(|e| kind_matches(&e.kind, o.kind.as_deref()))
            .cloned()
            .collect::<Vec<_>>();
        if o.json {
            let externs = entries
                .iter()
                .filter(|e| e.kind == "extern proc")
                .cloned()
                .collect::<Vec<_>>();
            let document = format!(
                "{{\"schema\":\"axiom.registry.v1\",\"command\":\"map\",\"pattern\":{},\"builtins\":[],\"types\":[],\"effects\":[],\"symbols\":[{}],\"extern_procs\":[{}]}}",
                o.pattern
                    .as_deref()
                    .map(json_string)
                    .unwrap_or_else(|| "null".into()),
                entries_json(&entries),
                entries_json(&externs)
            );
            super::write_stdout_json(&document);
        } else {
            for entry in &entries {
                write_entry_text(entry, o.sig, o.docs);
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
    if o.json {
        let document = format!(
            "{{\"schema\":\"axiom.registry.v1\",\"command\":\"map\",\"pattern\":{},\"builtins\":[{}],\"types\":[{}],\"effects\":[{}],\"symbols\":[],\"extern_procs\":[]}}",
            o.pattern
                .as_deref()
                .map(json_string)
                .unwrap_or_else(|| "null".into()),
            entries_json(&builtins),
            entries_json(&types),
            entries_json(&effects)
        );
        super::write_stdout_json(&document);
    } else {
        for entry in builtins.iter().chain(&types).chain(&effects) {
            write_entry_text(entry, o.sig, o.docs);
        }
    }
    Ok(())
}

fn run_show(o: &Options) -> Result<(), ToolError> {
    let project = match &o.file {
        Some(path) => load_project_entries(path)?,
        None => Vec::new(),
    };
    let mut found = Vec::new();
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
        for entry in &project {
            if entry.name == *symbol || format!("{}.{}", entry.module, entry.name) == *symbol {
                matches.push(entry.clone());
            }
        }
        if matches.is_empty() {
            return Err(ToolError::not_found(format!("symbol not found: {symbol}")));
        }
        found.extend(matches);
    }
    if o.json {
        let document = format!(
            "{{\"schema\":\"axiom.registry.v1\",\"command\":\"show\",\"symbols\":[{}]}}",
            entries_json(&found)
        );
        super::write_stdout_json(&document);
    } else {
        for entry in &found {
            write_entry_text(entry, o.sig, o.docs);
        }
    }
    Ok(())
}

fn run(args: &[String]) -> Result<(), ToolError> {
    let command = args
        .first()
        .map(String::as_str)
        .ok_or_else(|| ToolError::usage("expected map or show"))?;
    if !matches!(command, "map" | "show") {
        return Err(ToolError::usage(format!("unknown command {command}")));
    }
    let options = parse_options(command, args)?;
    let valid_kinds = [
        "builtin", "extern", "fn", "proc", "type", "effect", "record", "enum", "const",
    ];
    if let Some(kind) = &options.kind
        && !valid_kinds.contains(&kind.as_str())
    {
        return Err(ToolError::usage(format!("unknown kind {kind}")));
    }
    if command == "map" {
        run_map(&options)
    } else {
        run_show(&options)
    }
}
