//! Incremental check planning (V3): symbol dependency graph, normalized
//! declaration hashes, `--changed` selection and baseline persistence.
use super::modules::{LinkedProgram, LoadedProgram};
use super::*;
use axiom::cache::{Baseline, SymbolHashes, load_baseline, save_baseline};
use std::collections::{BTreeMap as Map, BTreeSet};
use std::path::Path;

#[derive(Clone, Debug, Default)]
pub(super) struct Analysis {
    /// Verification order: records, pure functions, procedures.
    pub order: Vec<String>,
    pub hashes: Map<String, SymbolHashes>,
    pub deps: Map<String, BTreeSet<String>>,
    pub reverse: Map<String, BTreeSet<String>>,
}

impl Analysis {
    pub fn matching_order(&self, selected: &BTreeSet<String>) -> Vec<String> {
        self.order
            .iter()
            .filter(|name| selected.contains(*name))
            .cloned()
            .collect()
    }

    pub fn all_verifiable(&self) -> BTreeSet<String> {
        self.order.iter().cloned().collect()
    }
}

fn hash_text(text: &str) -> String {
    axiom::cache::sha256_hex(text.as_bytes())
}

fn visit_type(ty: &Ty, known: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match ty {
        Ty::Bool | Ty::Int(..) | Ty::Text => {}
        Ty::Array(inner) | Ty::Slice(inner) | Ty::Option(inner) | Ty::List(inner) => {
            visit_type(inner, known, out);
        }
        Ty::Result(ok, err) => {
            visit_type(ok, known, out);
            visit_type(err, known, out);
        }
        Ty::Map(key, value) => {
            visit_type(key, known, out);
            visit_type(value, known, out);
        }
        Ty::Record(name) | Ty::Enum(name) => {
            if known.contains(name) {
                out.insert(name.clone());
            }
        }
    }
}

fn visit_expr(x: &E, known: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    let op = x.0.as_str();
    if let Some(callee) = op.strip_prefix('@') {
        if known.contains(callee) {
            out.insert(callee.to_string());
        }
    } else if let Some(name) = op.strip_prefix("record_new:") {
        if known.contains(name) {
            out.insert(name.to_string());
        }
    } else if let Some(rest) = op.strip_prefix("enum_new:")
        && let Some((name, _)) = rest.split_once(':')
        && known.contains(name)
    {
        out.insert(name.to_string());
    }
    for arg in &x.1 {
        visit_expr(arg, known, out);
    }
}

fn visit_stmts(stmts: &[Stmt], known: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { init, .. } => visit_expr(init, known, out),
            Stmt::Assign { value, .. } => visit_expr(value, known, out),
            Stmt::IndexAssign { index, value, .. } => {
                visit_expr(index, known, out);
                visit_expr(value, known, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                visit_expr(cond, known, out);
                visit_stmts(then_body, known, out);
                visit_stmts(else_body, known, out);
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                visit_expr(cond, known, out);
                for inv in invariants {
                    visit_expr(inv, known, out);
                }
                for dec in decreases {
                    visit_expr(dec, known, out);
                }
                visit_stmts(body, known, out);
            }
            Stmt::Assert(cond, _) => visit_expr(cond, known, out),
            Stmt::Return(Some(value)) => visit_expr(value, known, out),
            Stmt::Return(None) | Stmt::Break | Stmt::Continue => {}
            Stmt::Block(body) => visit_stmts(body, known, out),
            Stmt::Call { proc, args, .. } => {
                if known.contains(proc) {
                    out.insert(proc.clone());
                }
                for arg in args {
                    visit_expr(arg, known, out);
                }
            }
        }
    }
}

fn fun_hashes(f: &Fun) -> SymbolHashes {
    SymbolHashes {
        contract: hash_text(&format!(
            "fun|{:?}|{:?}|{:?}|{:?}|{:?}|{}",
            f.args, f.out, f.p, f.q, f.decreases, f.entry
        )),
        body: hash_text(&format!("{:?}", f.body)),
    }
}

fn proc_hashes(p: &Proc) -> SymbolHashes {
    SymbolHashes {
        contract: hash_text(&format!(
            "proc|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{}|{}",
            p.args,
            p.out,
            p.p,
            p.q,
            p.decreases,
            p.reads,
            p.modifies,
            p.effects,
            p.entry,
            p.external
        )),
        body: hash_text(&format!("{:?}", p.body)),
    }
}

fn record_hashes(r: &RecordDecl) -> SymbolHashes {
    SymbolHashes {
        contract: hash_text(&format!("record|{:?}|{:?}", r.fields, r.invariants)),
        body: hash_text(""),
    }
}

fn enum_hashes(e: &EnumDecl) -> SymbolHashes {
    SymbolHashes {
        contract: hash_text(&format!("enum|{:?}", e.variants)),
        body: hash_text(""),
    }
}

pub(super) fn analyze(module: &Module) -> Analysis {
    let mut analysis = Analysis::default();
    for rec in &module.records {
        analysis.hashes.insert(rec.name.clone(), record_hashes(rec));
        analysis.order.push(rec.name.clone());
    }
    for fun in &module.funs {
        analysis.hashes.insert(fun.name.clone(), fun_hashes(fun));
        analysis.order.push(fun.name.clone());
    }
    for proc in &module.procs {
        analysis.hashes.insert(proc.name.clone(), proc_hashes(proc));
        analysis.order.push(proc.name.clone());
    }
    for decl in &module.enums {
        analysis.hashes.insert(decl.name.clone(), enum_hashes(decl));
    }
    let known: BTreeSet<String> = analysis.hashes.keys().cloned().collect();

    for rec in &module.records {
        let mut deps = BTreeSet::new();
        for (_, ty) in &rec.fields {
            visit_type(ty, &known, &mut deps);
        }
        for inv in &rec.invariants {
            visit_expr(inv, &known, &mut deps);
        }
        analysis.deps.insert(rec.name.clone(), deps);
    }
    for fun in &module.funs {
        let mut deps = BTreeSet::new();
        for (_, ty) in &fun.args {
            visit_type(ty, &known, &mut deps);
        }
        visit_type(&fun.out, &known, &mut deps);
        visit_expr(&fun.p, &known, &mut deps);
        visit_expr(&fun.q, &known, &mut deps);
        if let Some(dec) = &fun.decreases {
            visit_expr(dec, &known, &mut deps);
        }
        if let Some(body) = &fun.body {
            visit_expr(body, &known, &mut deps);
        }
        analysis.deps.insert(fun.name.clone(), deps);
    }
    for proc in &module.procs {
        let mut deps = BTreeSet::new();
        for (_, ty) in &proc.args {
            visit_type(ty, &known, &mut deps);
        }
        if let Some(out) = &proc.out {
            visit_type(out, &known, &mut deps);
        }
        visit_expr(&proc.p, &known, &mut deps);
        visit_expr(&proc.q, &known, &mut deps);
        if let Some(dec) = &proc.decreases {
            visit_expr(dec, &known, &mut deps);
        }
        visit_stmts(&proc.body, &known, &mut deps);
        analysis.deps.insert(proc.name.clone(), deps);
    }
    for decl in &module.enums {
        let mut deps = BTreeSet::new();
        for (_, payload) in &decl.variants {
            for ty in payload {
                visit_type(ty, &known, &mut deps);
            }
        }
        analysis.deps.insert(decl.name.clone(), deps);
    }

    let named_deps: Vec<(String, BTreeSet<String>)> = analysis
        .deps
        .iter()
        .map(|(name, deps)| (name.clone(), deps.clone()))
        .collect();
    for (name, deps) in named_deps {
        for dep in deps {
            analysis
                .reverse
                .entry(dep)
                .or_default()
                .insert(name.clone());
        }
    }
    analysis
}

fn mangle_name(prefix: &str, member: &str) -> String {
    if prefix.is_empty() {
        member.to_string()
    } else {
        format!("{prefix}${member}")
    }
}

/// Resolve a user-facing target (`f`, `module.f`, `alias.f` or a linked name).
pub(super) fn resolve_target(
    loaded: &LoadedProgram,
    linked: &LinkedProgram,
    known: &BTreeSet<String>,
    target: &str,
) -> Option<String> {
    if known.contains(target) {
        return Some(target.to_string());
    }
    if let Some((qualifier, member)) = target.split_once('.') {
        // Import alias in a module (`alias.f`) or a module name (`mod.f`).
        for (index, module) in loaded.modules.iter().enumerate() {
            if let Some((_, target_index)) =
                module.imports.iter().find(|(alias, _)| alias == qualifier)
                && let Some(meta) = linked.modules.get(*target_index)
            {
                let candidate = mangle_name(&meta.prefix, member);
                if known.contains(&candidate) {
                    return Some(candidate);
                }
            }
            if let Some(meta) = linked.modules.get(index)
                && meta.name == qualifier
            {
                let candidate = mangle_name(&meta.prefix, member);
                if known.contains(&candidate) {
                    return Some(candidate);
                }
            }
        }
    }
    None
}

pub(super) fn transitive_closure(
    roots: &BTreeSet<String>,
    deps: &Map<String, BTreeSet<String>>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut stack: Vec<String> = roots.iter().cloned().collect();
    while let Some(name) = stack.pop() {
        if !out.insert(name.clone()) {
            continue;
        }
        if let Some(next) = deps.get(&name) {
            for dep in next {
                if !out.contains(dep) {
                    stack.push(dep.clone());
                }
            }
        }
    }
    out
}

#[derive(Clone, Debug, Default)]
pub(super) struct Plan {
    /// `None` verifies the whole module; `Some` verifies only the listed symbols.
    pub filter: Option<BTreeSet<String>>,
    pub selected_order: Vec<String>,
    pub changed_only: bool,
    pub baseline_before: Option<String>,
    pub warning: Option<String>,
    pub update_full: bool,
    pub update_set: Option<BTreeSet<String>>,
}

pub(super) struct PlanInput<'a> {
    pub loaded: &'a LoadedProgram,
    pub linked: &'a LinkedProgram,
    pub analysis: &'a Analysis,
    pub root_path: &'a str,
    pub cache_dir: Option<&'a Path>,
    pub targets: &'a [String],
    pub changed: bool,
}

pub(super) fn plan(input: &PlanInput<'_>) -> R<Plan> {
    let PlanInput {
        loaded,
        linked,
        analysis,
        root_path,
        cache_dir,
        targets,
        changed,
    } = *input;
    let known: BTreeSet<String> = analysis.hashes.keys().cloned().collect();
    let load_existing = || cache_dir.and_then(|dir| load_baseline(dir, root_path));
    if !targets.is_empty() {
        let mut roots = BTreeSet::new();
        for target in targets {
            let resolved = resolve_target(loaded, linked, &known, target).ok_or_else(|| {
                Diagnostic::new(Kind::UnknownSymbol, format!("unknown symbol `{target}`"))
            })?;
            roots.insert(resolved);
        }
        let closure = transitive_closure(&roots, &analysis.deps);
        let selected_order = analysis.matching_order(&closure);
        return Ok(Plan {
            filter: Some(closure.clone()),
            selected_order,
            changed_only: false,
            baseline_before: load_existing().map(|b| b.snapshot),
            warning: None,
            update_full: false,
            update_set: Some(closure),
        });
    }
    if changed {
        if let Some(baseline) = load_existing() {
            let mut roots = BTreeSet::new();
            for (name, current) in &analysis.hashes {
                match baseline.symbols.get(name) {
                    None => {
                        roots.insert(name.clone());
                        if let Some(callers) = analysis.reverse.get(name) {
                            roots.extend(callers.iter().cloned());
                        }
                    }
                    Some(old) => {
                        if old.contract != current.contract {
                            roots.insert(name.clone());
                            if let Some(callers) = analysis.reverse.get(name) {
                                roots.extend(callers.iter().cloned());
                            }
                        }
                        if old.body != current.body {
                            roots.insert(name.clone());
                        }
                    }
                }
            }
            let closure = transitive_closure(&roots, &analysis.deps);
            let selected_order = analysis.matching_order(&closure);
            return Ok(Plan {
                filter: Some(closure.clone()),
                selected_order,
                changed_only: true,
                baseline_before: Some(baseline.snapshot),
                warning: None,
                update_full: false,
                update_set: Some(closure),
            });
        }
        let all = analysis.all_verifiable();
        let selected_order = analysis.matching_order(&all);
        return Ok(Plan {
            filter: Some(all),
            selected_order,
            changed_only: true,
            baseline_before: None,
            warning: Some("no baseline snapshot; checking all symbols".to_string()),
            update_full: true,
            update_set: None,
        });
    }
    Ok(Plan {
        filter: None,
        selected_order: Vec::new(),
        changed_only: false,
        baseline_before: load_existing().map(|b| b.snapshot),
        warning: None,
        update_full: true,
        update_set: None,
    })
}

pub(super) fn full_plan(_analysis: &Analysis) -> Plan {
    Plan {
        filter: None,
        selected_order: Vec::new(),
        changed_only: false,
        baseline_before: None,
        warning: None,
        update_full: true,
        update_set: None,
    }
}

pub(super) fn record_baseline(
    cache_dir: Option<&Path>,
    root_path: &str,
    analysis: &Analysis,
    snapshot: &str,
    plan: &Plan,
) {
    let Some(cache_dir) = cache_dir else {
        return;
    };
    if let Some(set) = &plan.update_set
        && set.is_empty()
        && !plan.update_full
    {
        return;
    }
    let mut baseline = if plan.update_full {
        Baseline::new(snapshot)
    } else {
        load_baseline(cache_dir, root_path).unwrap_or_else(|| Baseline::new(snapshot))
    };
    baseline.snapshot = snapshot.to_string();
    if plan.update_full {
        baseline.symbols = analysis.hashes.clone();
    } else if let Some(set) = &plan.update_set {
        for name in set {
            if let Some(hashes) = analysis.hashes.get(name) {
                baseline.symbols.insert(name.clone(), hashes.clone());
            }
        }
    }
    let _ = save_baseline(cache_dir, root_path, &baseline);
}
