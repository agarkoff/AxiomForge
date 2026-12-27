//! Verification of the imperative core: procedures, arrays, loops and bounded quantifiers.
//! The generated verification conditions are discharged by an SMT solver (Z3).
use super::*;
use crate::outcome::{Counterexample, Obligation as OblKind};
use std::collections::BTreeSet;
use std::io::Write;
use std::process::{Command, Stdio};

fn is_legacy_ty(t: &Ty) -> bool {
    !t.array() && !matches!(t, Ty::Record(_) | Ty::Enum(_))
}

fn has_new_ops(x: &E) -> bool {
    matches!(
        x.0.as_str(),
        "index" | "forall_b" | "exists_b" | "@old" | "@length" | "field" | "match"
    ) || x.0.starts_with("record_new:")
        || x.0.starts_with("enum_new:")
        || x.1.iter().any(has_new_ops)
}

pub(super) fn is_legacy_module(module: &Module) -> bool {
    module.records.is_empty()
        && module.enums.is_empty()
        && module.procs.is_empty()
        && module.funs.iter().all(|f| {
            f.args.iter().all(|(_, t)| is_legacy_ty(t))
                && is_legacy_ty(&f.out)
                && f.decreases.is_none()
                && !has_new_ops(&f.p)
                && !has_new_ops(&f.q)
                && f.body.as_ref().is_none_or(|b| !has_new_ops(b))
        })
}

fn kind_compatible(actual: &Ty, expected: &Ty) -> bool {
    match (actual, expected) {
        (Ty::Bool, Ty::Bool) => true,
        (Ty::Int(..), Ty::Int(..)) => true,
        (Ty::Array(a), Ty::Array(b)) => kind_compatible(a, b),
        (Ty::Record(a), Ty::Record(b)) => a == b,
        (Ty::Enum(a), Ty::Enum(b)) => a == b,
        _ => false,
    }
}

fn int_ty() -> Ty {
    Ty::Int(None, None)
}

struct TypeCtx<'a> {
    funs: &'a Map<String, Fun>,
    records: &'a Map<String, RecordDecl>,
    enums: &'a Map<String, EnumDecl>,
}

fn check_expr(
    x: &E,
    env: &Map<String, Ty>,
    ctx: &TypeCtx,
    bound: &Map<String, Ty>,
    allow_old: bool,
    allow_unbounded: bool,
) -> R<Ty> {
    budget::tick()?;
    let op = x.0.as_str();
    if x.1.is_empty() && !op.starts_with("record_new:") && !op.starts_with("enum_new:") {
        if matches!(op, "true" | "false") {
            return Ok(Ty::Bool);
        }
        if op.parse::<N>().is_ok() {
            return Ok(int_ty());
        }
        if let Some(t) = bound.get(op) {
            return Ok(t.clone());
        }
        if let Some(t) = env.get(op) {
            return Ok(t.clone());
        }
        return Err(format!("unknown name {op}").into());
    }
    let arg =
        |i: usize| -> R<Ty> { check_expr(&x.1[i], env, ctx, bound, allow_old, allow_unbounded) };
    match op {
        "neg" => {
            if kind_compatible(&arg(0)?, &int_ty()) {
                Ok(int_ty())
            } else {
                Err("neg expects Integer".into())
            }
        }
        "not" => {
            if arg(0)? == Ty::Bool {
                Ok(Ty::Bool)
            } else {
                Err("not expects Bool".into())
            }
        }
        "+" | "-" | "*" | "/" | "%" => {
            if kind_compatible(&arg(0)?, &int_ty()) && kind_compatible(&arg(1)?, &int_ty()) {
                Ok(int_ty())
            } else {
                Err("arithmetic expects Integer".into())
            }
        }
        "and" | "or" => {
            if arg(0)? == Ty::Bool && arg(1)? == Ty::Bool {
                Ok(Ty::Bool)
            } else {
                Err("logical operator expects Bool".into())
            }
        }
        "==" | "!=" => {
            let a = arg(0)?;
            let b = arg(1)?;
            if kind_compatible(&a, &b) && !a.array() && !matches!(a, Ty::Record(_) | Ty::Enum(_)) {
                Ok(Ty::Bool)
            } else {
                Err("equality expects matching scalar types".into())
            }
        }
        "<" | "<=" | ">" | ">=" => {
            if kind_compatible(&arg(0)?, &int_ty()) && kind_compatible(&arg(1)?, &int_ty()) {
                Ok(Ty::Bool)
            } else {
                Err("comparison expects Integer".into())
            }
        }
        "if" => {
            if arg(0)? != Ty::Bool {
                return Err("if condition must be Bool".into());
            }
            let a = arg(1)?;
            let b = arg(2)?;
            if a == Ty::Bool && b == Ty::Bool {
                Ok(Ty::Bool)
            } else if kind_compatible(&a, &int_ty()) && kind_compatible(&b, &int_ty()) {
                Ok(int_ty())
            } else if matches!(a, Ty::Record(_) | Ty::Enum(_)) && a == b {
                Ok(a)
            } else {
                Err("if branches must have matching types".into())
            }
        }
        "index" => {
            if x.1.len() != 2 {
                return Err("index expects array and index".into());
            }
            let a = arg(0)?;
            let i = arg(1)?;
            let Ty::Array(elem) = a else {
                return Err("indexing expects an array".into());
            };
            if !kind_compatible(&i, &int_ty()) {
                return Err("array index must be Integer".into());
            }
            Ok(*elem)
        }
        "forall_b" | "exists_b" => {
            if x.1.len() != 4 || !x.1[0].1.is_empty() {
                return Err("malformed bounded quantifier".into());
            }
            let var = x.1[0].0.clone();
            if env.contains_key(&var) || bound.contains_key(&var) {
                return Err(format!("duplicate quantifier variable {var}").into());
            }
            if !kind_compatible(&arg(1)?, &int_ty()) || !kind_compatible(&arg(2)?, &int_ty()) {
                return Err("quantifier bounds must be Integer".into());
            }
            let mut b = bound.clone();
            b.insert(var, int_ty());
            if check_expr(&x.1[3], env, ctx, &b, allow_old, allow_unbounded)? != Ty::Bool {
                return Err("quantifier body must be Bool".into());
            }
            Ok(Ty::Bool)
        }
        "forall_u" | "exists_u" => {
            if !allow_unbounded {
                return Err("unbounded quantifiers are only allowed in specifications".into());
            }
            if x.1.len() != 2 || !x.1[0].1.is_empty() {
                return Err("malformed unbounded quantifier".into());
            }
            let var = x.1[0].0.clone();
            if env.contains_key(&var) || bound.contains_key(&var) {
                return Err(format!("duplicate quantifier variable {var}").into());
            }
            let mut b = bound.clone();
            b.insert(var, int_ty());
            if check_expr(&x.1[1], env, ctx, &b, allow_old, true)? != Ty::Bool {
                return Err("quantifier body must be Bool".into());
            }
            Ok(Ty::Bool)
        }
        "@old" => {
            if !allow_old {
                return Err("old is only allowed in ensure".into());
            }
            if x.1.len() != 1 {
                return Err("old expects one argument".into());
            }
            check_expr(&x.1[0], env, ctx, bound, false, allow_unbounded)
        }
        "@length" => {
            if x.1.len() != 1 {
                return Err("length expects one argument".into());
            }
            if !arg(0)?.array() {
                return Err("length expects an array".into());
            }
            Ok(int_ty())
        }
        "field" => {
            if x.1.len() != 2 || !x.1[1].1.is_empty() {
                return Err("malformed field access".into());
            }
            let base = arg(0)?;
            let Ty::Record(name) = base else {
                return Err("field access expects a record".into());
            };
            let rec = ctx
                .records
                .get(&name)
                .ok_or_else(|| format!("unknown record {name}"))?;
            let field = &x.1[1].0;
            let (_, ty) = rec
                .fields
                .iter()
                .find(|(n, _)| n == field)
                .ok_or_else(|| format!("unknown field {field} in {name}"))?;
            Ok(ty.clone())
        }
        _ if op.starts_with("record_new:") => {
            let name = &op["record_new:".len()..];
            let rec = ctx
                .records
                .get(name)
                .ok_or_else(|| format!("unknown record {name}"))?;
            if !x.1.len().is_multiple_of(2) {
                return Err("malformed record constructor".into());
            }
            let mut seen = BTreeSet::new();
            for pair in x.1.chunks(2) {
                if !pair[0].1.is_empty() {
                    return Err("record field name expected".into());
                }
                let field = &pair[0].0;
                let (_, fty) = rec
                    .fields
                    .iter()
                    .find(|(n, _)| n == field)
                    .ok_or_else(|| format!("unknown field {field} in {name}"))?;
                if !seen.insert(field.clone()) {
                    return Err(format!("duplicate field {field} in {name}").into());
                }
                let actual = check_expr(&pair[1], env, ctx, bound, allow_old, allow_unbounded)?;
                if !kind_compatible(&actual, fty) {
                    return Err(format!("type mismatch for field {field} in {name}").into());
                }
            }
            if seen.len() != rec.fields.len() {
                return Err(format!("missing fields in constructor {name}").into());
            }
            Ok(Ty::Record(name.into()))
        }
        _ if op.starts_with("enum_new:") => {
            let rest = &op["enum_new:".len()..];
            let (name, variant) = rest.split_once(':').ok_or("malformed enum constructor")?;
            let decl = ctx
                .enums
                .get(name)
                .ok_or_else(|| format!("unknown enum {name}"))?;
            let (_, payload) = decl
                .variants
                .iter()
                .find(|(v, _)| v == variant)
                .ok_or_else(|| format!("unknown variant {variant} in {name}"))?;
            if x.1.len() != payload.len() {
                return Err(format!("wrong payload arity for {name}::{variant}").into());
            }
            for (argument, expected) in x.1.iter().zip(payload) {
                let actual = check_expr(argument, env, ctx, bound, allow_old, allow_unbounded)?;
                if !kind_compatible(&actual, expected) {
                    return Err(format!("type mismatch in {name}::{variant}").into());
                }
            }
            Ok(Ty::Enum(name.into()))
        }
        "match" => {
            if x.1.len() < 2 {
                return Err("match expects a scrutinee and arms".into());
            }
            let scrut_ty = arg(0)?;
            let Ty::Enum(enum_name) = scrut_ty else {
                return Err("match expects an enum value".into());
            };
            let decl = ctx
                .enums
                .get(&enum_name)
                .ok_or_else(|| format!("unknown enum {enum_name}"))?;
            let mut covered = BTreeSet::new();
            let mut result_ty: Option<Ty> = None;
            for arm in &x.1[1..] {
                let rest = arm.0.strip_prefix("arm:").ok_or("malformed match arm")?;
                let (variant, pats_text) = rest.split_once(':').ok_or("malformed match arm")?;
                if !covered.insert(variant.to_string()) {
                    return Err(format!("duplicate match arm {variant}").into());
                }
                let (_, payload) = decl
                    .variants
                    .iter()
                    .find(|(v, _)| v == variant)
                    .ok_or_else(|| format!("variant {variant} does not belong to {enum_name}"))?;
                let pats: Vec<&str> = if pats_text.is_empty() {
                    vec![]
                } else {
                    pats_text.split(',').collect()
                };
                if pats.len() != payload.len() || arm.1.len() != 1 {
                    return Err(format!("wrong pattern arity for {variant}").into());
                }
                let mut b = bound.clone();
                for (pat, pty) in pats.iter().zip(payload) {
                    if pat.is_empty() || env.contains_key(*pat) || b.contains_key(*pat) {
                        return Err(format!("invalid pattern variable {pat}").into());
                    }
                    b.insert((*pat).into(), pty.clone());
                }
                let body_ty = check_expr(&arm.1[0], env, ctx, &b, allow_old, allow_unbounded)?;
                result_ty = match result_ty {
                    None => Some(body_ty),
                    Some(prev) => {
                        if prev == Ty::Bool && body_ty == Ty::Bool {
                            Some(Ty::Bool)
                        } else if kind_compatible(&prev, &int_ty())
                            && kind_compatible(&body_ty, &int_ty())
                        {
                            Some(int_ty())
                        } else if prev == body_ty {
                            Some(prev)
                        } else {
                            return Err("match arms have different types".into());
                        }
                    }
                };
            }
            if covered.len() != decl.variants.len() {
                return Err(format!("match on {enum_name} is not exhaustive").into());
            }
            Ok(result_ty.ok_or("empty match")?)
        }
        _ if op.starts_with('@') => {
            let name = &op[1..];
            let f = ctx
                .funs
                .get(name)
                .ok_or_else(|| format!("unknown function {name}"))?;
            if x.1.len() != f.args.len() {
                return Err(format!("wrong arity for {name}").into());
            }
            for ((_, param), argument) in f.args.iter().zip(&x.1) {
                let actual = check_expr(argument, env, ctx, bound, allow_old, allow_unbounded)?;
                if !kind_compatible(&actual, param) {
                    return Err(format!("type error in call to {name}").into());
                }
                if param.array() && (!argument.1.is_empty() || argument.0.starts_with('@')) {
                    return Err(
                        format!("array argument in call to {name} must be a variable").into(),
                    );
                }
            }
            Ok(f.out.clone())
        }
        _ => Err(format!("unsupported expression {op}").into()),
    }
}

fn collect_array_names(x: &E, env: &Map<String, Ty>, out: &mut BTreeSet<String>) {
    if x.1.is_empty() {
        if env.get(&x.0).is_some_and(Ty::array) {
            out.insert(x.0.clone());
        }
        return;
    }
    for a in &x.1 {
        collect_array_names(a, env, out);
    }
}

#[allow(clippy::too_many_arguments)]
fn check_stmts(
    stmts: &[Stmt],
    vars: &mut Map<String, (Ty, bool)>,
    param_arrays: &[String],
    modifies: &[String],
    ctx: &TypeCtx,
    procs: &Map<String, Proc>,
    used_arrays: &mut BTreeSet<String>,
    out: Option<&Ty>,
    loop_depth: usize,
) -> R<()> {
    let env_of = |vars: &Map<String, (Ty, bool)>| -> Map<String, Ty> {
        vars.iter()
            .map(|(k, (t, _))| (k.clone(), t.clone()))
            .collect()
    };
    for stmt in stmts {
        budget::tick()?;
        match stmt {
            Stmt::Let {
                name,
                ty,
                init,
                mutable,
            } => {
                if vars.contains_key(name) {
                    return Err(format!("duplicate local {name}").into());
                }
                let env = env_of(vars);
                let actual = check_expr(init, &env, ctx, &Map::new(), false, false)?;
                if !kind_compatible(&actual, ty) || actual.array() {
                    return Err(format!("type mismatch in initializer of {name}").into());
                }
                collect_array_names(init, &env, used_arrays);
                vars.insert(name.clone(), (ty.clone(), *mutable));
            }
            Stmt::Assign { name, value } => {
                let env = env_of(vars);
                let (target_ty, mutable) = vars
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown variable {name}"))?;
                if !mutable {
                    return Err(format!("cannot assign to immutable {name}").into());
                }
                let actual = check_expr(value, &env, ctx, &Map::new(), false, false)?;
                if !kind_compatible(&actual, &target_ty) || actual.array() {
                    return Err(format!("type mismatch in assignment to {name}").into());
                }
                collect_array_names(value, &env, used_arrays);
            }
            Stmt::IndexAssign {
                array,
                index,
                value,
            } => {
                let env = env_of(vars);
                let (arr_ty, _) = vars
                    .get(array)
                    .cloned()
                    .ok_or_else(|| format!("unknown array {array}"))?;
                let Ty::Array(elem) = arr_ty else {
                    return Err(format!("{array} is not an array").into());
                };
                if !param_arrays.iter().any(|p| p == array) || !modifies.iter().any(|m| m == array)
                {
                    return Err(format!("modifying array {array} requires modifies {array}").into());
                }
                let idx = check_expr(index, &env, ctx, &Map::new(), false, false)?;
                if !kind_compatible(&idx, &int_ty()) {
                    return Err("array index must be Integer".into());
                }
                let val = check_expr(value, &env, ctx, &Map::new(), false, false)?;
                if !kind_compatible(&val, &elem) {
                    return Err(format!("type mismatch storing into {array}").into());
                }
                collect_array_names(index, &env, used_arrays);
                collect_array_names(value, &env, used_arrays);
                used_arrays.insert(array.clone());
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let env = env_of(vars);
                if check_expr(cond, &env, ctx, &Map::new(), false, false)? != Ty::Bool {
                    return Err("if condition must be Bool".into());
                }
                collect_array_names(cond, &env, used_arrays);
                for body in [then_body, else_body] {
                    let mut inner = vars.clone();
                    check_stmts(
                        body,
                        &mut inner,
                        param_arrays,
                        modifies,
                        ctx,
                        procs,
                        used_arrays,
                        out,
                        loop_depth,
                    )?;
                }
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                let env = env_of(vars);
                if check_expr(cond, &env, ctx, &Map::new(), false, false)? != Ty::Bool {
                    return Err("while condition must be Bool".into());
                }
                collect_array_names(cond, &env, used_arrays);
                for inv in invariants {
                    if check_expr(inv, &env, ctx, &Map::new(), false, false)? != Ty::Bool {
                        return Err("loop invariant must be Bool".into());
                    }
                    collect_array_names(inv, &env, used_arrays);
                }
                for dec in decreases {
                    if !kind_compatible(
                        &check_expr(dec, &env, ctx, &Map::new(), false, false)?,
                        &int_ty(),
                    ) {
                        return Err("loop decreases must be Integer".into());
                    }
                    collect_array_names(dec, &env, used_arrays);
                }
                let mut inner = vars.clone();
                check_stmts(
                    body,
                    &mut inner,
                    param_arrays,
                    modifies,
                    ctx,
                    procs,
                    used_arrays,
                    out,
                    loop_depth + 1,
                )?;
            }
            Stmt::Assert(cond) => {
                let env = env_of(vars);
                if check_expr(cond, &env, ctx, &Map::new(), false, false)? != Ty::Bool {
                    return Err("assert condition must be Bool".into());
                }
                collect_array_names(cond, &env, used_arrays);
            }
            Stmt::Return(value) => {
                let env = env_of(vars);
                match (out, value) {
                    (Some(ty), Some(value)) => {
                        let actual = check_expr(value, &env, ctx, &Map::new(), false, false)?;
                        if !kind_compatible(&actual, ty) || actual.array() {
                            return Err("return type mismatch".into());
                        }
                        collect_array_names(value, &env, used_arrays);
                    }
                    (None, None) => {}
                    _ => return Err("return value does not match procedure result".into()),
                }
            }
            Stmt::Block(body) => {
                let mut inner = vars.clone();
                check_stmts(
                    body,
                    &mut inner,
                    param_arrays,
                    modifies,
                    ctx,
                    procs,
                    used_arrays,
                    out,
                    loop_depth,
                )?;
            }
            Stmt::Break | Stmt::Continue => {
                if loop_depth == 0 {
                    return Err("break/continue outside loop".into());
                }
            }
            Stmt::Call { proc, args, mode } => {
                let callee = procs
                    .get(proc)
                    .ok_or_else(|| format!("unknown procedure {proc}"))?;
                if args.len() != callee.args.len() {
                    return Err(format!("wrong arity in call to {proc}").into());
                }
                let env = env_of(vars);
                let mut array_args: Map<String, String> = Map::new();
                for ((formal, pty), arg) in callee.args.iter().zip(args) {
                    if pty.array() {
                        if !arg.1.is_empty() || arg.0.starts_with('@') {
                            return Err(format!(
                                "array argument for {formal} in call to {proc} must be a variable"
                            )
                            .into());
                        }
                        let actual = check_expr(arg, &env, ctx, &Map::new(), false, false)?;
                        if !kind_compatible(&actual, pty) {
                            return Err(format!("type error in call to {proc}").into());
                        }
                        if array_args.values().any(|v| v == &arg.0) {
                            return Err(format!(
                                "the same array is passed to multiple parameters in call to {proc}"
                            )
                            .into());
                        }
                        if callee.modifies.contains(formal) && !modifies.contains(&arg.0) {
                            return Err(format!(
                                "call to {proc} modifies array {}; add modifies {}",
                                arg.0, arg.0
                            )
                            .into());
                        }
                        used_arrays.insert(arg.0.clone());
                        array_args.insert(formal.clone(), arg.0.clone());
                    } else {
                        let actual = check_expr(arg, &env, ctx, &Map::new(), false, false)?;
                        if !kind_compatible(&actual, pty) || actual.array() {
                            return Err(format!("type error in call to {proc}").into());
                        }
                        collect_array_names(arg, &env, used_arrays);
                    }
                }
                match mode {
                    CallMode::Discard => {
                        if callee.out.is_some() {
                            return Err(format!("call to {proc} returns a value; bind it").into());
                        }
                    }
                    CallMode::Bind { name, ty, mutable } => {
                        let out_ty = callee
                            .out
                            .as_ref()
                            .ok_or_else(|| format!("procedure {proc} has no result"))?;
                        if !kind_compatible(out_ty, ty) || ty.array() {
                            return Err(format!("type mismatch binding result of {proc}").into());
                        }
                        if vars.contains_key(name) {
                            return Err(format!("duplicate local {name}").into());
                        }
                        vars.insert(name.clone(), (ty.clone(), *mutable));
                    }
                    CallMode::Assign { name } => {
                        let out_ty = callee
                            .out
                            .as_ref()
                            .ok_or_else(|| format!("procedure {proc} has no result"))?;
                        let (target_ty, mutable) = vars
                            .get(name)
                            .cloned()
                            .ok_or_else(|| format!("unknown variable {name}"))?;
                        if !mutable {
                            return Err(format!("cannot assign to immutable {name}").into());
                        }
                        if !kind_compatible(out_ty, &target_ty) || target_ty.array() {
                            return Err(format!("type mismatch assigning result of {proc}").into());
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn typecheck_module(module: &Module) -> R<()> {
    let funs: Map<String, Fun> = module
        .funs
        .iter()
        .map(|f| (f.name.clone(), f.clone()))
        .collect();
    let procs: Map<String, Proc> = module
        .procs
        .iter()
        .map(|p| (p.name.clone(), p.clone()))
        .collect();
    let records: Map<String, RecordDecl> = module
        .records
        .iter()
        .map(|r| (r.name.clone(), r.clone()))
        .collect();
    let enums: Map<String, EnumDecl> = module
        .enums
        .iter()
        .map(|e| (e.name.clone(), e.clone()))
        .collect();
    let mut field_names = BTreeSet::new();
    for rec in &module.records {
        if rec.fields.is_empty() {
            return Err(format!("{}: record must have at least one field", rec.name).into());
        }
        for (fname, fty) in &rec.fields {
            if !field_names.insert(fname.clone()) {
                return Err(format!("duplicate field name {fname} across records").into());
            }
            if !matches!(fty, Ty::Int(..)) {
                return Err(
                    format!("{}: field {fname} must be Integer in this slice", rec.name).into(),
                );
            }
        }
    }
    let mut variant_names = BTreeSet::new();
    for decl in &module.enums {
        if decl.variants.is_empty() {
            return Err(format!("{}: enum must have at least one variant", decl.name).into());
        }
        for (vname, payload) in &decl.variants {
            if !variant_names.insert(vname.clone()) {
                return Err(format!("duplicate variant name {vname} across enums").into());
            }
            for pty in payload {
                if !matches!(pty, Ty::Int(..)) {
                    return Err(format!(
                        "{}: payload of {vname} must be Integer in this slice",
                        decl.name
                    )
                    .into());
                }
            }
        }
    }
    let ctx = TypeCtx {
        funs: &funs,
        records: &records,
        enums: &enums,
    };
    for rec in &module.records {
        let env: Map<String, Ty> = rec.fields.iter().cloned().collect();
        for inv in &rec.invariants {
            if check_expr(inv, &env, &ctx, &Map::new(), false, true)? != Ty::Bool {
                return Err(format!("{}: record invariant must be Bool", rec.name).into());
            }
        }
    }
    for f in &module.funs {
        if f.entry
            && (matches!(f.out, Ty::Record(_) | Ty::Enum(_))
                || f.args
                    .iter()
                    .any(|(_, t)| matches!(t, Ty::Record(_) | Ty::Enum(_))))
        {
            return Err(format!(
                "{}: record/enum entry parameters and results are not supported in this slice",
                f.name
            )
            .into());
        }
        let env: Map<String, Ty> = f.args.iter().cloned().collect();
        if check_expr(&f.p, &env, &ctx, &Map::new(), false, false)? != Ty::Bool {
            return Err(format!("{}: require must be Bool", f.name).into());
        }
        let mut qenv = env.clone();
        qenv.insert("result".into(), f.out.clone());
        if check_expr(&f.q, &qenv, &ctx, &Map::new(), false, true)? != Ty::Bool {
            return Err(format!("{}: ensure must be Bool", f.name).into());
        }
        let body = f
            .body
            .as_ref()
            .ok_or_else(|| format!("{}: explicit body required in stage 4", f.name))?;
        let actual = check_expr(body, &env, &ctx, &Map::new(), false, false)?;
        if !kind_compatible(&actual, &f.out) {
            return Err(format!("{}: body type mismatch", f.name).into());
        }
        if let Some(dec) = &f.decreases
            && !kind_compatible(
                &check_expr(dec, &env, &ctx, &Map::new(), false, false)?,
                &int_ty(),
            )
        {
            return Err(format!("{}: decreases must be Integer", f.name).into());
        }
    }
    for p in &module.procs {
        if p.entry
            && (matches!(p.out, Some(Ty::Record(_) | Ty::Enum(_)))
                || p.args
                    .iter()
                    .any(|(_, t)| matches!(t, Ty::Record(_) | Ty::Enum(_))))
        {
            return Err(format!(
                "{}: record/enum entry parameters and results are not supported in this slice",
                p.name
            )
            .into());
        }
        let env: Map<String, Ty> = p.args.iter().cloned().collect();
        let array_params: Vec<String> = p
            .args
            .iter()
            .filter(|(_, t)| t.array())
            .map(|(n, _)| n.clone())
            .collect();
        for name in p.reads.iter().chain(&p.modifies) {
            if !array_params.iter().any(|a| a == name) {
                return Err(format!("{}: {name} is not an array parameter", p.name).into());
            }
        }
        for name in &p.modifies {
            if !array_params.iter().any(|a| a == name) {
                return Err(format!("{}: modifies {name} is not an array", p.name).into());
            }
        }
        if let Some(t) = &p.out
            && t.array()
        {
            return Err(format!("{}: array results are not supported in stage 4", p.name).into());
        }
        if check_expr(&p.p, &env, &ctx, &Map::new(), false, false)? != Ty::Bool {
            return Err(format!("{}: require must be Bool", p.name).into());
        }
        let mut qenv = env.clone();
        if let Some(t) = &p.out {
            qenv.insert("result".into(), t.clone());
        }
        if check_expr(&p.q, &qenv, &ctx, &Map::new(), true, true)? != Ty::Bool {
            return Err(format!("{}: ensure must be Bool", p.name).into());
        }
        if let Some(dec) = &p.decreases
            && !kind_compatible(
                &check_expr(dec, &env, &ctx, &Map::new(), false, false)?,
                &int_ty(),
            )
        {
            return Err(format!("{}: decreases must be Integer", p.name).into());
        }
        let mut vars: Map<String, (Ty, bool)> = p
            .args
            .iter()
            .map(|(n, t)| (n.clone(), (t.clone(), false)))
            .collect();
        let mut used_arrays = BTreeSet::new();
        for c in [&p.p, &p.q] {
            collect_array_names(c, &env, &mut used_arrays);
            // Expressions may contain array names inside pure function calls;
            // those arguments are still collected by their leaf names.
        }
        if let Some(dec) = &p.decreases {
            collect_array_names(dec, &env, &mut used_arrays);
        }
        check_stmts(
            &p.body,
            &mut vars,
            &array_params,
            &p.modifies,
            &ctx,
            &procs,
            &mut used_arrays,
            p.out.as_ref(),
            0,
        )?;
        for name in used_arrays {
            if array_params.contains(&name)
                && !p.reads.contains(&name)
                && !p.modifies.contains(&name)
            {
                return Err(format!(
                    "{}: array {name} must be listed in reads or modifies",
                    p.name
                )
                .into());
            }
        }
    }
    // Self-recursion is allowed only with a decreases measure; mutual
    // recursion cycles are rejected in this slice.
    fn collect_calls(stmts: &[Stmt], out: &mut BTreeSet<String>) {
        for stmt in stmts {
            match stmt {
                Stmt::Call { proc, .. } => {
                    out.insert(proc.clone());
                }
                Stmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    collect_calls(then_body, out);
                    collect_calls(else_body, out);
                }
                Stmt::While { body, .. } | Stmt::Block(body) => collect_calls(body, out),
                _ => {}
            }
        }
    }
    fn collect_expr_calls(x: &E, out: &mut BTreeSet<String>) {
        if let Some(name) = x.0.strip_prefix('@')
            && !matches!(name, "old" | "length")
        {
            out.insert(name.to_string());
        }
        for a in &x.1 {
            collect_expr_calls(a, out);
        }
    }
    fn visit(
        name: &str,
        graph: &Map<String, BTreeSet<String>>,
        visiting: &mut BTreeSet<String>,
        done: &mut BTreeSet<String>,
    ) -> R<()> {
        if done.contains(name) {
            return Ok(());
        }
        if !visiting.insert(name.to_string()) {
            return Err(format!("recursive call cycle at {name}").into());
        }
        if let Some(callees) = graph.get(name) {
            for callee in callees {
                visit(callee, graph, visiting, done)?;
            }
        }
        visiting.remove(name);
        done.insert(name.to_string());
        Ok(())
    }
    let mut graph = Map::new();
    for p in &module.procs {
        let mut calls = BTreeSet::new();
        collect_calls(&p.body, &mut calls);
        if calls.contains(&p.name) && p.decreases.is_none() {
            return Err(format!("{}: recursive call requires decreases", p.name).into());
        }
        calls.remove(&p.name);
        graph.insert(p.name.clone(), calls);
    }
    let mut visiting = BTreeSet::new();
    let mut done = BTreeSet::new();
    for p in &module.procs {
        visit(&p.name, &graph, &mut visiting, &mut done)?;
    }
    let mut fun_graph = Map::new();
    for f in &module.funs {
        let mut calls = BTreeSet::new();
        collect_expr_calls(&f.p, &mut calls);
        collect_expr_calls(&f.q, &mut calls);
        if let Some(body) = &f.body {
            collect_expr_calls(body, &mut calls);
        }
        if calls.contains(&f.name) && f.decreases.is_none() {
            return Err(format!("{}: recursive call requires decreases", f.name).into());
        }
        calls.remove(&f.name);
        fun_graph.insert(f.name.clone(), calls);
    }
    let mut visiting = BTreeSet::new();
    let mut done = BTreeSet::new();
    for f in &module.funs {
        visit(&f.name, &fun_graph, &mut visiting, &mut done)?;
    }
    Ok(())
}

fn smt_int(n: &N) -> String {
    if *n < N::from(0) {
        format!("(- {})", -n)
    } else {
        n.to_string()
    }
}

fn and_s(a: String, b: String) -> String {
    if a == "true" {
        b
    } else if b == "true" {
        a
    } else {
        format!("(and {a} {b})")
    }
}

fn not_s(a: &str) -> String {
    if a == "true" {
        "false".into()
    } else if a == "false" {
        "true".into()
    } else if let Some(inner) = a.strip_prefix("(not ").and_then(|s| s.strip_suffix(')')) {
        inner.to_string()
    } else {
        format!("(not {a})")
    }
}

fn domain_smt(ty: &Ty, term: &str) -> String {
    match ty {
        Ty::Bool | Ty::Array(_) | Ty::Record(_) | Ty::Enum(_) => "true".into(),
        Ty::Int(l, h) => {
            let mut out = "true".to_string();
            if let Some(l) = l {
                out = and_s(out, format!("(>= {term} {})", smt_int(l)));
            }
            if let Some(h) = h {
                out = and_s(out, format!("(<= {term} {})", smt_int(h)));
            }
            out
        }
    }
}

fn sort_of(ty: &Ty) -> R<String> {
    match ty {
        Ty::Bool => Ok("Bool".into()),
        Ty::Int(..) => Ok("Int".into()),
        Ty::Record(name) => Ok(format!("R_{name}")),
        Ty::Enum(name) => Ok(format!("E_{name}")),
        Ty::Array(_) => Err("array has no scalar SMT sort".into()),
    }
}

fn array_sort(elem: &Ty) -> R<String> {
    Ok(format!("(Array Int {})", sort_of(elem)?))
}

#[derive(Clone)]
struct SVal {
    term: String,
    ty: Ty,
}

#[derive(Clone)]
struct ArrVal {
    len: String,
    elems: String,
    elem: Ty,
}

#[derive(Clone, Default)]
struct State {
    vars: Map<String, SVal>,
    arrays: Map<String, ArrVal>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Control {
    Normal,
    Break,
    Continue,
}

#[derive(Clone)]
struct Path {
    state: State,
    assume: Vec<String>,
    control: Control,
}

struct Check {
    label: String,
    assumptions: Vec<String>,
    goal: String,
}

#[derive(Default)]
struct SmtBuilder {
    datatypes: String,
    decls: Map<String, String>,
    obligations: Vec<Check>,
    fresh: usize,
}

impl SmtBuilder {
    fn declare(&mut self, name: &str, sort: &str) {
        self.decls
            .entry(name.to_string())
            .or_insert_with(|| sort.to_string());
    }
    fn fresh_const(&mut self, prefix: &str, sort: &str) -> String {
        self.fresh += 1;
        let name = format!("ax_{prefix}_{}", self.fresh);
        self.declare(&name, sort);
        name
    }
    fn fresh_bound(&mut self, prefix: &str) -> String {
        self.fresh += 1;
        format!("ax_{prefix}_{}", self.fresh)
    }
    fn obligation(&mut self, label: impl Into<String>, assumptions: &[String], goal: String) {
        if goal == "true" {
            return;
        }
        self.obligations.push(Check {
            label: label.into(),
            assumptions: assumptions
                .iter()
                .filter(|a| a.as_str() != "true")
                .cloned()
                .collect(),
            goal,
        });
    }
}

struct Vc<'a> {
    funs: &'a Map<String, Fun>,
    procs: &'a Map<String, Proc>,
    records: &'a Map<String, RecordDecl>,
    enums: &'a Map<String, EnumDecl>,
    smt: SmtBuilder,
    current_fun: Option<String>,
    current_measure: Option<String>,
    rec_assumptions: Vec<String>,
    invariant_stack: Vec<String>,
}

impl Vc<'_> {
    fn record_invariants(
        &mut self,
        name: &str,
        decl: &RecordDecl,
        field_state: &State,
    ) -> R<(String, String)> {
        if self.invariant_stack.iter().any(|n| n == name) {
            return Err(format!("recursive record invariant {name}").into());
        }
        self.invariant_stack.push(name.to_string());
        let mut term = "true".to_string();
        let mut def = "true".to_string();
        for inv in &decl.invariants {
            let (t, d) = self.encode(inv, field_state, None, &Map::new(), None)?;
            term = and_s(term, t);
            def = and_s(def, d);
        }
        self.invariant_stack.pop();
        Ok((term, def))
    }

    fn domain(&mut self, ty: &Ty, term: &str) -> R<String> {
        match ty {
            Ty::Bool | Ty::Array(_) => Ok("true".into()),
            Ty::Int(..) => Ok(domain_smt(ty, term)),
            Ty::Enum(name) => {
                let decl = self
                    .enums
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown enum {name}"))?;
                let mut out = "true".to_string();
                for (variant, payload) in &decl.variants {
                    let mut body = "true".to_string();
                    for (i, pty) in payload.iter().enumerate() {
                        let sel = format!("(s_{variant}_{i} {term})");
                        let dom = domain_smt(pty, &sel);
                        body = and_s(body, dom);
                    }
                    if body != "true" {
                        let tester = format!("((_ is v_{variant}) {term})");
                        out = and_s(out, format!("(=> {tester} {body})"));
                    }
                }
                Ok(out)
            }
            Ty::Record(name) => {
                let decl = self
                    .records
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown record {name}"))?;
                let mut out = "true".to_string();
                let mut field_state = State::default();
                for (field, fty) in &decl.fields {
                    let sel = format!("(f_{field} {term})");
                    out = and_s(out, domain_smt(fty, &sel));
                    field_state.vars.insert(
                        field.clone(),
                        SVal {
                            term: sel,
                            ty: fty.clone(),
                        },
                    );
                }
                let (t, _d) = self.record_invariants(name, &decl, &field_state)?;
                out = and_s(out, t);
                Ok(out)
            }
        }
    }

    fn encode(
        &mut self,
        x: &E,
        state: &State,
        old: Option<&State>,
        bound: &Map<String, String>,
        result: Option<&SVal>,
    ) -> R<(String, String)> {
        budget::tick()?;
        let op = x.0.as_str();
        if x.1.is_empty() && !op.starts_with("record_new:") && !op.starts_with("enum_new:") {
            if matches!(op, "true" | "false") {
                return Ok((op.into(), "true".into()));
            }
            if let Ok(n) = op.parse::<N>() {
                return Ok((smt_int(&n), "true".into()));
            }
            if op == "result" {
                let r = result.ok_or("result is not available in this context")?;
                return Ok((r.term.clone(), "true".into()));
            }
            if let Some(q) = bound.get(op) {
                return Ok((q.clone(), "true".into()));
            }
            if let Some(v) = state.vars.get(op) {
                return Ok((v.term.clone(), "true".into()));
            }
            return Err(format!("unknown name {op}").into());
        }
        if op == "@old" {
            if x.1.len() != 1 {
                return Err("old expects one argument".into());
            }
            let old = old.ok_or("old is not available in this context")?;
            return self.encode(&x.1[0], old, None, bound, result);
        }
        if op == "@length" {
            if x.1.len() != 1 {
                return Err("length expects one argument".into());
            }
            let arr = self.array_val(&x.1[0], state, old, bound)?;
            return Ok((arr.len, "true".into()));
        }
        if let Some(name) = op.strip_prefix('@') {
            let f = self
                .funs
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unknown function {name}"))?;
            let mut valid = "true".to_string();
            let mut callee_state = State::default();
            for ((param, pty), argument) in f.args.iter().zip(&x.1) {
                if let Ty::Array(elem) = pty {
                    let arr = self.array_val(argument, state, old, bound)?;
                    let dom = array_elem_domain_formula(self, elem, &arr.len, &arr.elems);
                    if dom != "true" {
                        valid = and_s(valid, dom);
                    }
                    callee_state.arrays.insert(param.clone(), arr);
                } else {
                    let (term, def) = self.encode(argument, state, old, bound, result)?;
                    valid = and_s(valid, def);
                    let dom = self.domain(pty, &term)?;
                    if dom != "true" {
                        valid = and_s(valid, dom);
                    }
                    callee_state.vars.insert(
                        param.clone(),
                        SVal {
                            term,
                            ty: pty.clone(),
                        },
                    );
                }
            }
            let (pterm, pdef) = self.encode(&f.p, &callee_state, None, &Map::new(), None)?;
            valid = and_s(valid, pdef);
            if pterm != "true" {
                valid = and_s(valid, pterm);
            }
            if self.current_fun.as_deref() == Some(name) {
                if !bound.is_empty() {
                    return Err("recursive call inside quantifier is not supported".into());
                }
                let current_measure = self
                    .current_measure
                    .clone()
                    .ok_or("recursive call requires decreases")?;
                let dec = f
                    .decreases
                    .as_ref()
                    .ok_or("recursive call requires decreases")?;
                let (mterm, mdef) = self.encode(dec, &callee_state, None, &Map::new(), None)?;
                valid = and_s(valid, mdef);
                valid = and_s(valid, format!("(>= {mterm} 0)"));
                valid = and_s(valid, format!("(< {mterm} {current_measure})"));
                let sort = sort_of(&f.out)?;
                let fresh = self.smt.fresh_const("rec_res", &sort);
                let rv = SVal {
                    term: fresh.clone(),
                    ty: f.out.clone(),
                };
                let (qterm, qdef) =
                    self.encode(&f.q, &callee_state, None, &Map::new(), Some(&rv))?;
                let dom = self.domain(&f.out, &fresh)?;
                let consequent = and_s(and_s(dom, qdef), qterm);
                self.rec_assumptions
                    .push(format!("(=> {valid} {consequent})"));
                return Ok((fresh, valid));
            }
            let rhs =
                equality(&f).ok_or_else(|| format!("call {name} has no defining equality"))?;
            let (value, vdef) = self.encode(&rhs, &callee_state, None, &Map::new(), None)?;
            return Ok((value, and_s(valid, vdef)));
        }
        let enc = |vc: &mut Self, e: &E| -> R<(String, String)> {
            vc.encode(e, state, old, bound, result)
        };
        match op {
            "neg" => {
                let (a, da) = enc(self, &x.1[0])?;
                Ok((format!("(- {a})"), da))
            }
            "not" => {
                let (a, da) = enc(self, &x.1[0])?;
                Ok((format!("(not {a})"), da))
            }
            "index" => {
                if x.1.len() != 2 {
                    return Err("index expects two arguments".into());
                }
                let arr = self.array_val(&x.1[0], state, old, bound)?;
                let (idx, di) = enc(self, &x.1[1])?;
                let def = and_s(di, format!("(and (<= 0 {idx}) (< {idx} {}))", arr.len));
                Ok((format!("(select {} {idx})", arr.elems), def))
            }
            "forall_b" | "exists_b" => {
                if x.1.len() != 4 || !x.1[0].1.is_empty() {
                    return Err("malformed quantifier".into());
                }
                let var = x.1[0].0.clone();
                let (lo, dlo) = enc(self, &x.1[1])?;
                let (hi, dhi) = enc(self, &x.1[2])?;
                let smt_var = self.smt.fresh_bound("q");
                let mut b = bound.clone();
                b.insert(var, smt_var.clone());
                let (body, dbody) = self.encode(&x.1[3], state, old, &b, result)?;
                let range = format!("(and (<= {lo} {smt_var}) (<= {smt_var} {hi}))");
                let q = if op == "forall_b" {
                    format!("(forall (({smt_var} Int)) (=> {range} {body}))")
                } else {
                    format!("(exists (({smt_var} Int)) (and {range} {body}))")
                };
                let dq = format!("(forall (({smt_var} Int)) (=> {range} {dbody}))");
                Ok((q, and_s(and_s(dlo, dhi), dq)))
            }
            "forall_u" | "exists_u" => {
                if x.1.len() != 2 || !x.1[0].1.is_empty() {
                    return Err("malformed unbounded quantifier".into());
                }
                let var = x.1[0].0.clone();
                let smt_var = self.smt.fresh_bound("q");
                let mut b = bound.clone();
                b.insert(var, smt_var.clone());
                let (body, dbody) = self.encode(&x.1[1], state, old, &b, result)?;
                let q = if op == "forall_u" {
                    format!("(forall (({smt_var} Int)) {body})")
                } else {
                    format!("(exists (({smt_var} Int)) {body})")
                };
                let dq = format!("(forall (({smt_var} Int)) {dbody})");
                Ok((q, dq))
            }
            "if" => {
                let (c, dc) = enc(self, &x.1[0])?;
                let (a, da) = enc(self, &x.1[1])?;
                let (b, db) = enc(self, &x.1[2])?;
                Ok((
                    format!("(ite {c} {a} {b})"),
                    and_s(dc, format!("(ite {c} {da} {db})")),
                ))
            }
            "and" => {
                let (a, da) = enc(self, &x.1[0])?;
                let (b, db) = enc(self, &x.1[1])?;
                Ok((
                    format!("(and {a} {b})"),
                    and_s(da, format!("(=> {a} {db})")),
                ))
            }
            "or" => {
                let (a, da) = enc(self, &x.1[0])?;
                let (b, db) = enc(self, &x.1[1])?;
                Ok((
                    format!("(or {a} {b})"),
                    and_s(da, format!("(=> (not {a}) {db})")),
                ))
            }
            "+" | "-" | "*" | "<" | "<=" | ">" | ">=" | "==" | "!=" => {
                let (a, da) = enc(self, &x.1[0])?;
                let (b, db) = enc(self, &x.1[1])?;
                let s = match op {
                    "==" => "=",
                    "!=" => "distinct",
                    _ => op,
                };
                Ok((format!("({s} {a} {b})"), and_s(da, db)))
            }
            "/" | "%" => {
                let (a, da) = enc(self, &x.1[0])?;
                let (b, db) = enc(self, &x.1[1])?;
                let q = format!(
                    "(let ((q (div (abs {a}) (abs {b})))) (ite (= (< {a} 0) (< {b} 0)) q (- q)))"
                );
                let term = if op == "/" {
                    q.clone()
                } else {
                    format!("(- {a} (* {b} {q}))")
                };
                Ok((term, and_s(and_s(da, db), format!("(distinct {b} 0)"))))
            }
            "field" => {
                if x.1.len() != 2 || !x.1[1].1.is_empty() {
                    return Err("malformed field access".into());
                }
                let (base, def) = enc(self, &x.1[0])?;
                Ok((format!("(f_{} {base})", x.1[1].0), def))
            }
            _ if op.starts_with("record_new:") => {
                let name = &op["record_new:".len()..];
                let rec = self
                    .records
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown record {name}"))?;
                let mut values: Map<String, E> = Map::new();
                for pair in x.1.chunks(2) {
                    if pair.len() == 2 && pair[0].1.is_empty() {
                        values.insert(pair[0].0.clone(), pair[1].clone());
                    }
                }
                let mut field_terms = vec![];
                let mut def = "true".to_string();
                let mut field_state = State::default();
                for (field, fty) in &rec.fields {
                    let value = values
                        .get(field)
                        .ok_or_else(|| format!("missing field {field}"))?;
                    let (term, d) = self.encode(value, state, old, bound, result)?;
                    def = and_s(def, d);
                    let dom = domain_smt(fty, &term);
                    if dom != "true" {
                        def = and_s(def, dom);
                    }
                    field_state.vars.insert(
                        field.clone(),
                        SVal {
                            term: term.clone(),
                            ty: fty.clone(),
                        },
                    );
                    field_terms.push(term);
                }
                let (t, d) = self.record_invariants(&rec.name, &rec, &field_state)?;
                def = and_s(def, d);
                if t != "true" {
                    def = and_s(def, t);
                }
                Ok((format!("(mk_{name} {})", field_terms.join(" ")), def))
            }
            _ if op.starts_with("enum_new:") => {
                let rest = &op["enum_new:".len()..];
                let (name, variant) = rest.split_once(':').ok_or("malformed enum constructor")?;
                let decl = self
                    .enums
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown enum {name}"))?;
                let (_, payload) = decl
                    .variants
                    .iter()
                    .find(|(v, _)| v == variant)
                    .ok_or_else(|| format!("unknown variant {variant}"))?;
                let mut terms = vec![];
                let mut def = "true".to_string();
                for (argument, pty) in x.1.iter().zip(payload) {
                    let (t, d) = self.encode(argument, state, old, bound, result)?;
                    def = and_s(def, d);
                    let dom = domain_smt(pty, &t);
                    if dom != "true" {
                        def = and_s(def, dom);
                    }
                    terms.push(t);
                }
                let term = if terms.is_empty() {
                    format!("v_{variant}")
                } else {
                    format!("(v_{variant} {})", terms.join(" "))
                };
                Ok((term, def))
            }
            "match" => {
                if x.1.len() < 2 {
                    return Err("malformed match".into());
                }
                let (scrut, sdef) = enc(self, &x.1[0])?;
                let mut variants = vec![];
                let mut terms = vec![];
                let mut defs = vec![];
                for arm in &x.1[1..] {
                    let rest = arm.0.strip_prefix("arm:").ok_or("malformed match arm")?;
                    let (variant, pats_text) = rest.split_once(':').ok_or("malformed match arm")?;
                    let pats: Vec<&str> = if pats_text.is_empty() {
                        vec![]
                    } else {
                        pats_text.split(',').collect()
                    };
                    let mut b = bound.clone();
                    for (i, pat) in pats.iter().enumerate() {
                        b.insert((*pat).into(), format!("(s_{variant}_{i} {scrut})"));
                    }
                    let (t, d) = self.encode(&arm.1[0], state, old, &b, result)?;
                    variants.push(variant.to_string());
                    terms.push(t);
                    defs.push(d);
                }
                let mut acc_term = terms.last().cloned().ok_or("empty match")?;
                let mut acc_def = defs.last().cloned().ok_or("empty match")?;
                for i in (0..terms.len() - 1).rev() {
                    let tester = format!("((_ is v_{}) {scrut})", variants[i]);
                    acc_term = format!("(ite {tester} {} {acc_term})", terms[i]);
                    acc_def = format!("(ite {tester} {} {acc_def})", defs[i]);
                }
                Ok((acc_term, and_s(sdef, acc_def)))
            }
            _ => Err(format!("unsupported expression {op}").into()),
        }
    }

    fn array_val(
        &self,
        x: &E,
        state: &State,
        old: Option<&State>,
        bound: &Map<String, String>,
    ) -> R<ArrVal> {
        let _ = bound;
        if x.0 == "@old" && x.1.len() == 1 {
            let old = old.ok_or("old is not available in this context")?;
            return self.array_val(&x.1[0], old, None, bound);
        }
        if x.1.is_empty()
            && let Some(a) = state.arrays.get(&x.0)
        {
            return Ok(a.clone());
        }
        Err("array expression must be a variable".into())
    }
}

fn encode_to_smt(vc: &mut Vc, x: &E, state: &State, old: Option<&State>) -> R<(String, String)> {
    vc.encode(x, state, old, &Map::new(), None)
}

fn array_elem_domain_formula(vc: &mut Vc, elem: &Ty, len: &str, elems: &str) -> String {
    let q = vc.smt.fresh_bound("q");
    let dom = domain_smt(elem, &format!("(select {elems} {q})"));
    if dom == "true" {
        "true".into()
    } else {
        format!("(forall (({q} Int)) (=> (and (<= 0 {q}) (< {q} {len})) {dom}))")
    }
}

fn check_defined(vc: &mut Vc, ctx: &[String], def: String, label: &str) {
    if def != "true" {
        vc.smt.obligation(format!("{label}: definedness"), ctx, def);
    }
}

fn check_goal(vc: &mut Vc, ctx: &[String], goal: String, label: &str) {
    if goal != "true" {
        vc.smt.obligation(label.to_string(), ctx, goal);
    }
}

fn check_domain(vc: &mut Vc, ctx: &[String], ty: &Ty, term: &str, label: &str) -> R<()> {
    let goal = vc.domain(ty, term)?;
    check_goal(vc, ctx, goal, label);
    Ok(())
}

fn make_initial_state(vc: &mut Vc, args: &[(String, Ty)]) -> R<(State, Vec<String>)> {
    let mut state = State::default();
    let mut assumptions = vec![];
    for (name, ty) in args {
        match ty {
            Ty::Bool | Ty::Int(..) | Ty::Record(_) | Ty::Enum(_) => {
                let sort = sort_of(ty)?;
                let sym = vc.smt.fresh_const(&format!("s_{name}"), &sort);
                let dom = vc.domain(ty, &sym)?;
                if dom != "true" {
                    assumptions.push(dom);
                }
                state.vars.insert(
                    name.clone(),
                    SVal {
                        term: sym,
                        ty: ty.clone(),
                    },
                );
            }
            Ty::Array(elem) => {
                let len = vc.smt.fresh_const(&format!("l_{name}"), "Int");
                let elems = vc.smt.fresh_const(&format!("a_{name}"), &array_sort(elem)?);
                assumptions.push(format!("(>= {len} 0)"));
                state.arrays.insert(
                    name.clone(),
                    ArrVal {
                        len,
                        elems,
                        elem: (**elem).clone(),
                    },
                );
            }
        }
    }
    Ok((state, assumptions))
}

fn add_ctx(base: &[String], extra: &[String]) -> Vec<String> {
    let mut v = base.to_vec();
    v.extend(extra.iter().cloned());
    v
}

fn check_return(
    vc: &mut Vc,
    proc: &Proc,
    old: &State,
    base: &[String],
    path: &Path,
    value: Option<&E>,
) -> R<()> {
    let ctx = add_ctx(base, &path.assume);
    match (&proc.out, value) {
        (Some(ty), Some(expr)) => {
            let (term, def) = encode_to_smt(vc, expr, &path.state, None)?;
            check_defined(vc, &ctx, def.clone(), "return value");
            let ctx2 = add_ctx(&ctx, &[def]);
            check_domain(vc, &ctx2, ty, &term, "return result domain")?;
            let res = SVal {
                term,
                ty: ty.clone(),
            };
            let mut env = Map::new();
            for (k, v) in &path.state.vars {
                env.insert(k.clone(), v.term.clone());
            }
            let (q, qd) = vc.encode(&proc.q, &path.state, Some(old), &env, Some(&res))?;
            check_defined(vc, &ctx2, qd, "postcondition");
            check_goal(vc, &ctx2, q, "postcondition at return");
        }
        (None, None) => {
            let (q, qd) = vc.encode(&proc.q, &path.state, Some(old), &Map::new(), None)?;
            check_defined(vc, &ctx, qd.clone(), "postcondition");
            check_goal(vc, &add_ctx(&ctx, &[qd]), q, "postcondition at return");
        }
        _ => return Err(format!("{}: return does not match result type", proc.name).into()),
    }
    Ok(())
}

fn collect_modified(
    stmts: &[Stmt],
    state: &State,
    procs: &Map<String, Proc>,
    vars: &mut BTreeSet<String>,
    arrays: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Assign { name, .. } => {
                if state.vars.contains_key(name) {
                    vars.insert(name.clone());
                }
            }
            Stmt::IndexAssign { array, .. } => {
                if state.arrays.contains_key(array) {
                    arrays.insert(array.clone());
                }
            }
            Stmt::Call { proc, args, .. } => {
                if let Some(callee) = procs.get(proc) {
                    for (i, (formal, _)) in callee.args.iter().enumerate() {
                        if callee.modifies.contains(formal)
                            && let Some(arg) = args.get(i)
                            && arg.1.is_empty()
                            && state.arrays.contains_key(&arg.0)
                        {
                            arrays.insert(arg.0.clone());
                        }
                    }
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_modified(then_body, state, procs, vars, arrays);
                collect_modified(else_body, state, procs, vars, arrays);
            }
            Stmt::While { body, .. } | Stmt::Block(body) => {
                collect_modified(body, state, procs, vars, arrays);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn exec_call(
    vc: &mut Vc,
    caller: &Proc,
    base: &[String],
    path: &Path,
    callee: &Proc,
    args: &[E],
    mode: &CallMode,
) -> R<Path> {
    let ctx = add_ctx(base, &path.assume);
    let mut arg_terms = vec![];
    let mut arg_defs = vec![];
    for ((_, pty), arg) in callee.args.iter().zip(args) {
        if pty.array() {
            arg_terms.push(String::new());
        } else {
            let (term, def) = encode_to_smt(vc, arg, &path.state, None)?;
            check_defined(vc, &ctx, def.clone(), "call argument definedness");
            arg_terms.push(term);
            arg_defs.push(def);
        }
    }
    let ctx2 = add_ctx(&ctx, &arg_defs);
    let mut callee_pre = State::default();
    let mut array_map: Map<String, String> = Map::new();
    for (((formal, pty), arg), term) in callee.args.iter().zip(args).zip(&arg_terms) {
        if let Ty::Array(elem) = pty {
            let arr = path
                .state
                .arrays
                .get(&arg.0)
                .cloned()
                .ok_or_else(|| format!("unknown array argument {}", arg.0))?;
            let dom = array_elem_domain_formula(vc, elem, &arr.len, &arr.elems);
            if dom != "true" {
                check_goal(vc, &ctx2, dom, "call array element domain");
            }
            callee_pre.arrays.insert(formal.clone(), arr);
            array_map.insert(formal.clone(), arg.0.clone());
        } else {
            check_domain(vc, &ctx2, pty, term, "call argument domain")?;
            callee_pre.vars.insert(
                formal.clone(),
                SVal {
                    term: term.clone(),
                    ty: pty.clone(),
                },
            );
        }
    }
    let (pterm, pdef) = encode_to_smt(vc, &callee.p, &callee_pre, None)?;
    check_defined(vc, &ctx2, pdef.clone(), "callee precondition definedness");
    check_goal(vc, &add_ctx(&ctx2, &[pdef]), pterm, "callee precondition");
    if callee.name == caller.name {
        let dec = caller
            .decreases
            .as_ref()
            .ok_or("recursive call requires decreases")?;
        let (current_m, current_d) = encode_to_smt(vc, dec, &path.state, None)?;
        let (callee_m, callee_d) = encode_to_smt(vc, dec, &callee_pre, None)?;
        check_defined(
            vc,
            &ctx,
            current_d.clone(),
            "recursive decreases definedness",
        );
        check_defined(
            vc,
            &ctx2,
            callee_d.clone(),
            "recursive decreases definedness",
        );
        let ctx3 = add_ctx(&ctx2, &[current_d, callee_d]);
        check_goal(
            vc,
            &ctx3,
            format!("(>= {current_m} 0)"),
            "recursive decreases nonnegative",
        );
        check_goal(
            vc,
            &ctx3,
            format!("(>= {callee_m} 0)"),
            "recursive decreases nonnegative",
        );
        check_goal(
            vc,
            &ctx3,
            format!("(< {callee_m} {current_m})"),
            "recursive decreases strictly",
        );
    }
    let mut post_state = path.state.clone();
    for formal in &callee.modifies {
        if let Some(caller_arr) = array_map.get(formal) {
            let arr = post_state.arrays[caller_arr].clone();
            let sort = array_sort(&arr.elem)?;
            let fresh = vc.smt.fresh_const(&format!("call_{caller_arr}"), &sort);
            post_state.arrays.insert(
                caller_arr.clone(),
                ArrVal {
                    len: arr.len,
                    elems: fresh,
                    elem: arr.elem,
                },
            );
        }
    }
    let mut callee_post = State::default();
    let mut callee_old = State::default();
    for (((formal, pty), _), term) in callee.args.iter().zip(args).zip(&arg_terms) {
        if pty.array() {
            let caller_arr = &array_map[formal];
            callee_post
                .arrays
                .insert(formal.clone(), post_state.arrays[caller_arr].clone());
            callee_old
                .arrays
                .insert(formal.clone(), path.state.arrays[caller_arr].clone());
        } else {
            let value = SVal {
                term: term.clone(),
                ty: pty.clone(),
            };
            callee_post.vars.insert(formal.clone(), value.clone());
            callee_old.vars.insert(formal.clone(), value);
        }
    }
    let mut post_assume = path.assume.clone();
    let result_val = if let Some(out_ty) = &callee.out {
        let sort = sort_of(out_ty)?;
        let sym = vc.smt.fresh_const("call_res", &sort);
        let dom = vc.domain(out_ty, &sym)?;
        if dom != "true" {
            post_assume.push(dom);
        }
        let rv = SVal {
            term: sym,
            ty: out_ty.clone(),
        };
        let (qterm, _qdef) = vc.encode(
            &callee.q,
            &callee_post,
            Some(&callee_old),
            &Map::new(),
            Some(&rv),
        )?;
        if qterm != "true" {
            post_assume.push(qterm);
        }
        Some(rv)
    } else {
        let (qterm, _qdef) = vc.encode(
            &callee.q,
            &callee_post,
            Some(&callee_old),
            &Map::new(),
            None,
        )?;
        if qterm != "true" {
            post_assume.push(qterm);
        }
        None
    };
    let mut result_state = post_state;
    match mode {
        CallMode::Discard => {
            if callee.out.is_some() {
                return Err("call result must be used".into());
            }
        }
        CallMode::Bind { name, ty, .. } => {
            let rv = result_val.ok_or("procedure has no result")?;
            let post_ctx = add_ctx(base, &post_assume);
            check_domain(vc, &post_ctx, ty, &rv.term, "call result binding domain")?;
            result_state.vars.insert(
                name.clone(),
                SVal {
                    term: rv.term,
                    ty: ty.clone(),
                },
            );
        }
        CallMode::Assign { name } => {
            let rv = result_val.ok_or("procedure has no result")?;
            let target = result_state
                .vars
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unknown variable {name}"))?;
            let post_ctx = add_ctx(base, &post_assume);
            check_domain(
                vc,
                &post_ctx,
                &target.ty,
                &rv.term,
                "call result assignment domain",
            )?;
            result_state.vars.insert(
                name.clone(),
                SVal {
                    term: rv.term,
                    ty: target.ty,
                },
            );
        }
    }
    Ok(Path {
        state: result_state,
        assume: post_assume,
        control: Control::Normal,
    })
}

#[allow(clippy::too_many_arguments)]
fn exec_while(
    vc: &mut Vc,
    proc: &Proc,
    old: &State,
    base: &[String],
    path: &Path,
    cond: &E,
    invariants: &[E],
    decreases: &[E],
    body: &[Stmt],
) -> R<Vec<Path>> {
    let entry_ctx = add_ctx(base, &path.assume);
    // Establish invariants on entry.
    for inv in invariants {
        let (t, d) = encode_to_smt(vc, inv, &path.state, None)?;
        check_defined(vc, &entry_ctx, d, "loop invariant on entry");
        check_goal(vc, &entry_ctx, t, "loop invariant on entry");
    }
    // Build an arbitrary loop-head state.
    let mut mutated_vars = BTreeSet::new();
    let mut mutated_arrays = BTreeSet::new();
    collect_modified(
        body,
        &path.state,
        vc.procs,
        &mut mutated_vars,
        &mut mutated_arrays,
    );
    let mut loop_state = path.state.clone();
    for name in &mutated_vars {
        let sty = loop_state.vars[name].ty.clone();
        let sort = sort_of(&sty)?;
        let sym = vc.smt.fresh_const(&format!("loop_{name}"), &sort);
        loop_state
            .vars
            .insert(name.clone(), SVal { term: sym, ty: sty });
    }
    for name in &mutated_arrays {
        let arr = loop_state.arrays[name].clone();
        let sort = array_sort(&arr.elem)?;
        let sym = vc.smt.fresh_const(&format!("loop_{name}"), &sort);
        loop_state.arrays.insert(
            name.clone(),
            ArrVal {
                len: arr.len,
                elems: sym,
                elem: arr.elem,
            },
        );
    }
    let mut inv_loop_terms = vec![];
    let mut inv_loop_defs = vec![];
    for inv in invariants {
        let (t, d) = encode_to_smt(vc, inv, &loop_state, None)?;
        inv_loop_terms.push(t);
        inv_loop_defs.push(d);
    }
    let (cond_term, cond_def) = encode_to_smt(vc, cond, &loop_state, None)?;
    let mut head_assume = vec![];
    for d in &inv_loop_defs {
        if d != "true" {
            head_assume.push(d.clone());
        }
    }
    for t in &inv_loop_terms {
        if t != "true" {
            head_assume.push(t.clone());
        }
    }
    if cond_def != "true" {
        head_assume.push(cond_def.clone());
    }
    head_assume.push(cond_term.clone());
    let head_base = add_ctx(base, &head_assume);
    let mut dec_old_terms = vec![];
    for dec in decreases {
        let (t, d) = encode_to_smt(vc, dec, &loop_state, None)?;
        check_defined(vc, &head_base, d, "loop decreases defined");
        check_goal(
            vc,
            &head_base,
            format!("(>= {t} 0)"),
            "loop decreases nonnegative",
        );
        dec_old_terms.push(t);
    }
    // Prove the body preserves the invariants and decreases the measure.
    let body_start = vec![Path {
        state: loop_state.clone(),
        assume: vec![],
        control: Control::Normal,
    }];
    let surviving = exec_stmts(vc, proc, old, &head_base, body, body_start)?;
    let mut break_paths = vec![];
    for p in &surviving {
        let ctx = add_ctx(&head_base, &p.assume);
        let mut inv_terms = vec![];
        let mut inv_defs = vec![];
        for inv in invariants {
            let (t, d) = encode_to_smt(vc, inv, &p.state, None)?;
            check_defined(vc, &ctx, d.clone(), "loop invariant preservation");
            if d != "true" {
                inv_defs.push(d.clone());
            }
            check_goal(
                vc,
                &add_ctx(&ctx, &inv_defs),
                t.clone(),
                "loop invariant preservation",
            );
            inv_terms.push(t);
        }
        if p.control == Control::Break {
            let mut bp = p.clone();
            bp.control = Control::Normal;
            bp.assume.extend(inv_defs);
            bp.assume.extend(inv_terms);
            break_paths.push(bp);
            continue;
        }
        for (dec, old_term) in decreases.iter().zip(&dec_old_terms) {
            let (t, d) = encode_to_smt(vc, dec, &p.state, None)?;
            check_defined(vc, &ctx, d.clone(), "loop decreases defined");
            check_goal(
                vc,
                &add_ctx(&ctx, &[d]),
                format!("(< {t} {old_term})"),
                "loop decreases strictly",
            );
        }
    }
    // After the loop: arbitrary state satisfying invariants and not condition,
    // plus every path that left the loop via break.
    let mut post_assume = inv_loop_terms;
    post_assume.extend(inv_loop_defs);
    post_assume.push(not_s(&cond_term));
    let mut out = vec![Path {
        state: loop_state,
        assume: post_assume,
        control: Control::Normal,
    }];
    out.extend(break_paths);
    Ok(out)
}

fn exec_stmts(
    vc: &mut Vc,
    proc: &Proc,
    old: &State,
    base: &[String],
    stmts: &[Stmt],
    paths: Vec<Path>,
) -> R<Vec<Path>> {
    let mut paths = paths;
    for stmt in stmts {
        if paths.is_empty() {
            break;
        }
        let mut next = vec![];
        for path in paths {
            if path.control != Control::Normal {
                next.push(path);
                continue;
            }
            let ctx = add_ctx(base, &path.assume);
            match stmt {
                Stmt::Let { name, ty, init, .. } => {
                    let (term, def) = encode_to_smt(vc, init, &path.state, None)?;
                    check_defined(vc, &ctx, def.clone(), "local initializer");
                    let ctx2 = add_ctx(&ctx, &[def]);
                    check_domain(vc, &ctx2, ty, &term, "local initializer domain")?;
                    let dom = vc.domain(ty, &term)?;
                    let mut st = path.state.clone();
                    st.vars.insert(
                        name.clone(),
                        SVal {
                            term,
                            ty: ty.clone(),
                        },
                    );
                    let mut assume = path.assume;
                    if dom != "true" {
                        assume.push(dom);
                    }
                    next.push(Path {
                        state: st,
                        assume,
                        control: Control::Normal,
                    });
                }
                Stmt::Assign { name, value } => {
                    let target = path
                        .state
                        .vars
                        .get(name)
                        .cloned()
                        .ok_or_else(|| format!("unknown variable {name}"))?;
                    let (term, def) = encode_to_smt(vc, value, &path.state, None)?;
                    check_defined(vc, &ctx, def.clone(), "assignment definedness");
                    let ctx2 = add_ctx(&ctx, &[def]);
                    check_domain(vc, &ctx2, &target.ty, &term, "assignment domain")?;
                    let dom = vc.domain(&target.ty, &term)?;
                    let mut st = path.state.clone();
                    st.vars.insert(
                        name.clone(),
                        SVal {
                            term,
                            ty: target.ty,
                        },
                    );
                    let mut assume = path.assume;
                    if dom != "true" {
                        assume.push(dom);
                    }
                    next.push(Path {
                        state: st,
                        assume,
                        control: Control::Normal,
                    });
                }
                Stmt::IndexAssign {
                    array,
                    index,
                    value,
                } => {
                    let arr = path
                        .state
                        .arrays
                        .get(array)
                        .cloned()
                        .ok_or_else(|| format!("unknown array {array}"))?;
                    let (idx, di) = encode_to_smt(vc, index, &path.state, None)?;
                    let (val, dv) = encode_to_smt(vc, value, &path.state, None)?;
                    check_defined(vc, &ctx, di.clone(), "array index definedness");
                    check_defined(vc, &ctx, dv.clone(), "array value definedness");
                    let ctx2 = add_ctx(&ctx, &[di, dv]);
                    check_goal(
                        vc,
                        &ctx2,
                        format!("(and (<= 0 {idx}) (< {idx} {}))", arr.len),
                        "array index bounds",
                    );
                    check_domain(vc, &ctx2, &arr.elem, &val, "array element domain")?;
                    let mut st = path.state.clone();
                    let new_elems = format!("(store {} {idx} {val})", arr.elems);
                    st.arrays.insert(
                        array.clone(),
                        ArrVal {
                            len: arr.len,
                            elems: new_elems,
                            elem: arr.elem,
                        },
                    );
                    next.push(Path {
                        state: st,
                        assume: path.assume,
                        control: Control::Normal,
                    });
                }
                Stmt::Assert(cond) => {
                    let (t, d) = encode_to_smt(vc, cond, &path.state, None)?;
                    check_defined(vc, &ctx, d.clone(), "assert definedness");
                    let ctx2 = add_ctx(&ctx, &[d]);
                    check_goal(vc, &ctx2, t.clone(), "assertion");
                    let mut assume = path.assume;
                    assume.push(t);
                    next.push(Path {
                        state: path.state,
                        assume,
                        control: Control::Normal,
                    });
                }
                Stmt::Return(value) => {
                    check_return(vc, proc, old, base, &path, value.as_ref())?;
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let (ct, cd) = encode_to_smt(vc, cond, &path.state, None)?;
                    check_defined(vc, &ctx, cd.clone(), "if condition definedness");
                    let cond_ctx = add_ctx(&ctx, &[cd]);
                    let mut then_ctx = cond_ctx.clone();
                    then_ctx.push(ct.clone());
                    let mut then_path = Path {
                        state: path.state.clone(),
                        assume: path.assume.clone(),
                        control: Control::Normal,
                    };
                    then_path.assume.push(ct.clone());
                    let then_out = exec_stmts(vc, proc, old, base, then_body, vec![then_path])?;
                    let nc = not_s(&ct);
                    let mut else_path = Path {
                        state: path.state,
                        assume: path.assume,
                        control: Control::Normal,
                    };
                    else_path.assume.push(nc);
                    let else_out = exec_stmts(vc, proc, old, base, else_body, vec![else_path])?;
                    next.extend(then_out);
                    next.extend(else_out);
                }
                Stmt::While {
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    let out = exec_while(
                        vc, proc, old, base, &path, cond, invariants, decreases, body,
                    )?;
                    next.extend(out);
                }
                Stmt::Block(body) => {
                    let out = exec_stmts(vc, proc, old, base, body, vec![path])?;
                    next.extend(out);
                }
                Stmt::Call {
                    proc: callee_name,
                    args,
                    mode,
                } => {
                    let callee = vc
                        .procs
                        .get(callee_name)
                        .cloned()
                        .ok_or_else(|| format!("unknown procedure {callee_name}"))?;
                    let out = exec_call(vc, proc, base, &path, &callee, args, mode)?;
                    next.push(out);
                }
                Stmt::Break => {
                    let mut p = path;
                    p.control = Control::Break;
                    next.push(p);
                }
                Stmt::Continue => {
                    let mut p = path;
                    p.control = Control::Continue;
                    next.push(p);
                }
            }
        }
        paths = next;
        if paths.iter().all(|p| p.control != Control::Normal) {
            break;
        }
    }
    Ok(paths)
}

fn verify_pure_function(vc: &mut Vc, f: &Fun) -> R<()> {
    let (state, domains) = make_initial_state(vc, &f.args)?;
    let (p, pd) = encode_to_smt(vc, &f.p, &state, None)?;
    check_defined(vc, &domains, pd.clone(), "precondition");
    let mut base = domains;
    if p != "true" {
        base.push(p);
    }
    if pd != "true" {
        base.push(pd);
    }
    if let Some(dec) = &f.decreases {
        let (dt, dd) = encode_to_smt(vc, dec, &state, None)?;
        check_defined(vc, &base, dd.clone(), "decreases definedness");
        let ctx = add_ctx(&base, &[dd]);
        check_goal(vc, &ctx, format!("(>= {dt} 0)"), "decreases nonnegative");
        base = ctx;
        base.push(format!("(>= {dt} 0)"));
        vc.current_fun = Some(f.name.clone());
        vc.current_measure = Some(dt);
    }
    let body = f
        .body
        .as_ref()
        .ok_or_else(|| format!("{}: explicit body required", f.name))?;
    let (bt, bd) = encode_to_smt(vc, body, &state, None)?;
    check_defined(vc, &base, bd.clone(), "body definedness");
    let mut base2 = add_ctx(&base, &[bd]);
    base2.extend(vc.rec_assumptions.clone());
    check_domain(vc, &base2, &f.out, &bt, "body result domain")?;
    let result = SVal {
        term: bt,
        ty: f.out.clone(),
    };
    let mut env = Map::new();
    for (k, v) in &state.vars {
        env.insert(k.clone(), v.term.clone());
    }
    let (q, qd) = vc.encode(&f.q, &state, None, &env, Some(&result))?;
    check_defined(vc, &base2, qd.clone(), "postcondition");
    check_goal(vc, &add_ctx(&base2, &[qd]), q, "postcondition");
    // Postcondition must be defined for every accepted result, and the
    // contract must determine the result uniquely.
    if !f.out.array() && f.q != leaf("true") {
        let sort = sort_of(&f.out)?;
        let generic = vc.smt.fresh_const("res", &sort);
        let mut assumptions = base.clone();
        let dom = vc.domain(&f.out, &generic)?;
        if dom != "true" {
            assumptions.push(dom.clone());
        }
        let generic_val = SVal {
            term: generic,
            ty: f.out.clone(),
        };
        let (_qt, qd) = vc.encode(&f.q, &state, None, &env, Some(&generic_val))?;
        check_defined(vc, &assumptions, qd, "postcondition definedness");
        let r1 = vc.smt.fresh_const("r1", &sort);
        let r2 = vc.smt.fresh_const("r2", &sort);
        let mut unique = base.clone();
        for r in [&r1, &r2] {
            let d = vc.domain(&f.out, r)?;
            if d != "true" {
                unique.push(d);
            }
        }
        for r in [r1.clone(), r2.clone()] {
            let value = SVal {
                term: r,
                ty: f.out.clone(),
            };
            let (q, _) = vc.encode(&f.q, &state, None, &env, Some(&value))?;
            if q != "true" {
                unique.push(q);
            }
        }
        check_goal(
            vc,
            &unique,
            format!("(= {r1} {r2})"),
            "postcondition uniqueness",
        );
    }
    Ok(())
}

fn verify_proc(vc: &mut Vc, proc: &Proc) -> R<()> {
    let (state, domains) = make_initial_state(vc, &proc.args)?;
    let (p, pd) = encode_to_smt(vc, &proc.p, &state, None)?;
    check_defined(vc, &domains, pd.clone(), "precondition");
    let mut base = domains;
    if p != "true" {
        base.push(p);
    }
    if pd != "true" {
        base.push(pd);
    }
    if let Some(dec) = &proc.decreases {
        let (dt, dd) = encode_to_smt(vc, dec, &state, None)?;
        check_defined(vc, &base, dd.clone(), "decreases definedness");
        let ctx = add_ctx(&base, &[dd]);
        check_goal(vc, &ctx, format!("(>= {dt} 0)"), "decreases nonnegative");
        base = ctx;
    }
    // Postcondition definedness for every accepted result.
    let mut env = Map::new();
    for (k, v) in &state.vars {
        env.insert(k.clone(), v.term.clone());
    }
    if let Some(out) = &proc.out {
        let mut assumptions = base.clone();
        let generic = vc.smt.fresh_const("res", &sort_of(out)?);
        let dom = vc.domain(out, &generic)?;
        if dom != "true" {
            assumptions.push(dom);
        }
        let generic_val = SVal {
            term: generic,
            ty: out.clone(),
        };
        let (_qt, qd) = vc.encode(&proc.q, &state, Some(&state), &env, Some(&generic_val))?;
        check_defined(vc, &assumptions, qd, "postcondition definedness");
    } else {
        let (_qt, qd) = vc.encode(&proc.q, &state, Some(&state), &env, None)?;
        check_defined(vc, &base, qd, "postcondition definedness");
    }
    let old = state.clone();
    let start = vec![Path {
        state,
        assume: vec![],
        control: Control::Normal,
    }];
    let remaining = exec_stmts(vc, proc, &old, &base, &proc.body, start)?;
    if proc.out.is_some() {
        if !remaining.is_empty() {
            return Err(format!("{}: procedure may finish without return", proc.name).into());
        }
    } else {
        for path in &remaining {
            let ctx = add_ctx(&base, &path.assume);
            let (q, qd) = vc.encode(&proc.q, &path.state, Some(&old), &Map::new(), None)?;
            check_defined(vc, &ctx, qd.clone(), "postcondition");
            check_goal(vc, &add_ctx(&ctx, &[qd]), q, "postcondition");
        }
    }
    Ok(())
}

fn run_solver(smt: &SmtBuilder, z3: &str) -> R<()> {
    let mut declarations = String::new();
    for (name, sort) in &smt.decls {
        declarations += &format!("(declare-const {name} {sort})\n");
    }
    for ob in &smt.obligations {
        budget::tick()?;
        let ms = budget::remaining_ms()?.clamp(100, 5000);
        let secs = ms.div_ceil(1000).max(1);
        let mut script = format!(
            "(set-option :timeout {ms})\n(set-option :memory_max_size {})\n{}{declarations}",
            budget::memory_mb(),
            smt.datatypes
        );
        script += &format!("; obligation: {}\n", ob.label);
        for a in &ob.assumptions {
            script += &format!("(assert {a})\n");
        }
        script += &format!("(assert (not {}))\n(check-sat)\n", ob.goal);
        budget::text(script.len())?;
        let mut child = Command::new(z3)
            .args(["-in", "-smt2", &format!("-T:{secs}")])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| {
                Diagnostic::new(Kind::NotApplicable, format!("solver unavailable: {e}"))
            })?;
        child
            .stdin
            .take()
            .unwrap()
            .write_all(script.as_bytes())
            .map_err(|e| e.to_string())?;
        loop {
            if child.try_wait().map_err(|e| e.to_string())?.is_some() {
                break;
            }
            if let Err(e) = budget::tick() {
                let _ = child.kill();
                let _ = child.wait();
                return Err(e);
            }
            std::thread::sleep(std::time::Duration::from_millis(2));
        }
        let out = child.wait_with_output().map_err(|e| e.to_string())?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let verdict = stdout.trim();
        if !stderr.trim().is_empty() || !out.status.success() {
            if stdout.contains("timeout") || verdict.is_empty() {
                return Err(Diagnostic::new(
                    Kind::Unknown,
                    format!("solver timed out at {}", ob.label),
                ));
            }
            return Err(Diagnostic::new(
                Kind::Internal,
                format!("solver error at {}: {}", ob.label, stderr.trim()),
            ));
        }
        match verdict {
            "unsat" => {}
            "sat" => {
                return Err(Diagnostic::new(
                    Kind::Refuted(Box::new(Counterexample {
                        obligation: OblKind::Postcondition,
                        inputs: Env::new(),
                        outputs: vec![],
                    })),
                    format!("counterexample: {}", ob.label),
                ));
            }
            "unknown" | "timeout" => {
                return Err(Diagnostic::new(
                    Kind::Unknown,
                    format!("solver returned unknown at {}", ob.label),
                ));
            }
            other => {
                return Err(Diagnostic::new(
                    Kind::Internal,
                    format!("unexpected solver verdict at {}: {other}", ob.label),
                ));
            }
        }
    }
    Ok(())
}

fn datatype_declarations(
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
) -> String {
    let mut out = String::new();
    for rec in records.values() {
        let ctor = if rec.fields.is_empty() {
            format!("mk_{}", rec.name)
        } else {
            let selectors = rec
                .fields
                .iter()
                .map(|(field, ty)| match ty {
                    Ty::Int(..) => format!("(f_{field} Int)"),
                    Ty::Bool => format!("(f_{field} Bool)"),
                    _ => format!("(f_{field} Int)"),
                })
                .collect::<Vec<_>>()
                .join(" ");
            format!("(mk_{} {selectors})", rec.name)
        };
        out.push_str(&format!(
            "(declare-datatypes ((R_{} 0)) (({ctor})))\n",
            rec.name
        ));
    }
    for decl in enums.values() {
        let variants = decl
            .variants
            .iter()
            .map(|(variant, payload)| {
                if payload.is_empty() {
                    format!("v_{variant}")
                } else {
                    let selectors = payload
                        .iter()
                        .enumerate()
                        .map(|(i, ty)| match ty {
                            Ty::Int(..) => format!("(s_{variant}_{i} Int)"),
                            Ty::Bool => format!("(s_{variant}_{i} Bool)"),
                            _ => format!("(s_{variant}_{i} Int)"),
                        })
                        .collect::<Vec<_>>()
                        .join(" ");
                    format!("(v_{variant} {selectors})")
                }
            })
            .collect::<Vec<_>>()
            .join(" ");
        out.push_str(&format!(
            "(declare-datatypes ((E_{} 0)) (({variants})))\n",
            decl.name
        ));
    }
    out
}

pub(super) fn verify_module(module: Module, z3: Option<&str>) -> R<(Module, Vec<String>)> {
    let z3 = z3.ok_or_else(|| {
        Diagnostic::new(
            Kind::NotApplicable,
            "SMT solver required for imperative modules; pass --z3 PATH",
        )
    })?;
    typecheck_module(&module)?;
    let funs: Map<String, Fun> = module
        .funs
        .iter()
        .map(|f| (f.name.clone(), f.clone()))
        .collect();
    let procs: Map<String, Proc> = module
        .procs
        .iter()
        .map(|p| (p.name.clone(), p.clone()))
        .collect();
    let records: Map<String, RecordDecl> = module
        .records
        .iter()
        .map(|r| (r.name.clone(), r.clone()))
        .collect();
    let enums: Map<String, EnumDecl> = module
        .enums
        .iter()
        .map(|e| (e.name.clone(), e.clone()))
        .collect();
    let datatypes = datatype_declarations(&records, &enums);
    let mut lines = vec![];
    for rec in &module.records {
        budget::phase(format!("{}: record invariant verification", rec.name))?;
        let mut vc = Vc {
            funs: &funs,
            procs: &procs,
            records: &records,
            enums: &enums,
            smt: SmtBuilder {
                datatypes: datatypes.clone(),
                ..Default::default()
            },
            current_fun: None,
            current_measure: None,
            rec_assumptions: vec![],
            invariant_stack: vec![],
        };
        let mut state = State::default();
        let mut assumptions = vec![];
        for (fname, fty) in &rec.fields {
            let sort = sort_of(fty)?;
            let sym = vc.smt.fresh_const(&format!("rf_{fname}"), &sort);
            let dom = vc.domain(fty, &sym)?;
            if dom != "true" {
                assumptions.push(dom);
            }
            state.vars.insert(
                fname.clone(),
                SVal {
                    term: sym,
                    ty: fty.clone(),
                },
            );
        }
        for inv in &rec.invariants {
            let (_t, d) = vc.encode(inv, &state, None, &Map::new(), None)?;
            check_defined(&mut vc, &assumptions, d, "record invariant definedness");
        }
        run_solver(&vc.smt, z3).map_err(|d| d.context(rec.name.clone()))?;
        lines.push(format!("{}: verified record invariant", rec.name));
    }
    // Verify pure functions first.
    for f in &module.funs {
        budget::phase(format!("{}: SMT verification", f.name))?;
        let mut vc = Vc {
            funs: &funs,
            procs: &procs,
            records: &records,
            enums: &enums,
            smt: SmtBuilder {
                datatypes: datatypes.clone(),
                ..Default::default()
            },
            current_fun: None,
            current_measure: None,
            rec_assumptions: vec![],
            invariant_stack: vec![],
        };
        verify_pure_function(&mut vc, f)?;
        run_solver(&vc.smt, z3).map_err(|d| d.context(f.name.clone()))?;
        let body = f.body.as_ref().ok_or("missing body")?;
        lines.push(format!("{}: verified {body}", f.name));
    }
    for p in &module.procs {
        budget::phase(format!("{}: SMT verification", p.name))?;
        let mut vc = Vc {
            funs: &funs,
            procs: &procs,
            records: &records,
            enums: &enums,
            smt: SmtBuilder {
                datatypes: datatypes.clone(),
                ..Default::default()
            },
            current_fun: None,
            current_measure: None,
            rec_assumptions: vec![],
            invariant_stack: vec![],
        };
        verify_proc(&mut vc, p).map_err(|d| d.context(p.name.clone()))?;
        run_solver(&vc.smt, z3).map_err(|d| d.context(p.name.clone()))?;
        lines.push(format!("{}: verified proc", p.name));
    }
    Ok((module, lines))
}
