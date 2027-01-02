//! Verification of the imperative core: procedures, arrays, loops and bounded quantifiers.
//! The generated verification conditions are discharged by an SMT solver (Z3).
use super::*;
use crate::outcome::{Counterexample, Obligation as OblKind};
use crate::proofs::{ProofKind, ProvenObligation};
use crate::registry;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::io::Write;
use std::process::{Command, Stdio};

fn classify_obligation(label: &str) -> OblKind {
    let lower = label.to_ascii_lowercase();
    if lower.contains("precondition") {
        OblKind::Precondition
    } else if lower.contains("postcondition") {
        OblKind::Postcondition
    } else if lower.contains("loop invariant") {
        OblKind::LoopInvariant
    } else if lower.contains("invariant") {
        OblKind::Invariant
    } else if lower.contains("decreases") || lower.contains("measure") {
        OblKind::Decreases
    } else if lower.contains("assert") {
        OblKind::Assertion
    } else if lower.contains("definedness") {
        OblKind::Definedness
    } else if lower.contains("domain") {
        OblKind::Domain
    } else if lower.starts_with("call")
        || lower.contains("argument")
        || lower.contains("return value")
        || lower.contains("local ")
        || lower.contains("assignment")
    {
        OblKind::Call
    } else {
        OblKind::Other(label.to_string())
    }
}

pub(super) fn locate_type(mut d: Diagnostic, loc: &Loc, symbol: &str) -> Diagnostic {
    if matches!(d.kind, Kind::InvalidInput) {
        d.set_kind(Kind::Type);
    }
    if !loc.file.is_empty() {
        d = d.with_origin(loc.file.clone(), loc.module.clone());
    }
    if !d.has_span() {
        d.set_span_if_missing(loc.span);
    }
    let name = if loc.symbol.is_empty() {
        symbol.to_string()
    } else {
        loc.symbol.clone()
    };
    if !name.is_empty() && !name.contains('$') {
        d = d.with_symbol(name);
    } else if !symbol.is_empty() {
        d = d.with_symbol(symbol.to_string());
    }
    d
}

fn locate_verify(mut d: Diagnostic, loc: &Loc, symbol: &str) -> Diagnostic {
    if matches!(d.kind, Kind::InvalidInput) {
        d.set_kind(Kind::Type);
    }
    if !loc.file.is_empty() {
        d = d.with_origin(loc.file.clone(), loc.module.clone());
    }
    let obligation = d.obligation().cloned().or_else(|| match &d.kind {
        Kind::Refuted(c) => Some(c.obligation.clone()),
        _ => None,
    });
    let span = obligation
        .as_ref()
        .map(|o| loc.span_for(o))
        .unwrap_or(loc.span);
    if !d.has_span() {
        d.set_span_if_missing(span.or(loc.span));
    }
    let name = if loc.symbol.is_empty() {
        symbol.to_string()
    } else {
        loc.symbol.clone()
    };
    if !name.is_empty() && !name.contains('$') {
        d = d.with_symbol(name);
    } else if !symbol.is_empty() {
        let short = symbol.rsplit('$').next().unwrap_or(symbol);
        let short = short.strip_prefix("const$").unwrap_or(short);
        d = d.with_symbol(short.to_string());
    }
    d
}

pub(crate) fn erase_view(ty: &Ty) -> Ty {
    match ty {
        Ty::View(inner) => erase_view(inner),
        Ty::Array(inner) => Ty::Array(Box::new(erase_view(inner))),
        Ty::Slice(inner) => Ty::Slice(Box::new(erase_view(inner))),
        Ty::Option(inner) => Ty::Option(Box::new(erase_view(inner))),
        Ty::List(inner) => Ty::List(Box::new(erase_view(inner))),
        Ty::Result(ok, err) => Ty::Result(Box::new(erase_view(ok)), Box::new(erase_view(err))),
        Ty::Map(key, value) => Ty::Map(Box::new(erase_view(key)), Box::new(erase_view(value))),
        Ty::Set(inner) => Ty::Set(Box::new(erase_view(inner))),
        Ty::Task(inner) => Ty::Task(Box::new(erase_view(inner))),
        Ty::Channel(inner) => Ty::Channel(Box::new(erase_view(inner))),
        other => other.clone(),
    }
}
fn unwrap_view(ty: Ty) -> Ty {
    match ty {
        Ty::View(inner) => *inner,
        other => other,
    }
}

fn kind_compatible(actual: &Ty, expected: &Ty) -> bool {
    match (actual, expected) {
        (Ty::Bool, Ty::Bool) => true,
        (Ty::Int(..), Ty::Int(..)) => true,
        (Ty::Text, Ty::Text) => true,
        (Ty::Bytes, Ty::Bytes) => true,
        (Ty::Array(a), Ty::Array(b)) => kind_compatible(a, b),
        (Ty::Slice(a), Ty::Slice(b)) => kind_compatible(a, b),
        (Ty::Record(a), Ty::Record(b)) => a == b,
        (Ty::Enum(a), Ty::Enum(b)) => a == b,
        (Ty::Option(a), Ty::Option(b)) => kind_compatible(a, b),
        (Ty::Result(a, b), Ty::Result(c, d)) => kind_compatible(a, c) && kind_compatible(b, d),
        (Ty::List(a), Ty::List(b)) => kind_compatible(a, b),
        (Ty::Map(ak, av), Ty::Map(bk, bv)) => kind_compatible(ak, bk) && kind_compatible(av, bv),
        (Ty::View(a), Ty::View(b)) => kind_compatible(a, b),
        (a, Ty::View(b)) => !matches!(a, Ty::View(_)) && kind_compatible(a, b),
        (Ty::View(_), _) => false,
        (Ty::Set(a), Ty::Set(b)) => kind_compatible(a, b),
        (Ty::Task(a), Ty::Task(b)) => kind_compatible(a, b),
        (Ty::Channel(a), Ty::Channel(b)) => kind_compatible(a, b),
        _ => false,
    }
}

fn join_types(a: &Ty, b: &Ty) -> Option<Ty> {
    match (a, b) {
        (Ty::Bool, Ty::Bool) => Some(Ty::Bool),
        (Ty::Int(..), Ty::Int(..)) => Some(int_ty()),
        (Ty::Text, Ty::Text) => Some(Ty::Text),
        (Ty::Bytes, Ty::Bytes) => Some(Ty::Bytes),
        (Ty::Array(x), Ty::Array(y)) => join_types(x, y).map(|t| Ty::Array(Box::new(t))),
        (Ty::Slice(x), Ty::Slice(y)) => join_types(x, y).map(|t| Ty::Slice(Box::new(t))),
        (Ty::Record(x), Ty::Record(y)) if x == y => Some(Ty::Record(x.clone())),
        (Ty::Enum(x), Ty::Enum(y)) if x == y => Some(Ty::Enum(x.clone())),
        (Ty::Option(x), Ty::Option(y)) => join_types(x, y).map(|t| Ty::Option(Box::new(t))),
        (Ty::Result(a, b), Ty::Result(c, d)) => Some(Ty::Result(
            Box::new(join_types(a, c)?),
            Box::new(join_types(b, d)?),
        )),
        (Ty::List(a), Ty::List(b)) => join_types(a, b).map(|t| Ty::List(Box::new(t))),
        (Ty::Map(ak, av), Ty::Map(bk, bv)) => Some(Ty::Map(
            Box::new(join_types(ak, bk)?),
            Box::new(join_types(av, bv)?),
        )),
        (Ty::View(x), Ty::View(y)) => join_types(x, y).map(|t| Ty::View(Box::new(t))),
        (Ty::View(x), y) => join_types(x, y),
        (x, Ty::View(y)) => join_types(x, y),
        (Ty::Set(a), Ty::Set(b)) => join_types(a, b).map(|t| Ty::Set(Box::new(t))),
        (Ty::Task(a), Ty::Task(b)) => join_types(a, b).map(|t| Ty::Task(Box::new(t))),
        (Ty::Channel(a), Ty::Channel(b)) => join_types(a, b).map(|t| Ty::Channel(Box::new(t))),
        _ => None,
    }
}

fn int_ty() -> Ty {
    Ty::Int(None, None)
}

fn enum_variants(ty: &Ty, ctx: &TypeCtx) -> R<Vec<(String, Vec<Ty>)>> {
    match ty {
        Ty::Enum(name) => ctx
            .enums
            .get(name)
            .map(|d| d.variants.clone())
            .ok_or_else(|| format!("unknown enum {name}").into()),
        Ty::Option(inner) => Ok(vec![
            ("Some".into(), vec![(**inner).clone()]),
            ("None".into(), vec![]),
        ]),
        Ty::Result(ok, err) => Ok(vec![
            ("Ok".into(), vec![(**ok).clone()]),
            ("Err".into(), vec![(**err).clone()]),
        ]),
        _ => Err("match expects an enum value".into()),
    }
}

struct TypeCtx<'a> {
    funs: &'a Map<String, Fun>,
    records: &'a Map<String, RecordDecl>,
    enums: &'a Map<String, EnumDecl>,
    compared: RefCell<BTreeSet<String>>,
}

fn value_equality_supported(ty: &Ty, ctx: &TypeCtx) -> bool {
    match ty {
        Ty::Bool | Ty::Int(..) | Ty::Text | Ty::Bytes => true,
        Ty::Array(_) | Ty::Slice(_) => false,
        Ty::Record(name) => ctx
            .records
            .get(name)
            .is_some_and(|rec| rec.fields.iter().all(|(_, t)| value_equality_supported(t, ctx))),
        Ty::Enum(name) => ctx.enums.get(name).is_some_and(|decl| {
            decl.variants
                .iter()
                .all(|(_, payload)| payload.iter().all(|t| value_equality_supported(t, ctx)))
        }),
        Ty::Option(inner) => value_equality_supported(inner, ctx),
        Ty::Result(ok, err) => {
            value_equality_supported(ok, ctx) && value_equality_supported(err, ctx)
        }
        Ty::List(inner) => value_equality_supported(inner, ctx),
        Ty::Map(key, value) => {
            value_equality_supported(key, ctx) && value_equality_supported(value, ctx)
        }
        Ty::Set(inner) => value_equality_supported(inner, ctx),
        Ty::Task(_) | Ty::Channel(_) => false,
        Ty::View(inner) => value_equality_supported(inner, ctx),
    }
}

fn contains_view(ty: &Ty) -> bool {
    match ty {
        Ty::View(_) => true,
        Ty::Array(inner) | Ty::Slice(inner) | Ty::Option(inner) | Ty::List(inner)
        | Ty::Set(inner) | Ty::Task(inner) | Ty::Channel(inner) => contains_view(inner),
        Ty::Result(ok, err) => contains_view(ok) || contains_view(err),
        Ty::Map(key, value) => contains_view(key) || contains_view(value),
        _ => false,
    }
}
fn nested_view_inside(ty: &Ty) -> bool {
    match ty {
        Ty::View(inner) => contains_view(inner),
        Ty::Array(inner) | Ty::Slice(inner) | Ty::Option(inner) | Ty::List(inner)
        | Ty::Set(inner) | Ty::Task(inner) | Ty::Channel(inner) => nested_view_inside(inner),
        Ty::Result(ok, err) => nested_view_inside(ok) || nested_view_inside(err),
        Ty::Map(key, value) => nested_view_inside(key) || nested_view_inside(value),
        _ => false,
    }
}

fn check_expr(
    x: &E,
    env: &Map<String, Ty>,
    ctx: &TypeCtx,
    bound: &Map<String, Ty>,
    allow_old: bool,
    allow_unbounded: bool,
    expected: Option<&Ty>,
) -> R<Ty> {
    budget::tick()?;
    let (op, _) = split_node_id(x.0.as_str());
    if op == "text_lit" {
        if x.1.len() != 1 || !x.1[0].1.is_empty() {
            return Err("malformed text literal".into());
        }
        return Ok(Ty::Text);
    }
    if let Some(encoded) = op.strip_prefix("@typed:") {
        if x.1.len() != 1 {
            return Err("malformed typed expression".into());
        }
        let ty = decode_ty(encoded)?;
        let actual = check_expr(
            &x.1[0],
            env,
            ctx,
            bound,
            allow_old,
            allow_unbounded,
            Some(&ty),
        )?;
        if !kind_compatible(&actual, &ty) {
            return Err("type mismatch in typed expression".into());
        }
        return Ok(ty);
    }
    if op == "option_none" {
        if x.1.is_empty()
            && let Some(Ty::Option(_)) = expected
        {
            return Ok(expected.cloned().ok_or("missing Option type")?);
        }
        return Err("Option type annotation required for None".into());
    }
    if op == "some" && x.1.len() == 1 {
        if x.1.len() != 1 {
            return Err("Some expects one argument".into());
        }
        if let Some(Ty::Option(inner)) = expected {
            let actual = check_expr(
                &x.1[0],
                env,
                ctx,
                bound,
                allow_old,
                allow_unbounded,
                Some(inner),
            )?;
            if !kind_compatible(&actual, inner) {
                return Err("type mismatch in Some".into());
            }
            return Ok(Ty::Option(inner.clone()));
        }
        let actual = check_expr(&x.1[0], env, ctx, bound, allow_old, allow_unbounded, None)?;
        return Ok(Ty::Option(Box::new(actual)));
    }
    if (op == "ok" || op == "err") && x.1.len() == 1 {
        let Some(Ty::Result(ok_ty, err_ty)) = expected else {
            return Err(format!("{op} requires Result type context").into());
        };
        if x.1.len() != 1 {
            return Err(format!("{op} expects one argument").into());
        }
        let param = if op == "ok" { ok_ty } else { err_ty };
        let actual = check_expr(
            &x.1[0],
            env,
            ctx,
            bound,
            allow_old,
            allow_unbounded,
            Some(param),
        )?;
        if !kind_compatible(&actual, param) {
            return Err(format!("type mismatch in {op}").into());
        }
        return Ok(expected.cloned().ok_or("missing Result type")?);
    }
    if x.1.is_empty()
        && !op.starts_with("record_new:")
        && !op.starts_with("enum_new:")
        && !op.starts_with('@')
    {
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
    let check_arg = |i: usize, exp: Option<&Ty>| -> R<Ty> {
        check_expr(&x.1[i], env, ctx, bound, allow_old, allow_unbounded, exp)
    };
    let arg = |i: usize| -> R<Ty> { check_arg(i, None).map(unwrap_view) };
    if op == "move" {
        if x.1.len() != 1 || !x.1[0].1.is_empty() || x.1[0].0.starts_with('@') {
            return Err("move expects a variable name".into());
        }
        let name = &x.1[0].0;
        let ty = env.get(name).cloned().ok_or_else(|| format!("move expects a local variable, unknown {name}"))?;
        if matches!(ty, Ty::View(_)) {
            return Err(format!("cannot move view {name}; use to_owned({name})").into());
        }
        if matches!(ty, Ty::Bool | Ty::Int(..)) {
            return Err(format!("{name} is Copy; move applies to owned heap values").into());
        }
        if matches!(ty, Ty::Array(_)) {
            return Err(format!("cannot move borrowed array parameter {name}").into());
        }
        return Ok(ty);
    }
    if op.strip_prefix('@').and_then(registry::builtin_fn_id) == Some(registry::BuiltinFn::ToOwned) {
        if x.1.len() != 1 {
            return Err("to_owned expects one argument".into());
        }
        let actual = check_arg(0, None)?;
        return Ok(unwrap_view(actual));
    }
    let bfn = op.strip_prefix('@').and_then(registry::builtin_fn_id);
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
        "+" => {
            if x.1.len() != 2 {
                return Err("arithmetic expects two arguments".into());
            }
            let a = arg(0)?;
            let b = arg(1)?;
            if kind_compatible(&a, &int_ty()) && kind_compatible(&b, &int_ty()) {
                Ok(int_ty())
            } else if a == Ty::Text && b == Ty::Text {
                Ok(Ty::Text)
            } else {
                Err("arithmetic expects Integer or Text".into())
            }
        }
        "-" | "*" | "/" | "%" => {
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
            if x.1.len() != 2 {
                return Err("equality expects two arguments".into());
            }
            let pair = check_arg(0, None).and_then(|a| check_arg(1, Some(&a)).map(|b| (a, b)));
            let (a, b) = match pair {
                Ok(pair) => pair,
                Err(first) => {
                    match check_arg(1, None).and_then(|b| check_arg(0, Some(&b)).map(|a| (a, b))) {
                        Ok(pair) => pair,
                        Err(_) => return Err(first),
                    }
                }
            };
            if kind_compatible(&a, &b) && !matches!(a, Ty::Array(_) | Ty::Slice(_)) {
                Ok(Ty::Bool)
            } else {
                Err("equality expects matching scalar or structural types".into())
            }
        }
        "<" | "<=" | ">" | ">=" => {
            if x.1.len() != 2 {
                return Err("comparison expects two arguments".into());
            }
            let pair = check_arg(0, None).and_then(|a| check_arg(1, Some(&a)).map(|b| (a, b)));
            let (a, b) = match pair {
                Ok(pair) => pair,
                Err(first) => {
                    match check_arg(1, None).and_then(|b| check_arg(0, Some(&b)).map(|a| (a, b))) {
                        Ok(pair) => pair,
                        Err(_) => return Err(first),
                    }
                }
            };
            if kind_compatible(&a, &b) && !matches!(a, Ty::Array(_) | Ty::Slice(_)) {
                if !matches!(a, Ty::Bool | Ty::Int(..) | Ty::Text) {
                    ctx.compared.borrow_mut().insert(ty_key(&a));
                }
                Ok(Ty::Bool)
            } else {
                Err("comparison expects matching scalar or structural types".into())
            }
        }
        "if" => {
            if check_arg(0, Some(&Ty::Bool))? != Ty::Bool {
                return Err("if condition must be Bool".into());
            }
            if let Some(exp) = expected {
                let a = check_arg(1, Some(exp))?;
                if !kind_compatible(&a, exp) {
                    return Err("if branches must have matching types".into());
                }
                let b = check_arg(2, Some(exp))?;
                if !kind_compatible(&b, exp) {
                    return Err("if branches must have matching types".into());
                }
                return Ok(exp.clone());
            }
            let (first, second) = if matches!(x.1[1].0.as_str(), "option_none" | "ok" | "err")
                && x.1[1].1.len() <= 1
            {
                (&x.1[2], &x.1[1])
            } else {
                (&x.1[1], &x.1[2])
            };
            let a = check_expr(first, env, ctx, bound, allow_old, allow_unbounded, None)?;
            let b = check_expr(
                second,
                env,
                ctx,
                bound,
                allow_old,
                allow_unbounded,
                Some(&a),
            )?;
            join_types(&a, &b).ok_or_else(|| "if branches must have matching types".into())
        }
        op if is_index_op(op) => {
            if x.1.len() != 2 {
                return Err("index expects array and index".into());
            }
            let a = arg(0)?;
            let i = arg(1)?;
            let elem = match a {
                Ty::Array(elem) | Ty::Slice(elem) | Ty::List(elem) => *elem,
                _ => return Err("indexing expects an array, slice or List".into()),
            };
            if !kind_compatible(&i, &int_ty()) {
                return Err("array index must be Integer".into());
            }
            Ok(elem)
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
            if check_expr(
                &x.1[3],
                env,
                ctx,
                &b,
                allow_old,
                allow_unbounded,
                Some(&Ty::Bool),
            )? != Ty::Bool
            {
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
            if check_expr(&x.1[1], env, ctx, &b, allow_old, true, Some(&Ty::Bool))? != Ty::Bool {
                return Err("quantifier body must be Bool".into());
            }
            Ok(Ty::Bool)
        }
        _ if bfn == Some(registry::BuiltinFn::Old) => {
            if !allow_old {
                return Err("old is only allowed in ensure".into());
            }
            if x.1.len() != 1 {
                return Err("old expects one argument".into());
            }
            check_expr(&x.1[0], env, ctx, bound, false, allow_unbounded, expected)
        }
        _ if bfn == Some(registry::BuiltinFn::Length) => {
            if x.1.len() != 1 {
                return Err("length expects one argument".into());
            }
            match arg(0)? {
                Ty::Array(_) | Ty::Slice(_) | Ty::Text | Ty::Bytes | Ty::List(_) => Ok(int_ty()),
                _ => Err("length expects an array, slice, List, Text or Bytes".into()),
            }
        }
        _ if bfn == Some(registry::BuiltinFn::Slice) => {
            if x.1.len() != 3 {
                return Err("slice expects value and two indices".into());
            }
            let base = arg(0)?;
            if !kind_compatible(&arg(1)?, &int_ty()) || !kind_compatible(&arg(2)?, &int_ty()) {
                return Err("slice indices must be Integer".into());
            }
            match base {
                Ty::Text => Ok(Ty::Text),
                Ty::Bytes => Ok(Ty::Bytes),
                Ty::Array(elem) | Ty::Slice(elem) => Ok(Ty::Slice(elem)),
                _ => Err("slice expects Text, Bytes or an array".into()),
            }
        }
        _ if matches!(
            bfn,
            Some(registry::BuiltinFn::StartsWith | registry::BuiltinFn::EndsWith)
        ) =>
        {
            if x.1.len() != 2 {
                return Err(format!("{op} expects two texts").into());
            }
            if arg(0)? == Ty::Text && arg(1)? == Ty::Text {
                Ok(Ty::Bool)
            } else {
                Err(format!("{op} expects Text").into())
            }
        }
        _ if bfn == Some(registry::BuiltinFn::TextIndexOf) => {
            if x.1.len() != 2 || arg(0)? != Ty::Text || arg(1)? != Ty::Text {
                return Err("text_index_of expects two texts".into());
            }
            Ok(int_ty())
        }
        _ if bfn == Some(registry::BuiltinFn::Split) => {
            if x.1.len() != 2 || arg(0)? != Ty::Text || arg(1)? != Ty::Text {
                return Err("split expects two texts".into());
            }
            Ok(Ty::List(Box::new(Ty::Text)))
        }
        _ if bfn == Some(registry::BuiltinFn::Join) => {
            if x.1.len() != 2 {
                return Err("join expects a list of texts and a separator".into());
            }
            let parts = arg(0)?;
            let sep = arg(1)?;
            if !matches!(parts, Ty::List(ref inner) if **inner == Ty::Text) || sep != Ty::Text {
                return Err("join expects List<Text> and Text".into());
            }
            Ok(Ty::Text)
        }
        _ if bfn == Some(registry::BuiltinFn::Concat) => {
            if x.1.len() != 2 {
                return Err("concat expects two values".into());
            }
            let left = arg(0)?;
            let right = arg(1)?;
            if left == Ty::Text && right == Ty::Text {
                Ok(Ty::Text)
            } else if left == Ty::Bytes && right == Ty::Bytes {
                Ok(Ty::Bytes)
            } else {
                Err("concat expects two Text or two Bytes".into())
            }
        }
        _ if bfn == Some(registry::BuiltinFn::Trim) => {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err("trim expects Text".into());
            }
            Ok(Ty::Text)
        }
        _ if bfn == Some(registry::BuiltinFn::IntToText) => {
            if x.1.len() != 1 || !kind_compatible(&arg(0)?, &int_ty()) {
                return Err("int_to_text expects Integer".into());
            }
            Ok(Ty::Text)
        }
        _ if bfn == Some(registry::BuiltinFn::ParseInt) => {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err("parse_int expects Text".into());
            }
            Ok(Ty::Result(Box::new(int_ty()), Box::new(Ty::Text)))
        }
        _ if bfn == Some(registry::BuiltinFn::ParseBool) => {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err("parse_bool expects Text".into());
            }
            Ok(Ty::Result(Box::new(Ty::Bool), Box::new(Ty::Text)))
        }
        _ if bfn == Some(registry::BuiltinFn::ListEmpty) => {
            if !x.1.is_empty() {
                return Err("list_empty expects no arguments".into());
            }
            match expected {
                Some(Ty::List(inner)) => Ok(Ty::List(inner.clone())),
                _ => Err("List type annotation required for list_empty".into()),
            }
        }
        _ if bfn == Some(registry::BuiltinFn::ListSingleton) => {
            if x.1.len() != 1 {
                return Err("list_singleton expects one argument".into());
            }
            match expected {
                Some(Ty::List(inner)) => {
                    let actual = check_arg(0, Some(inner))?;
                    if !kind_compatible(&actual, inner) {
                        return Err("list_singleton element type mismatch".into());
                    }
                    Ok(Ty::List(inner.clone()))
                }
                _ => Err("List type context required for list_singleton".into()),
            }
        }
        _ if bfn == Some(registry::BuiltinFn::ListPrepend) => {
            if x.1.len() != 2 {
                return Err("list_prepend expects element and list".into());
            }
            let list_expected = match expected {
                Some(Ty::List(inner)) => Ty::List(inner.clone()),
                _ => match arg(1)? {
                    t @ Ty::List(_) => t,
                    _ => return Err("list_prepend expects a List as second argument".into()),
                },
            };
            let Ty::List(elem_ty) = &list_expected else {
                unreachable!()
            };
            let item = check_arg(0, Some(elem_ty))?;
            let list = check_arg(1, Some(&list_expected))?;
            if !kind_compatible(&list, &list_expected) || !kind_compatible(&item, elem_ty) {
                return Err("list_prepend type mismatch".into());
            }
            Ok(list_expected)
        }
        _ if bfn == Some(registry::BuiltinFn::ListAppend) => {
            if x.1.len() != 2 {
                return Err("list_append expects two lists".into());
            }
            let list_expected = match expected {
                Some(Ty::List(inner)) => Ty::List(inner.clone()),
                _ => {
                    let first = arg(0)?;
                    match first {
                        Ty::List(_) => first,
                        _ => return Err("list_append expects List arguments".into()),
                    }
                }
            };
            let a = check_arg(0, Some(&list_expected))?;
            let b = check_arg(1, Some(&list_expected))?;
            if !kind_compatible(&a, &list_expected) || !kind_compatible(&b, &list_expected) {
                return Err("list_append type mismatch".into());
            }
            Ok(list_expected)
        }
        _ if bfn == Some(registry::BuiltinFn::ListHead) => {
            if x.1.len() != 1 {
                return Err("list_head expects one argument".into());
            }
            match arg(0)? {
                Ty::List(inner) => Ok(Ty::Option(inner)),
                _ => Err("list_head expects a List".into()),
            }
        }
        _ if matches!(
            bfn,
            Some(registry::BuiltinFn::ListTail | registry::BuiltinFn::ListReverse)
        ) =>
        {
            if x.1.len() != 1 {
                return Err(format!("{op} expects one argument").into());
            }
            match arg(0)? {
                Ty::List(inner) => Ok(Ty::List(inner)),
                _ => Err(format!("{op} expects a List").into()),
            }
        }
        _ if bfn == Some(registry::BuiltinFn::ListSlice) => {
            if x.1.len() != 3 {
                return Err("list_slice expects list and two indices".into());
            }
            if !kind_compatible(&arg(1)?, &int_ty()) || !kind_compatible(&arg(2)?, &int_ty()) {
                return Err("list_slice indices must be Integer".into());
            }
            match arg(0)? {
                Ty::List(inner) => Ok(Ty::List(inner)),
                _ => Err("list_slice expects a List".into()),
            }
        }
        _ if matches!(
            bfn,
            Some(registry::BuiltinFn::ListContains | registry::BuiltinFn::ListIndexOf)
        ) =>
        {
            if x.1.len() != 2 {
                return Err(format!("{op} expects list and element").into());
            }
            let Ty::List(elem) = arg(0)? else {
                return Err(format!("{op} expects a List").into());
            };
            if !value_equality_supported(&elem, ctx) {
                return Err(format!("{op} does not support Array or Slice elements").into());
            }
            if !kind_compatible(&arg(1)?, &elem) {
                return Err(format!("{op} element type mismatch").into());
            }
            if bfn == Some(registry::BuiltinFn::ListContains) {
                Ok(Ty::Bool)
            } else {
                Ok(int_ty())
            }
        }
        _ if bfn == Some(registry::BuiltinFn::ListInsert) => {
            if x.1.len() != 3 {
                return Err("list_insert expects list, index and element".into());
            }
            let Ty::List(elem) = arg(0)? else {
                return Err("list_insert expects a List".into());
            };
            if !kind_compatible(&arg(1)?, &int_ty()) {
                return Err("list_insert index must be Integer".into());
            }
            let item = check_arg(2, Some(&elem))?;
            if !kind_compatible(&item, &elem) {
                return Err("list_insert element type mismatch".into());
            }
            Ok(Ty::Option(Box::new(Ty::List(elem))))
        }
        _ if bfn == Some(registry::BuiltinFn::ListRemove) => {
            if x.1.len() != 2 {
                return Err("list_remove expects list and index".into());
            }
            let Ty::List(elem) = arg(0)? else {
                return Err("list_remove expects a List".into());
            };
            if !kind_compatible(&arg(1)?, &int_ty()) {
                return Err("list_remove index must be Integer".into());
            }
            Ok(Ty::Option(Box::new(Ty::List(elem))))
        }
        _ if bfn == Some(registry::BuiltinFn::ListSort) => {
            if x.1.len() != 1 {
                return Err("list_sort expects one argument".into());
            }
            let Ty::List(elem) = arg(0)? else {
                return Err("list_sort expects a List".into());
            };
            if !matches!(*elem, Ty::Int(..) | Ty::Text) {
                return Err("list_sort expects List<Integer> or List<Text>".into());
            }
            Ok(Ty::List(elem))
        }
        _ if bfn == Some(registry::BuiltinFn::ArrayToList) => {
            if x.1.len() != 1 {
                return Err("array_to_list expects one argument".into());
            }
            match arg(0)? {
                Ty::Array(elem) | Ty::Slice(elem) => Ok(Ty::List(elem)),
                _ => Err("array_to_list expects an Array or Slice".into()),
            }
        }
        _ if bfn == Some(registry::BuiltinFn::ListToArray) => {
            if x.1.len() != 1 {
                return Err("list_to_array expects one argument".into());
            }
            match arg(0)? {
                Ty::List(elem) => Ok(Ty::Array(elem)),
                _ => Err("list_to_array expects a List".into()),
            }
        }
        _ if bfn == Some(registry::BuiltinFn::MapEmpty) => {
            if !x.1.is_empty() {
                return Err("map_empty expects no arguments".into());
            }
            match expected {
                Some(Ty::Map(key, value)) => {
                    if !value_equality_supported(key, ctx) {
                        return Err("Map key must support structural equality".into());
                    }
                    Ok(Ty::Map(key.clone(), value.clone()))
                }
                _ => Err("Map type annotation required for map_empty".into()),
            }
        }
        _ if bfn == Some(registry::BuiltinFn::MapPut) => {
            if x.1.len() != 3 {
                return Err("map_put expects map, key and value".into());
            }
            let map_expected = match expected {
                Some(t @ Ty::Map(..)) => t.clone(),
                _ => match arg(0)? {
                    t @ Ty::Map(..) => t,
                    _ => return Err("map_put expects a Map".into()),
                },
            };
            let Ty::Map(key_ty, value_ty) = &map_expected else {
                unreachable!()
            };
            if !value_equality_supported(key_ty, ctx) {
                return Err("Map key must support structural equality".into());
            }
            let m = check_arg(0, Some(&map_expected))?;
            let k = check_arg(1, Some(key_ty))?;
            let v = check_arg(2, Some(value_ty))?;
            if !kind_compatible(&m, &map_expected)
                || !kind_compatible(&k, key_ty)
                || !kind_compatible(&v, value_ty)
            {
                return Err("map_put type mismatch".into());
            }
            Ok(map_expected)
        }
        _ if matches!(
            bfn,
            Some(registry::BuiltinFn::MapGet | registry::BuiltinFn::MapContains)
        ) =>
        {
            if x.1.len() != 2 {
                return Err(format!("{op} expects map and key").into());
            }
            let Ty::Map(key_ty, value_ty) = arg(0)? else {
                return Err(format!("{op} expects a Map").into());
            };
            if !value_equality_supported(&key_ty, ctx) {
                return Err(format!("{op} key type must support structural equality").into());
            }
            if !kind_compatible(&arg(1)?, &key_ty) {
                return Err(format!("{op} key type mismatch").into());
            }
            if bfn == Some(registry::BuiltinFn::MapGet) {
                Ok(Ty::Option(value_ty))
            } else {
                Ok(Ty::Bool)
            }
        }
        _ if bfn == Some(registry::BuiltinFn::MapSize) => {
            if x.1.len() != 1 {
                return Err("map_size expects one argument".into());
            }
            if !matches!(arg(0)?, Ty::Map(..)) {
                return Err("map_size expects a Map".into());
            }
            Ok(int_ty())
        }
        _ if bfn == Some(registry::BuiltinFn::MapRemove) => {
            if x.1.len() != 2 {
                return Err("map_remove expects map and key".into());
            }
            let Ty::Map(key_ty, value_ty) = arg(0)? else {
                return Err("map_remove expects a Map".into());
            };
            if !value_equality_supported(&key_ty, ctx) {
                return Err("map_remove key type must support structural equality".into());
            }
            if !kind_compatible(&arg(1)?, &key_ty) {
                return Err("map_remove key type mismatch".into());
            }
            Ok(Ty::Map(key_ty, value_ty))
        }
        _ if matches!(
            bfn,
            Some(registry::BuiltinFn::MapKeys | registry::BuiltinFn::MapValues)
        ) =>
        {
            if x.1.len() != 1 {
                return Err(format!("{op} expects one argument").into());
            }
            let Ty::Map(key_ty, value_ty) = arg(0)? else {
                return Err(format!("{op} expects a Map").into());
            };
            if bfn == Some(registry::BuiltinFn::MapKeys) {
                Ok(Ty::List(key_ty))
            } else {
                Ok(Ty::List(value_ty))
            }
        }
        _ if bfn == Some(registry::BuiltinFn::MapMerge) => {
            if x.1.len() != 2 {
                return Err("map_merge expects two maps".into());
            }
            let expected_map = match expected {
                Some(t @ Ty::Map(..)) => t.clone(),
                _ => match arg(0)? {
                    t @ Ty::Map(..) => t,
                    _ => return Err("map_merge expects Maps".into()),
                },
            };
            let Ty::Map(key_ty, value_ty) = &expected_map else {
                unreachable!()
            };
            if !value_equality_supported(key_ty, ctx) {
                return Err("map_merge key type must support structural equality".into());
            }
            let a = check_arg(0, Some(&expected_map))?;
            let b = check_arg(1, Some(&expected_map))?;
            if !kind_compatible(&a, &expected_map)
                || !kind_compatible(&b, &expected_map)
                || !kind_compatible(key_ty, key_ty)
                || !kind_compatible(value_ty, value_ty)
            {
                return Err("map_merge type mismatch".into());
            }
            Ok(expected_map)
        }
        _ if bfn == Some(registry::BuiltinFn::SetEmpty) => {
            if !x.1.is_empty() {
                return Err("set_empty expects no arguments".into());
            }
            match expected {
                Some(Ty::Set(inner)) => Ok(Ty::Set(inner.clone())),
                _ => Err("Set type annotation required for set_empty".into()),
            }
        }
        _ if matches!(
            bfn,
            Some(registry::BuiltinFn::SetInsert | registry::BuiltinFn::SetRemove)
        ) =>
        {
            let op_name = if bfn == Some(registry::BuiltinFn::SetInsert) {
                "set_insert"
            } else {
                "set_remove"
            };
            if x.1.len() != 2 {
                return Err(format!("{op_name} expects set and element").into());
            }
            let set_expected = match expected {
                Some(t @ Ty::Set(..)) => t.clone(),
                _ => match arg(0)? {
                    t @ Ty::Set(..) => t,
                    _ => return Err(format!("{op_name} expects a Set").into()),
                },
            };
            let Ty::Set(elem_ty) = &set_expected else {
                unreachable!()
            };
            let s = check_arg(0, Some(&set_expected))?;
            let e = check_arg(1, Some(elem_ty))?;
            if !kind_compatible(&s, &set_expected) || !kind_compatible(&e, elem_ty) {
                return Err(format!("{op_name} type mismatch").into());
            }
            Ok(set_expected)
        }
        _ if bfn == Some(registry::BuiltinFn::SetContains) => {
            if x.1.len() != 2 {
                return Err("set_contains expects set and element".into());
            }
            let Ty::Set(elem_ty) = arg(0)? else {
                return Err("set_contains expects a Set".into());
            };
            if !kind_compatible(&arg(1)?, &elem_ty) {
                return Err("set_contains element type mismatch".into());
            }
            Ok(Ty::Bool)
        }
        _ if bfn == Some(registry::BuiltinFn::SetSize) => {
            if x.1.len() != 1 {
                return Err("set_size expects one argument".into());
            }
            if !matches!(arg(0)?, Ty::Set(..)) {
                return Err("set_size expects a Set".into());
            }
            Ok(int_ty())
        }
        _ if bfn == Some(registry::BuiltinFn::JsonParse) => {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err("json_parse expects Text".into());
            }
            Ok(Ty::Result(
                Box::new(Ty::Enum("Json".into())),
                Box::new(Ty::Text),
            ))
        }
        _ if bfn == Some(registry::BuiltinFn::JsonEncode) => {
            if x.1.len() != 1 || arg(0)? != Ty::Enum("Json".into()) {
                return Err("json_encode expects Json".into());
            }
            Ok(Ty::Text)
        }
        _ if bfn == Some(registry::BuiltinFn::JsonDecimal) => {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err("json_decimal expects Text".into());
            }
            Ok(Ty::Result(
                Box::new(Ty::Enum("Json".into())),
                Box::new(Ty::Text),
            ))
        }
        _ if bfn == Some(registry::BuiltinFn::JsonDecimalText) => {
            if x.1.len() != 1 || arg(0)? != Ty::Enum("Json".into()) {
                return Err("json_decimal_text expects Json".into());
            }
            Ok(Ty::Result(Box::new(Ty::Text), Box::new(Ty::Text)))
        }
        _ if bfn == Some(registry::BuiltinFn::TextToBytes) => {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err("text_to_bytes expects Text".into());
            }
            Ok(Ty::Bytes)
        }
        _ if bfn == Some(registry::BuiltinFn::BytesToText) => {
            if x.1.len() != 1 || arg(0)? != Ty::Bytes {
                return Err("bytes_to_text expects Bytes".into());
            }
            Ok(Ty::Result(Box::new(Ty::Text), Box::new(Ty::Text)))
        }
        _ if matches!(
            bfn,
            Some(registry::BuiltinFn::BytesToHex | registry::BuiltinFn::BytesToBase64)
        ) =>
        {
            if x.1.len() != 1 || arg(0)? != Ty::Bytes {
                return Err(format!("{op} expects Bytes").into());
            }
            Ok(Ty::Text)
        }
        _ if matches!(
            bfn,
            Some(registry::BuiltinFn::BytesFromHex | registry::BuiltinFn::BytesFromBase64)
        ) =>
        {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err(format!("{op} expects Text").into());
            }
            Ok(Ty::Result(Box::new(Ty::Bytes), Box::new(Ty::Text)))
        }
        _ if bfn == Some(registry::BuiltinFn::PercentEncode) => {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err("percent_encode expects Text".into());
            }
            Ok(Ty::Text)
        }
        _ if bfn == Some(registry::BuiltinFn::PercentDecode) => {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err("percent_decode expects Text".into());
            }
            Ok(Ty::Result(Box::new(Ty::Text), Box::new(Ty::Text)))
        }
        _ if bfn == Some(registry::BuiltinFn::UrlParse) => {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err("url_parse expects Text".into());
            }
            Ok(Ty::Result(
                Box::new(Ty::Record("Url".into())),
                Box::new(Ty::Text),
            ))
        }
        _ if bfn == Some(registry::BuiltinFn::UrlFormat) => {
            let url_ty = Ty::Record("Url".into());
            if x.1.len() != 1 || check_arg(0, Some(&url_ty))? != url_ty {
                return Err("url_format expects Url".into());
            }
            Ok(Ty::Text)
        }
        _ if bfn == Some(registry::BuiltinFn::UrlParseQuery) => {
            if x.1.len() != 1 || arg(0)? != Ty::Text {
                return Err("url_parse_query expects Text".into());
            }
            Ok(Ty::Result(
                Box::new(Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text))),
                Box::new(Ty::Text),
            ))
        }
        _ if bfn == Some(registry::BuiltinFn::UrlFormatQuery) => {
            let params_ty = Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text));
            if x.1.len() != 1 || check_arg(0, Some(&params_ty))? != params_ty {
                return Err("url_format_query expects Map<Text, Text>".into());
            }
            Ok(Ty::Result(Box::new(Ty::Text), Box::new(Ty::Text)))
        }
        _ if matches!(
            bfn,
            Some(registry::BuiltinFn::HttpParseRequest | registry::BuiltinFn::HttpParseResponse)
        ) =>
        {
            if x.1.len() != 1 || arg(0)? != Ty::Bytes {
                return Err(format!("{op} expects Bytes").into());
            }
            let record = if bfn == Some(registry::BuiltinFn::HttpParseRequest) {
                "HttpRequest"
            } else {
                "HttpResponse"
            };
            Ok(Ty::Result(
                Box::new(Ty::Record(record.into())),
                Box::new(Ty::Text),
            ))
        }
        _ if matches!(
            bfn,
            Some(registry::BuiltinFn::HttpFormatRequest | registry::BuiltinFn::HttpFormatResponse)
        ) =>
        {
            let record = if bfn == Some(registry::BuiltinFn::HttpFormatRequest) {
                "HttpRequest"
            } else {
                "HttpResponse"
            };
            let record_ty = Ty::Record(record.into());
            if x.1.len() != 1 || check_arg(0, Some(&record_ty))? != record_ty {
                return Err(format!("{op} expects {record}").into());
            }
            Ok(Ty::Result(Box::new(Ty::Bytes), Box::new(Ty::Text)))
        }
        _ if bfn == Some(registry::BuiltinFn::HttpHeaderGet) => {
            let headers_ty = Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text));
            if x.1.len() != 2
                || check_arg(0, Some(&headers_ty))? != headers_ty
                || check_arg(1, Some(&Ty::Text))? != Ty::Text
            {
                return Err("http_header_get expects Map<Text, Text> and Text".into());
            }
            Ok(Ty::Option(Box::new(Ty::Text)))
        }
        _ if bfn == Some(registry::BuiltinFn::HttpHeaderPut) => {
            let headers_ty = Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text));
            if x.1.len() != 3
                || check_arg(0, Some(&headers_ty))? != headers_ty
                || check_arg(1, Some(&Ty::Text))? != Ty::Text
                || check_arg(2, Some(&Ty::Text))? != Ty::Text
            {
                return Err("http_header_put expects Map<Text, Text>, Text and Text".into());
            }
            Ok(headers_ty)
        }
        _ if bfn == Some(registry::BuiltinFn::HttpHeaderRemove) => {
            let headers_ty = Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text));
            if x.1.len() != 2
                || check_arg(0, Some(&headers_ty))? != headers_ty
                || check_arg(1, Some(&Ty::Text))? != Ty::Text
            {
                return Err("http_header_remove expects Map<Text, Text> and Text".into());
            }
            Ok(headers_ty)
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
        "record_update" => {
            if x.1.is_empty() || !(x.1.len() - 1).is_multiple_of(2) {
                return Err("malformed record update".into());
            }
            let base = arg(0)?;
            let Ty::Record(name) = base.clone() else {
                return Err("record update expects a record".into());
            };
            let rec = ctx
                .records
                .get(&name)
                .ok_or_else(|| format!("unknown record {name}"))?;
            let mut seen = BTreeSet::new();
            for pair in x.1[1..].chunks(2) {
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
                    return Err(format!("duplicate field {field} in record update {name}").into());
                }
                let actual = check_expr(
                    &pair[1],
                    env,
                    ctx,
                    bound,
                    allow_old,
                    allow_unbounded,
                    Some(fty),
                )?;
                if !kind_compatible(&actual, fty) {
                    return Err(format!("type mismatch for field {field} in {name}").into());
                }
            }
            if seen.is_empty() {
                return Err("record update must change at least one field".into());
            }
            let matched = x.1[1..]
                .chunks(2)
                .all(|pair| rec.fields.iter().any(|(n, _)| n == &pair[0].0));
            if !matched {
                return Err("malformed record update".into());
            }
            Ok(base)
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
                let actual = check_expr(
                    &pair[1],
                    env,
                    ctx,
                    bound,
                    allow_old,
                    allow_unbounded,
                    Some(fty),
                )?;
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
            for (argument, pty) in x.1.iter().zip(payload) {
                let actual = check_expr(
                    argument,
                    env,
                    ctx,
                    bound,
                    allow_old,
                    allow_unbounded,
                    Some(pty),
                )?;
                if !kind_compatible(&actual, pty) {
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
            let variants = enum_variants(&scrut_ty, ctx)?;
            let mut covered = BTreeSet::new();
            let mut wildcard = false;
            let mut result_ty: Option<Ty> = expected.cloned();
            let arms = &x.1[1..];
            for (arm_index, arm) in arms.iter().enumerate() {
                let rest = arm.0.strip_prefix("arm:").ok_or("malformed match arm")?;
                let (variant, pats_text) = rest.split_once(':').ok_or("malformed match arm")?;
                if variant == "_" {
                    if arm_index + 1 != arms.len() {
                        return Err("wildcard match arm must be last".into());
                    }
                    if wildcard {
                        return Err("duplicate wildcard match arm".into());
                    }
                    if !pats_text.is_empty() || arm.1.len() != 1 {
                        return Err("wildcard match arm takes no pattern".into());
                    }
                    wildcard = true;
                    let body_ty = check_expr(
                        &arm.1[0],
                        env,
                        ctx,
                        bound,
                        allow_old,
                        allow_unbounded,
                        result_ty.as_ref(),
                    )?;
                    match &result_ty {
                        None => result_ty = Some(body_ty),
                        Some(prev) => {
                            if !kind_compatible(&body_ty, prev) {
                                return Err("match arms have different types".into());
                            }
                        }
                    }
                    continue;
                }
                if !covered.insert(variant.to_string()) {
                    return Err(format!("duplicate match arm {variant}").into());
                }
                let (_, payload) =
                    variants
                        .iter()
                        .find(|(v, _)| v == variant)
                        .ok_or_else(|| match &scrut_ty {
                            Ty::Enum(name) => {
                                format!("variant {variant} does not belong to {name}")
                            }
                            _ => format!("variant {variant} does not belong to match scrutinee"),
                        })?;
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
                let body_ty = check_expr(
                    &arm.1[0],
                    env,
                    ctx,
                    &b,
                    allow_old,
                    allow_unbounded,
                    result_ty.as_ref(),
                )?;
                match &result_ty {
                    None => result_ty = Some(body_ty),
                    Some(prev) => {
                        if !kind_compatible(&body_ty, prev) {
                            return Err("match arms have different types".into());
                        }
                    }
                }
            }
            if !wildcard && covered.len() != variants.len() {
                let label = match &scrut_ty {
                    Ty::Enum(name) => format!("match on {name} is not exhaustive"),
                    _ => "match is not exhaustive".into(),
                };
                return Err(label.into());
            }
            Ok(result_ty.ok_or("empty match")?)
        }
        _ if op.starts_with('@') => {
            let name = &op[1..];
            if crate::testing::is_test_builtin_name(name) {
                let expected_args = crate::testing::builtin_arg_types(name);
                let mut arg_types = Vec::with_capacity(x.1.len());
                for i in 0..x.1.len() {
                    let expected = expected_args.as_ref().and_then(|args| args.get(i));
                    arg_types.push(check_expr(
                        &x.1[i],
                        env,
                        ctx,
                        bound,
                        allow_old,
                        allow_unbounded,
                        expected,
                    )?);
                }
                return crate::testing::builtin_result_type(name, &arg_types).and_then(|ty| {
                    ty.ok_or_else(|| format!("internal: unknown test builtin {name}").into())
                });
            }
            let f = ctx
                .funs
                .get(name)
                .ok_or_else(|| format!("unknown function {name}"))?;
            if x.1.len() != f.args.len() {
                return Err(format!("wrong arity for {name}").into());
            }
            for ((_, param), argument) in f.args.iter().zip(&x.1) {
                let actual = check_expr(
                    argument,
                    env,
                    ctx,
                    bound,
                    allow_old,
                    allow_unbounded,
                    Some(param),
                )?;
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


fn async_builtin_kind(name: &str) -> Option<&'static str> {
    match name {
        "channel_new"
        | "channel_send"
        | "channel_recv"
        | "channel_try_recv"
        | "channel_close"
        | "channel_is_closed"
        | "select_recv"
        | "await"
        | "await_timeout"
        | "cancel"
        | "task_cancelled" => Some(match name {
            "channel_new" => "channel_new",
            "channel_send" => "channel_send",
            "channel_recv" => "channel_recv",
            "channel_try_recv" => "channel_try_recv",
            "channel_close" => "channel_close",
            "channel_is_closed" => "channel_is_closed",
            "select_recv" => "select_recv",
            "await" => "await",
            "await_timeout" => "await_timeout",
            "cancel" => "cancel",
            _ => "task_cancelled",
        }),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_async_call(
    kind: &str,
    args: &[E],
    mode: &CallMode,
    vars: &mut Map<String, (Ty, bool)>,
    env: &Map<String, Ty>,
    ctx: &TypeCtx,
    used_arrays: &mut BTreeSet<String>,
    used_effects: &mut BTreeSet<String>,
) -> R<()> {
    used_effects.insert("async".to_string());
    for arg in args {
        collect_array_names(arg, env, used_arrays);
    }
    let arity = match kind {
        "channel_new" | "task_cancelled" => 0,
        "channel_send" | "select_recv" | "await_timeout" => 2,
        _ => 1,
    };
    if args.len() != arity {
        return Err(format!("wrong arity in call to {kind}").into());
    }
    let check = |i: usize, expected: Option<&Ty>| -> R<Ty> {
        check_expr(&args[i], env, ctx, &Map::new(), false, false, expected)
    };
    let mode_out_ty = match mode {
        CallMode::Discard => None,
        CallMode::Bind { ty, .. } => Some(ty.clone()),
        CallMode::Assign { name } => Some(
            vars.get(name)
                .ok_or_else(|| format!("unknown variable {name}"))?
                .0
                .clone(),
        ),
    };
    let out_ty: Option<Ty> = match kind {
        "channel_new" => {
            let Some(ty) = mode_out_ty else {
                return Err("call to channel_new returns a value; bind it".into());
            };
            if !matches!(ty, Ty::Channel(_)) {
                return Err("channel_new requires Channel<T> type context".into());
            }
            Some(ty)
        }
        "channel_send" => {
            let ch = check(0, None)?;
            let Ty::Channel(inner) = ch else {
                return Err("channel_send expects a Channel<T> handle".into());
            };
            let value = check(1, Some(&inner))?;
            if !kind_compatible(&value, &inner) {
                return Err("channel_send value type mismatch".into());
            }
            None
        }
        "channel_recv" | "channel_try_recv" => {
            let ch = check(0, None)?;
            let Ty::Channel(inner) = ch else {
                return Err(format!("{kind} expects a Channel<T> handle").into());
            };
            Some(Ty::Option(inner))
        }
        "channel_close" => {
            let ch = check(0, None)?;
            if !matches!(ch, Ty::Channel(_)) {
                return Err("channel_close expects a Channel<T> handle".into());
            }
            None
        }
        "channel_is_closed" => {
            let ch = check(0, None)?;
            if !matches!(ch, Ty::Channel(_)) {
                return Err("channel_is_closed expects a Channel<T> handle".into());
            }
            Some(Ty::Bool)
        }
        "select_recv" => {
            let list = check(0, None)?;
            let Ty::List(item) = list else {
                return Err("select_recv expects List<Channel<T>>".into());
            };
            let Ty::Channel(inner) = *item else {
                return Err("select_recv expects List<Channel<T>>".into());
            };
            let timeout = check(1, Some(&int_ty()))?;
            if !kind_compatible(&timeout, &int_ty()) {
                return Err("select_recv timeout_ms must be Integer".into());
            }
            Some(Ty::Option(inner))
        }
        "await" | "await_timeout" => {
            let task = check(0, None)?;
            let Ty::Task(inner) = task else {
                return Err(format!("{kind} expects a Task<T> handle").into());
            };
            if kind == "await_timeout" {
                let timeout = check(1, Some(&int_ty()))?;
                if !kind_compatible(&timeout, &int_ty()) {
                    return Err("await_timeout timeout_ms must be Integer".into());
                }
            }
            Some(Ty::Option(inner))
        }
        "cancel" => {
            let task = check(0, None)?;
            if !matches!(task, Ty::Task(_)) {
                return Err("cancel expects a Task<T> handle".into());
            }
            None
        }
        "task_cancelled" => Some(Ty::Bool),
        _ => return Err(format!("unknown async builtin {kind}").into()),
    };
    match mode {
        CallMode::Discard => {
            if out_ty.is_some() {
                return Err(format!("call to {kind} returns a value; bind it").into());
            }
        }
        CallMode::Bind { name, ty, mutable } => {
            let out = out_ty.ok_or_else(|| format!("procedure {kind} has no result"))?;
            if !kind_compatible(&out, ty) || !kind_compatible(ty, &out) || ty.array() {
                return Err(format!("type mismatch binding result of {kind}").into());
            }
            if vars.contains_key(name) {
                return Err(format!("duplicate local {name}").into());
            }
            vars.insert(name.clone(), (ty.clone(), *mutable));
        }
        CallMode::Assign { name } => {
            let out = out_ty.ok_or_else(|| format!("procedure {kind} has no result"))?;
            let (target_ty, mutable) = vars
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unknown variable {name}"))?;
            if !mutable {
                return Err(format!("cannot assign to immutable {name}").into());
            }
            if !kind_compatible(&out, &target_ty) || !kind_compatible(&target_ty, &out) {
                return Err(format!("type mismatch assigning result of {kind}").into());
            }
        }
    }
    Ok(())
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
    used_effects: &mut BTreeSet<String>,
    out: Option<&Ty>,
    loop_depth: usize,
    test_effects: Option<&BTreeSet<String>>,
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
                let actual = check_expr(init, &env, ctx, &Map::new(), false, false, Some(ty))?;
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
                let actual = check_expr(
                    value,
                    &env,
                    ctx,
                    &Map::new(),
                    false,
                    false,
                    Some(&target_ty),
                )?;
                if !kind_compatible(&actual, &target_ty) || actual.array() {
                    return Err(format!("type mismatch in assignment to {name}").into());
                }
                collect_array_names(value, &env, used_arrays);
            }
            Stmt::IndexAssign {
                array,
                index,
                value,
                ..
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
                let idx = check_expr(index, &env, ctx, &Map::new(), false, false, None)?;
                if !kind_compatible(&idx, &int_ty()) {
                    return Err("array index must be Integer".into());
                }
                let val = check_expr(value, &env, ctx, &Map::new(), false, false, Some(&elem))?;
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
                if check_expr(cond, &env, ctx, &Map::new(), false, false, Some(&Ty::Bool))?
                    != Ty::Bool
                {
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
                        used_effects,
                        out,
                        loop_depth,
                        test_effects,
                    )?;
                }
            }
            Stmt::Provide { bindings, body } => {
                let declared =
                    test_effects.ok_or("provide is only allowed inside test declarations")?;
                let mut seen = BTreeSet::new();
                let env = env_of(vars);
                for (effect, provider) in bindings {
                    if !registry::is_known_effect(effect) {
                        return Err(format!("unknown effect {effect} in provide").into());
                    }
                    if !declared.contains(effect) {
                        return Err(format!(
                            "provide for effect {effect} which is not listed in test effects"
                        )
                        .into());
                    }
                    if !seen.insert(effect.clone()) {
                        return Err(format!("duplicate provider for effect {effect}").into());
                    }
                    let expected = crate::testing::provider_type_for_effect(effect)
                        .ok_or_else(|| format!("effect {effect} has no built-in provider"))?;
                    let actual = check_expr(
                        provider,
                        &env,
                        ctx,
                        &Map::new(),
                        false,
                        false,
                        Some(&expected),
                    )?;
                    if actual != expected {
                        return Err(format!(
                            "provider for effect {effect} has type {}, expected {}",
                            registry::format_ty(&actual),
                            registry::format_ty(&expected)
                        )
                        .into());
                    }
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
                    used_effects,
                    out,
                    loop_depth,
                    test_effects,
                )?;
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                let env = env_of(vars);
                if check_expr(cond, &env, ctx, &Map::new(), false, false, Some(&Ty::Bool))?
                    != Ty::Bool
                {
                    return Err("while condition must be Bool".into());
                }
                collect_array_names(cond, &env, used_arrays);
                for inv in invariants {
                    if check_expr(inv, &env, ctx, &Map::new(), false, false, Some(&Ty::Bool))?
                        != Ty::Bool
                    {
                        return Err("loop invariant must be Bool".into());
                    }
                    collect_array_names(inv, &env, used_arrays);
                }
                for dec in decreases {
                    if !kind_compatible(
                        &check_expr(dec, &env, ctx, &Map::new(), false, false, None)?,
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
                    used_effects,
                    out,
                    loop_depth + 1,
                    test_effects,
                )?;
            }
            Stmt::Assert(cond, _, _) => {
                let env = env_of(vars);
                if check_expr(cond, &env, ctx, &Map::new(), false, false, Some(&Ty::Bool))?
                    != Ty::Bool
                {
                    return Err("assert condition must be Bool".into());
                }
                collect_array_names(cond, &env, used_arrays);
            }
            Stmt::Return(value) => {
                let env = env_of(vars);
                match (out, value) {
                    (Some(ty), Some(value)) => {
                        let actual =
                            check_expr(value, &env, ctx, &Map::new(), false, false, Some(ty))?;
                        if !kind_compatible(&actual, ty) {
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
                    used_effects,
                    out,
                    loop_depth,
                    test_effects,
                )?;
            }
            Stmt::Break | Stmt::Continue => {
                if loop_depth == 0 {
                    return Err("break/continue outside loop".into());
                }
            }
            Stmt::Call { proc, args, mode } => {
                if let Some(kind) = async_builtin_kind(proc) {
                    let env = env_of(vars);
                    check_async_call(
                        kind,
                        args,
                        mode,
                        vars,
                        &env,
                        ctx,
                        used_arrays,
                        used_effects,
                    )?;
                    continue;
                }
                if let Some((arg_types, out_ty, effect)) = registry::builtin_proc(proc) {
                    let env = env_of(vars);
                    if args.len() != arg_types.len() {
                        return Err(format!("wrong arity in call to {proc}").into());
                    }
                    for (arg, pty) in args.iter().zip(&arg_types) {
                        let actual =
                            check_expr(arg, &env, ctx, &Map::new(), false, false, Some(pty))?;
                        if !kind_compatible(&actual, pty) || (actual.array() && !matches!(pty, Ty::View(_))) {
                            return Err(format!("type error in call to {proc}").into());
                        }
                        collect_array_names(arg, &env, used_arrays);
                    }
                    if let Some(effect) = effect {
                        used_effects.insert(effect.to_string());
                    }
                    match mode {
                        CallMode::Discard => {
                            if out_ty.is_some() {
                                return Err(
                                    format!("call to {proc} returns a value; bind it").into()
                                );
                            }
                        }
                        CallMode::Bind { name, ty, mutable } => {
                            let out = out_ty
                                .as_ref()
                                .ok_or_else(|| format!("procedure {proc} has no result"))?;
                            if !kind_compatible(out, ty) || ty.array() {
                                return Err(
                                    format!("type mismatch binding result of {proc}").into()
                                );
                            }
                            if vars.contains_key(name) {
                                return Err(format!("duplicate local {name}").into());
                            }
                            vars.insert(name.clone(), (ty.clone(), *mutable));
                        }
                        CallMode::Assign { name } => {
                            let out = out_ty
                                .as_ref()
                                .ok_or_else(|| format!("procedure {proc} has no result"))?;
                            let (target_ty, mutable) = vars
                                .get(name)
                                .cloned()
                                .ok_or_else(|| format!("unknown variable {name}"))?;
                            if !mutable {
                                return Err(format!("cannot assign to immutable {name}").into());
                            }
                            if !kind_compatible(out, &target_ty) || target_ty.array() {
                                return Err(
                                    format!("type mismatch assigning result of {proc}").into()
                                );
                            }
                        }
                    }
                    continue;
                }
                let callee = procs
                    .get(proc)
                    .ok_or_else(|| format!("unknown procedure {proc}"))?;
                if args.len() != callee.args.len() {
                    return Err(format!("wrong arity in call to {proc}").into());
                }
                used_effects.extend(callee.effects.iter().cloned());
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
                        let actual =
                            check_expr(arg, &env, ctx, &Map::new(), false, false, Some(pty))?;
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
                        let actual =
                            check_expr(arg, &env, ctx, &Map::new(), false, false, Some(pty))?;
                        if !kind_compatible(&actual, pty) || (actual.array() && !matches!(pty, Ty::View(_))) {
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
            Stmt::Spawn {
                name,
                ty,
                mutable,
                proc: callee_name,
                args,
            } => {
                if async_builtin_kind(callee_name).is_some() {
                    return Err(format!("{callee_name} cannot be a spawn target").into());
                }
                let callee = procs
                    .get(callee_name)
                    .ok_or_else(|| format!("unknown procedure {callee_name} for spawn"))?;
                if callee.external {
                    return Err("extern procedure cannot be spawned".into());
                }
                if !callee.reads.is_empty() || !callee.modifies.is_empty() {
                    return Err(format!(
                        "spawn target {callee_name} must not declare reads or modifies (tasks share no mutable state)"
                    )
                    .into());
                }
                if args.len() != callee.args.len() {
                    return Err(format!("wrong arity in spawn of {callee_name}").into());
                }
                used_effects.insert("async".to_string());
                used_effects.extend(callee.effects.iter().cloned());
                let env = env_of(vars);
                for ((formal, pty), arg) in callee.args.iter().zip(args) {
                    if matches!(pty, Ty::Array(_) | Ty::Slice(_)) {
                        return Err(format!(
                            "spawn target {callee_name} parameter {formal} cannot be an array or slice"
                        )
                        .into());
                    }
                    let actual = check_expr(arg, &env, ctx, &Map::new(), false, false, Some(pty))?;
                    if !kind_compatible(&actual, pty) || (actual.array() && !matches!(pty, Ty::View(_))) {
                        return Err(format!("type error in spawn argument {formal}").into());
                    }
                    collect_array_names(arg, &env, used_arrays);
                }
                match (&callee.out, name, ty) {
                    (Some(out_ty), Some(var), Some(var_ty)) => {
                        let expected = Ty::Task(Box::new(out_ty.clone()));
                        if !kind_compatible(var_ty, &expected) || !kind_compatible(&expected, var_ty)
                        {
                            return Err(format!(
                                "spawn binding type must be Task<{}>",
                                registry::format_ty(out_ty)
                            )
                            .into());
                        }
                        if vars.contains_key(var) {
                            return Err(format!("duplicate local {var}").into());
                        }
                        vars.insert(var.clone(), (var_ty.clone(), *mutable));
                    }
                    (None, Some(_), _) => {
                        return Err(format!(
                            "spawn target {callee_name} has no result; omit the Task binding"
                        )
                        .into());
                    }
                    (None, None, None) => {}
                    (Some(_), None, None) => {}
                    _ => return Err("malformed spawn binding".into()),
                }
            }
        }
    }
    Ok(())
}

fn concurrent_ty_ok(actual: &Ty, expected: &Ty) -> bool {
    kind_compatible(actual, expected) && kind_compatible(expected, actual)
}

fn validate_concurrent(
    decl: &ConcurrentDecl,
    funs: &Map<String, Fun>,
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
) -> R<()> {
    let ctx = TypeCtx {
        funs,
        records,
        enums,
        compared: RefCell::new(BTreeSet::new()),
    };
    let name = &decl.name;
    let state = decl.state.clone();
    let mut env_state: Map<String, Ty> = Map::new();
    env_state.insert("state".into(), state.clone());
    let check_pred = |expr: &E, allow_old: bool, what: &str| -> R<()> {
        let ty = check_expr(
            expr,
            &env_state,
            &ctx,
            &Map::new(),
            allow_old,
            true,
            Some(&Ty::Bool),
        )?;
        if ty != Ty::Bool {
            return Err(format!("{name}: {what} must be Bool").into());
        }
        Ok(())
    };
    let init = funs
        .get(&decl.init)
        .ok_or_else(|| format!("{name}: unknown init function {}", decl.init))?;
    if !init.args.is_empty() {
        return Err(format!("{name}: init function {} must take no arguments", decl.init).into());
    }
    if !concurrent_ty_ok(&init.out, &state) {
        return Err(format!("{name}: init function {} must return state type", decl.init).into());
    }
    if init.body.is_none() {
        return Err(format!(
            "{name}: init function {} requires an explicit body",
            decl.init
        )
        .into());
    }
    for inv in &decl.invariants {
        check_pred(inv, false, "invariant")?;
    }
    if let Some(term) = &decl.terminal {
        check_pred(term, false, "terminal")?;
    }
    if decl.tasks.is_empty() {
        return Err(format!("{name}: concurrent requires at least one task").into());
    }
    let mut task_names = BTreeSet::new();
    let mut action_names = BTreeSet::new();
    let abstract_enabled = decl.abstract_ty.is_some()
        || decl.abstract_init.is_some()
        || decl.relation.is_some()
        || decl
            .tasks
            .iter()
            .any(|t| t.actions.iter().any(|a| a.maps.is_some()));
    if abstract_enabled
        && (decl.abstract_ty.is_none() || decl.abstract_init.is_none() || decl.relation.is_none())
    {
        return Err(format!(
            "{name}: abstract, abstract_init and relation must be declared together"
        )
        .into());
    }
    let mut abstract_ty: Option<Ty> = None;
    if let Some(ty) = &decl.abstract_ty {
        let init_name = decl.abstract_init.as_ref().expect("checked");
        let ainit = funs
            .get(init_name)
            .ok_or_else(|| format!("{name}: unknown abstract_init function {init_name}"))?;
        if !ainit.args.is_empty() {
            return Err(format!("{name}: abstract_init {init_name} must take no arguments").into());
        }
        if !concurrent_ty_ok(&ainit.out, ty) {
            return Err(
                format!("{name}: abstract_init {init_name} must return the abstract type").into(),
            );
        }
        if ainit.body.is_none() {
            return Err(
                format!("{name}: abstract_init {init_name} requires an explicit body").into(),
            );
        }
        let rel_name = decl.relation.as_ref().expect("checked");
        let rel = funs
            .get(rel_name)
            .ok_or_else(|| format!("{name}: unknown relation function {rel_name}"))?;
        if rel.args.len() != 2
            || !concurrent_ty_ok(&rel.args[0].1, &state)
            || !concurrent_ty_ok(&rel.args[1].1, ty)
            || rel.out != Ty::Bool
        {
            return Err(format!(
                "{name}: relation {rel_name} must have signature (state, abstract) -> Bool"
            )
            .into());
        }
        if rel.body.is_none() {
            return Err(format!("{name}: relation {rel_name} requires an explicit body").into());
        }
        abstract_ty = Some(ty.clone());
    }
    for task in &decl.tasks {
        if !task_names.insert(task.name.clone()) {
            return Err(format!("{name}: duplicate task {}", task.name).into());
        }
        if task.actions.is_empty() {
            return Err(format!("{name}: task {} requires at least one action", task.name).into());
        }
        if let Some(rely) = &task.rely {
            check_pred(rely, true, &format!("rely of task {}", task.name))?;
        }
        if let Some(guarantee) = &task.guarantee {
            check_pred(guarantee, true, &format!("guarantee of task {}", task.name))?;
        }
        for action in &task.actions {
            if !action_names.insert(action.func.clone()) {
                return Err(
                    format!("{name}: action {} belongs to multiple tasks", action.func).into(),
                );
            }
            let f = funs
                .get(&action.func)
                .ok_or_else(|| format!("{name}: unknown action function {}", action.func))?;
            if f.args.len() != 1
                || !concurrent_ty_ok(&f.args[0].1, &state)
                || !concurrent_ty_ok(&f.out, &state)
            {
                return Err(format!(
                    "{name}: action {} must have signature (state) -> state",
                    action.func
                )
                .into());
            }
            if f.body.is_none() {
                return Err(
                    format!("{name}: action {} requires an explicit body", action.func).into(),
                );
            }
            match (&action.maps, &abstract_ty) {
                (Some(maps), Some(abstract_ty)) => {
                    if maps != "stutter" {
                        let g = funs.get(maps).ok_or_else(|| {
                            format!("{name}: unknown abstract action {maps} for {}", action.func)
                        })?;
                        if g.args.len() != 1
                            || !concurrent_ty_ok(&g.args[0].1, abstract_ty)
                            || !concurrent_ty_ok(&g.out, abstract_ty)
                        {
                            return Err(format!(
                                "{name}: abstract action {maps} must have signature (abstract) -> abstract"
                            )
                            .into());
                        }
                        if g.body.is_none() {
                            return Err(format!(
                                "{name}: abstract action {maps} requires an explicit body"
                            )
                            .into());
                        }
                    }
                }
                (Some(_), None) => {
                    return Err(format!(
                        "{name}: action {} declares maps without an abstract spec",
                        action.func
                    )
                    .into());
                }
                (None, Some(_)) => {
                    return Err(format!(
                        "{name}: action {} must declare maps abstract_action or maps stutter",
                        action.func
                    )
                    .into());
                }
                (None, None) => {}
            }
        }
    }
    let any_rely = decl.tasks.iter().any(|t| t.rely.is_some());
    if any_rely {
        if decl.tasks.len() < 2 {
            return Err(format!("{name}: rely-guarantee requires at least two tasks").into());
        }
        for task in &decl.tasks {
            if task.rely.is_some() {
                for other in &decl.tasks {
                    if other.name != task.name && other.guarantee.is_none() {
                        return Err(format!(
                            "{name}: task {} must declare guarantee because task {} declares rely",
                            other.name, task.name
                        )
                        .into());
                    }
                }
            }
        }
    }
    let mut live_names = BTreeSet::new();
    for live in &decl.liveness {
        if !live_names.insert(live.name.clone()) {
            return Err(format!("{name}: duplicate liveness {}", live.name).into());
        }
        let fair = decl
            .tasks
            .iter()
            .find(|t| t.name == live.fairness)
            .ok_or_else(|| format!("{name}: unknown fairness task {}", live.fairness))?;
        if fair.environment {
            return Err(format!(
                "{name}: liveness {} cannot rely on fairness of environment task {}",
                live.name, live.fairness
            )
            .into());
        }
        check_pred(&live.from, false, &format!("liveness {} from", live.name))?;
        check_pred(&live.to, false, &format!("liveness {} to", live.name))?;
        let mty = check_expr(
            &live.measure,
            &env_state,
            &ctx,
            &Map::new(),
            false,
            true,
            Some(&int_ty()),
        )?;
        if !kind_compatible(&mty, &int_ty()) {
            return Err(format!("{name}: liveness {} measure must be Integer", live.name).into());
        }
    }
    Ok(())
}

fn typecheck_module_collect(
    module: &Module,
    all_errors: bool,
) -> (Vec<Diagnostic>, BTreeSet<String>) {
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
    let records: Map<String, RecordDecl> = all_records_map(module);
    let enums: Map<String, EnumDecl> = builtin_enums_map(module);
    let mut errors: Vec<Diagnostic> = Vec::new();
    for rec in &module.records {
        for (field, ty) in &rec.fields {
            if contains_view(ty) {
                errors.push(locate_type(Diagnostic::new(Kind::Type, format!("{}: field {field} cannot have view type (views are only allowed as parameters, results and locals)", rec.name)), &rec.loc, &rec.name));
            }
        }
    }
    for decl in &module.enums {
        for (variant, payload) in &decl.variants {
            for ty in payload {
                if contains_view(ty) {
                    errors.push(locate_type(Diagnostic::new(Kind::Type, format!("{}: variant {variant} cannot carry a view type", decl.name)), &decl.loc, &decl.name));
                }
            }
        }
    }
    for (name, ty) in &module.aliases {
        if contains_view(ty) {
            errors.push(Diagnostic::new(Kind::Type, format!("type alias {name} cannot be a view type")));
        }
    }
    for c in &module.consts {
        if contains_view(&c.ty) {
            errors.push(Diagnostic::new(Kind::Type, format!("const {} cannot have view type", c.name)));
        }
    }
    for f in &module.funs {
        for (_, ty) in &f.args {
            if nested_view_inside(ty) {
                errors.push(locate_type(Diagnostic::new(Kind::Type, format!("{}: nested view types are not supported (only top-level view T)", f.name)), &f.loc, &f.name));
            }
        }
        if nested_view_inside(&f.out) {
            errors.push(locate_type(Diagnostic::new(Kind::Type, format!("{}: nested view types are not supported (only top-level view T)", f.name)), &f.loc, &f.name));
        }
    }
    for p in &module.procs {
        for (_, ty) in &p.args {
            if nested_view_inside(ty) {
                errors.push(locate_type(Diagnostic::new(Kind::Type, format!("{}: nested view types are not supported (only top-level view T)", p.name)), &p.loc, &p.name));
            }
            if p.external && matches!(ty, Ty::View(_)) {
                errors.push(locate_type(Diagnostic::new(Kind::Type, format!("{}: extern proc cannot use view types", p.name)), &p.loc, &p.name));
            }
        }
        if let Some(ty) = &p.out {
            if nested_view_inside(ty) {
                errors.push(locate_type(Diagnostic::new(Kind::Type, format!("{}: nested view types are not supported (only top-level view T)", p.name)), &p.loc, &p.name));
            }
            if p.external && matches!(ty, Ty::View(_)) {
                errors.push(locate_type(Diagnostic::new(Kind::Type, format!("{}: extern proc cannot return a view", p.name)), &p.loc, &p.name));
            }
        }
    }
    if !errors.is_empty() {
        return (errors, BTreeSet::new());
    }
    macro_rules! record {
        ($result:expr, $loc:expr, $symbol:expr) => {{
            let result: R<()> = $result;
            if let Err(error) = result {
                let located = locate_type(error, $loc, $symbol);
                let fatal = matches!(located.kind, Kind::Budget | Kind::Internal);
                errors.push(located);
                if !all_errors || fatal {
                    return (errors, BTreeSet::new());
                }
            }
        }};
    }
    for rec in &module.records {
        record!(
            (|| -> R<()> {
                if rec.fields.is_empty() {
                    return Err(format!("{}: record must have at least one field", rec.name).into());
                }
                Ok(())
            })(),
            &rec.loc,
            &rec.name
        );
    }
    for decl in &module.enums {
        record!(
            (|| -> R<()> {
                if decl.variants.is_empty() {
                    return Err(
                        format!("{}: enum must have at least one variant", decl.name).into(),
                    );
                }
                Ok(())
            })(),
            &decl.loc,
            &decl.name
        );
    }
    for p in &module.procs {
        record!(
            (|| -> R<()> {
                for effect in &p.effects {
                    if !registry::is_known_effect(effect) {
                        return Err(format!("{}: unknown effect {effect}", p.name).into());
                    }
                }
                Ok(())
            })(),
            &p.loc,
            &p.name
        );
    }
    let ctx = TypeCtx {
        funs: &funs,
        records: &records,
        enums: &enums,
        compared: RefCell::new(BTreeSet::new()),
    };
    for rec in &module.records {
        record!(
            (|| -> R<()> {
                let env: Map<String, Ty> = rec.fields.iter().cloned().collect();
                for inv in &rec.invariants {
                    if check_expr(inv, &env, &ctx, &Map::new(), false, true, Some(&Ty::Bool))?
                        != Ty::Bool
                    {
                        return Err(format!("{}: record invariant must be Bool", rec.name).into());
                    }
                }
                Ok(())
            })(),
            &rec.loc,
            &rec.name
        );
    }
    for decl in &module.concurrents {
        record!(
            validate_concurrent(decl, &funs, &records, &enums),
            &decl.loc,
            &decl.name
        );
    }
    fn unsupported_entry_ty(t: &Ty) -> bool {
        matches!(
            t,
            Ty::Record(_)
                | Ty::Enum(_)
                | Ty::Option(_)
                | Ty::Result(..)
                | Ty::Slice(_)
                | Ty::List(_)
                | Ty::Map(..)
                | Ty::Set(_)
                | Ty::Task(_)
                | Ty::Channel(_)
        )
    }
    for f in &module.funs {
        record!(
            (|| -> R<()> {
                if f.entry
                    && (unsupported_entry_ty(&f.out)
                        || f.args.iter().any(|(_, t)| unsupported_entry_ty(t)))
                {
                    return Err(format!(
                        "{}: record/enum entry parameters and results are not supported in this slice",
                        f.name
                    )
                    .into());
                }
                Ok(())
            })(),
            &f.loc,
            &f.name
        );
        let env: Map<String, Ty> = f.args.iter().cloned().collect();
        record!(
            (|| -> R<()> {
                if check_expr(&f.p, &env, &ctx, &Map::new(), false, false, Some(&Ty::Bool))?
                    != Ty::Bool
                {
                    return Err(format!("{}: require must be Bool", f.name).into());
                }
                Ok(())
            })(),
            &f.loc,
            &f.name
        );
        let mut qenv = env.clone();
        qenv.insert("result".into(), f.out.clone());
        record!(
            (|| -> R<()> {
                if check_expr(&f.q, &qenv, &ctx, &Map::new(), false, true, Some(&Ty::Bool))?
                    != Ty::Bool
                {
                    return Err(format!("{}: ensure must be Bool", f.name).into());
                }
                Ok(())
            })(),
            &f.loc,
            &f.name
        );
        match f.body.as_ref() {
            Some(body) => record!(
                (|| -> R<()> {
                    let actual =
                        check_expr(body, &env, &ctx, &Map::new(), false, false, Some(&f.out))?;
                    if !kind_compatible(&actual, &f.out) {
                        return Err(format!("{}: body type mismatch", f.name).into());
                    }
                    Ok(())
                })(),
                &f.loc,
                &f.name
            ),
            None => record!(
                Err(format!("{}: explicit body required in stage 4", f.name).into()),
                &f.loc,
                &f.name
            ),
        }
        if let Some(dec) = &f.decreases {
            record!(
                (|| -> R<()> {
                    if !kind_compatible(
                        &check_expr(dec, &env, &ctx, &Map::new(), false, false, None)?,
                        &int_ty(),
                    ) {
                        return Err(format!("{}: decreases must be Integer", f.name).into());
                    }
                    Ok(())
                })(),
                &f.loc,
                &f.name
            );
        }
    }
    for p in &module.procs {
        record!(
            (|| -> R<()> {
                if p.external && p.args.len() > 8 {
                    return Err(format!(
                        "{}: extern proc supports at most 8 parameters in this slice",
                        p.name
                    )
                    .into());
                }
                if p.external && p.entry {
                    return Err(format!("{}: entry cannot be extern", p.name).into());
                }
                if p.entry
                    && (p.out.as_ref().is_some_and(unsupported_entry_ty)
                        || p.args.iter().any(|(_, t)| unsupported_entry_ty(t)))
                {
                    return Err(format!(
                        "{}: record/enum entry parameters and results are not supported in this slice",
                        p.name
                    )
                    .into());
                }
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
                    return Err(
                        format!("{}: array results are not supported in stage 4", p.name).into(),
                    );
                }
                Ok(())
            })(),
            &p.loc,
            &p.name
        );
        let env: Map<String, Ty> = p.args.iter().cloned().collect();
        let array_params: Vec<String> = p
            .args
            .iter()
            .filter(|(_, t)| t.array())
            .map(|(n, _)| n.clone())
            .collect();
        record!(
            (|| -> R<()> {
                if check_expr(&p.p, &env, &ctx, &Map::new(), false, false, Some(&Ty::Bool))?
                    != Ty::Bool
                {
                    return Err(format!("{}: require must be Bool", p.name).into());
                }
                Ok(())
            })(),
            &p.loc,
            &p.name
        );
        let mut qenv = env.clone();
        if let Some(t) = &p.out {
            qenv.insert("result".into(), t.clone());
        }
        record!(
            (|| -> R<()> {
                if check_expr(&p.q, &qenv, &ctx, &Map::new(), true, true, Some(&Ty::Bool))?
                    != Ty::Bool
                {
                    return Err(format!("{}: ensure must be Bool", p.name).into());
                }
                Ok(())
            })(),
            &p.loc,
            &p.name
        );
        if let Some(dec) = &p.decreases {
            record!(
                (|| -> R<()> {
                    if !kind_compatible(
                        &check_expr(dec, &env, &ctx, &Map::new(), false, false, None)?,
                        &int_ty(),
                    ) {
                        return Err(format!("{}: decreases must be Integer", p.name).into());
                    }
                    Ok(())
                })(),
                &p.loc,
                &p.name
            );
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
        let mut used_effects = BTreeSet::new();
        if !p.external {
            let body_errors = typecheck_proc_body(
                p,
                &mut vars,
                &array_params,
                &ctx,
                &procs,
                &mut used_arrays,
                &mut used_effects,
            );
            if let Err(error) = body_errors {
                let located = locate_type(error, &p.loc, &p.name);
                let fatal = matches!(located.kind, Kind::Budget | Kind::Internal);
                errors.push(located);
                if !all_errors || fatal {
                    return (errors, ctx.compared.borrow().clone());
                }
            }
        }
        for name in used_arrays {
            if array_params.contains(&name)
                && !p.reads.contains(&name)
                && !p.modifies.contains(&name)
            {
                record!(
                    Err(format!(
                        "{}: array {name} must be listed in reads or modifies",
                        p.name
                    )
                    .into()),
                    &p.loc,
                    &p.name
                );
            }
        }
        for effect in used_effects {
            if !p.effects.contains(&effect) {
                record!(
                    Err(format!(
                        "{}: effect {effect} is used but not declared; add effects {effect}",
                        p.name
                    )
                    .into()),
                    &p.loc,
                    &p.name
                );
            }
        }
    }
    for test in &module.tests {
        record!(
            (|| -> R<()> {
                let mut declared = BTreeSet::new();
                for effect in &test.effects {
                    if !registry::is_known_effect(effect) {
                        return Err(format!("{}: unknown effect {effect}", test.name).into());
                    }
                    if !declared.insert(effect.clone()) {
                        return Err(format!("{}: duplicate effect {effect}", test.name).into());
                    }
                }
                let mut vars: Map<String, (Ty, bool)> = Map::new();
                let mut used_arrays = BTreeSet::new();
                let mut used_effects = BTreeSet::new();
                check_stmts(
                    &test.body,
                    &mut vars,
                    &[],
                    &[],
                    &ctx,
                    &procs,
                    &mut used_arrays,
                    &mut used_effects,
                    None,
                    0,
                    Some(&declared),
                )?;
                for effect in used_effects {
                    if !declared.contains(&effect) {
                        return Err(format!(
                            "{}: effect {effect} is used but not declared in test; add effects {effect}",
                            test.name
                        )
                        .into());
                    }
                }
                Ok(())
            })(),
            &test.loc,
            &test.name
        );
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
        let (op, _) = split_node_id(x.0.as_str());
        if let Some(name) = op.strip_prefix('@')
            && !registry::is_builtin_function(name)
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
            record!(
                Err(format!("{}: recursive call requires decreases", p.name).into()),
                &p.loc,
                &p.name
            );
        }
        calls.remove(&p.name);
        graph.insert(p.name.clone(), calls);
    }
    let mut visiting = BTreeSet::new();
    let mut done = BTreeSet::new();
    for p in &module.procs {
        record!(
            visit(&p.name, &graph, &mut visiting, &mut done),
            &p.loc,
            &p.name
        );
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
            record!(
                Err(format!("{}: recursive call requires decreases", f.name).into()),
                &f.loc,
                &f.name
            );
        }
        calls.remove(&f.name);
        fun_graph.insert(f.name.clone(), calls);
    }
    let mut visiting = BTreeSet::new();
    let mut done = BTreeSet::new();
    for f in &module.funs {
        record!(
            visit(&f.name, &fun_graph, &mut visiting, &mut done),
            &f.loc,
            &f.name
        );
    }
    record!(
        validate_services(module, &funs, &procs, &records, &enums),
        &Loc::default(),
        ""
    );
    errors.extend(crate::ownership::check_module(module));
    (errors, ctx.compared.into_inner())
}

pub(super) fn typecheck_module_errors(module: &Module) -> Vec<Diagnostic> {
    typecheck_module_collect(module, true).0
}

pub(super) fn typecheck_module(module: &Module) -> R<()> {
    let errors = typecheck_module_collect(module, false).0;
    match errors.first().cloned() {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

fn typecheck_proc_body(
    p: &Proc,
    vars: &mut Map<String, (Ty, bool)>,
    array_params: &[String],
    ctx: &TypeCtx<'_>,
    procs: &Map<String, Proc>,
    used_arrays: &mut BTreeSet<String>,
    used_effects: &mut BTreeSet<String>,
) -> R<()> {
    check_stmts(
        &p.body,
        vars,
        array_params,
        &p.modifies,
        ctx,
        procs,
        used_arrays,
        used_effects,
        p.out.as_ref(),
        0,
        None,
    )
}

fn service_ty_supported(
    ty: &Ty,
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
    seen: &mut BTreeSet<String>,
) -> bool {
    match ty {
        Ty::View(inner) => value_equality_supported(inner, &TypeCtx { funs: &Map::new(), records, enums, compared: RefCell::new(BTreeSet::new()) }),
        Ty::Bool | Ty::Int(..) | Ty::Text | Ty::Bytes => true,
        Ty::Array(_) | Ty::Slice(_) => false,
        Ty::Record(name) => {
            let key = format!("r:{name}");
            if !seen.insert(key.clone()) {
                return true;
            }
            let ok = records.get(name).is_some_and(|rec| {
                rec.fields
                    .iter()
                    .all(|(_, ft)| service_ty_supported(ft, records, enums, seen))
            });
            seen.remove(&key);
            ok
        }
        Ty::Enum(name) => {
            let key = format!("e:{name}");
            if !seen.insert(key.clone()) {
                return true;
            }
            let ok = enums.get(name).is_some_and(|decl| {
                decl.variants.iter().all(|(_, payload)| {
                    payload
                        .iter()
                        .all(|pt| service_ty_supported(pt, records, enums, seen))
                })
            });
            seen.remove(&key);
            ok
        }
        Ty::Option(inner) => service_ty_supported(inner, records, enums, seen),
        Ty::Result(ok, err) => {
            service_ty_supported(ok, records, enums, seen)
                && service_ty_supported(err, records, enums, seen)
        }
        Ty::List(inner) => service_ty_supported(inner, records, enums, seen),
        Ty::Map(key, value) => {
            service_ty_supported(key, records, enums, seen)
                && service_ty_supported(value, records, enums, seen)
        }
        Ty::Set(inner) => service_ty_supported(inner, records, enums, seen),
        Ty::Task(_) | Ty::Channel(_) => false,
    }
}

fn validate_services(
    module: &Module,
    funs: &Map<String, Fun>,
    procs: &Map<String, Proc>,
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
) -> R<()> {
    if module.services.len() > 1 {
        return Err(Diagnostic::new(
            Kind::Type,
            "at most one service declaration is supported in this slice",
        ));
    }
    if !module.services.is_empty()
        && (module.funs.iter().any(|f| f.entry) || module.procs.iter().any(|p| p.entry))
    {
        return Err(Diagnostic::new(
            Kind::Type,
            "service module cannot also declare entry fn/proc",
        ));
    }
    for service in &module.services {
        let check = (|| -> R<()> {
            let (args, out, pure) = if let Some(f) = funs.get(&service.handler) {
                (f.args.clone(), Some(f.out.clone()), true)
            } else if let Some(p) = procs.get(&service.handler) {
                let pure = !p.external
                    && p.effects.is_empty()
                    && p.modifies.is_empty()
                    && p.reads.is_empty();
                (p.args.clone(), p.out.clone(), pure)
            } else {
                return Err(format!("unknown handler {}", service.handler).into());
            };
            if !pure {
                return Err(format!(
                    "service handler {} must be a pure function or effect-free proc",
                    service.handler
                )
                .into());
            }
            if args.len() != 2 {
                return Err(format!(
                    "service handler {} must take (state, event)",
                    service.handler
                )
                .into());
            }
            if !matches!(service.key, Ty::Bool | Ty::Int(..) | Ty::Text) {
                return Err("service key must be Bool, Integer or Text".into());
            }
            let state_ty = &args[0].1;
            let state_record = match state_ty {
                Ty::Option(inner) => match inner.as_ref() {
                    Ty::Record(name) => Some(name.as_str()),
                    _ => None,
                },
                _ => None,
            };
            if state_record.is_none() {
                return Err("service state must be Option<StateRecord>".into());
            }
            let event_ty = &args[1].1;
            let mut seen = BTreeSet::new();
            if !service_ty_supported(state_ty, records, enums, &mut seen) {
                return Err("unsupported service state type (arrays and slices are not part of the service ABI)".into());
            }
            seen.clear();
            if !service_ty_supported(event_ty, records, enums, &mut seen) {
                return Err("unsupported service event type (arrays and slices are not part of the service ABI)".into());
            }
            let out = out.ok_or("service handler must return Transition")?;
            let Ty::Record(transition_name) = &out else {
                return Err("service handler must return a Transition record".into());
            };
            let transition = records
                .get(transition_name)
                .ok_or_else(|| format!("unknown transition record {transition_name}"))?;
            let state_field = transition
                .fields
                .iter()
                .find(|(name, _)| name == "state")
                .ok_or("transition record must have field state")?;
            if &state_field.1 != state_ty {
                return Err("transition.state must have the handler state type".into());
            }
            let effects_field = transition
                .fields
                .iter()
                .find(|(name, _)| name == "effects")
                .ok_or("transition record must have field effects")?;
            let Ty::List(effect_ty) = &effects_field.1 else {
                return Err("transition.effects must have type List<Effect>".into());
            };
            seen.clear();
            if !service_ty_supported(effect_ty, records, enums, &mut seen) {
                return Err(
                    "unsupported service effect type (arrays and slices are not part of the service ABI)"
                        .into(),
                );
            }
            if let Ty::Enum(effect_name) = effect_ty.as_ref()
                && let Some(decl) = enums.get(effect_name)
            {
                for (variant, payload) in &decl.variants {
                    if variant == "Reply" && !matches!(payload.as_slice(), [Ty::Text]) {
                        return Err("reserved effect Reply must have payload (Text)".into());
                    }
                    if variant == "HttpReply"
                        && !matches!(payload.as_slice(), [Ty::Int(..), Ty::Text])
                    {
                        return Err(
                            "reserved effect HttpReply must have payload (Integer, Text)".into(),
                        );
                    }
                }
            }
            Ok(())
        })();
        check.map_err(|e| locate_type(e, &service.loc, &service.name))?;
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
        _ => "true".into(),
    }
}

fn ty_key(ty: &Ty) -> String {
    match ty {
        Ty::View(inner) => ty_key(inner),
        Ty::Bool => "b".into(),
        Ty::Int(..) => "i".into(),
        Ty::Text => "s".into(),
        Ty::Bytes => "y".into(),
        Ty::Array(elem) | Ty::Slice(elem) => format!("a_{}", ty_key(elem)),
        Ty::Record(name) => format!("r_{name}"),
        Ty::Enum(name) => format!("e_{name}"),
        Ty::Option(inner) => format!("o_{}", ty_key(inner)),
        Ty::Result(ok, err) => format!("q_{}_{}", ty_key(ok), ty_key(err)),
        Ty::List(inner) => format!("l_{}", ty_key(inner)),
        Ty::Map(key, value) => format!("m_{}_{}", ty_key(key), ty_key(value)),
        Ty::Set(inner) => format!("st_{}", ty_key(inner)),
        Ty::Task(inner) => format!("t_{}", ty_key(inner)),
        Ty::Channel(inner) => format!("c_{}", ty_key(inner)),
    }
}

fn list_sort(elem: &Ty) -> String {
    format!("Lst_{}", ty_key(elem))
}
fn map_sort(key: &Ty, value: &Ty) -> String {
    format!("Map_{}_{}", ty_key(key), ty_key(value))
}
fn set_sort(elem: &Ty) -> String {
    format!("Set_{}", ty_key(elem))
}
fn list_fn(prefix: &str, elem: &Ty) -> String {
    format!("ax_list_{prefix}_{}", ty_key(elem))
}
fn map_fn(prefix: &str, key: &Ty, value: &Ty) -> String {
    format!("ax_map_{prefix}_{}_{}", ty_key(key), ty_key(value))
}
fn set_fn(prefix: &str, elem: &Ty) -> String {
    format!("ax_set_{prefix}_{}", ty_key(elem))
}
fn smt_enum_tag(name: &str, variant: &str) -> String {
    format!("v_{name}${variant}")
}
fn smt_enum_sel(name: &str, variant: &str, index: usize) -> String {
    format!("s_{name}${variant}${index}")
}

fn opt_key(inner: &Ty) -> String {
    ty_key(inner)
}
fn opt_tag(prefix: &str, inner: &Ty) -> String {
    format!("{prefix}_{}", opt_key(inner))
}
fn opt_sel(prefix: &str, inner: &Ty) -> String {
    format!("ax_{prefix}_{}", opt_key(inner))
}
fn res_key(ok: &Ty, err: &Ty) -> String {
    format!("{}_{}", ty_key(ok), ty_key(err))
}
fn res_tag(prefix: &str, ok: &Ty, err: &Ty) -> String {
    format!("{prefix}_{}", res_key(ok, err))
}
fn res_sel(prefix: &str, ok: &Ty, err: &Ty) -> String {
    format!("ax_{prefix}_{}", res_key(ok, err))
}
fn arr_key(elem: &Ty) -> String {
    ty_key(elem)
}

fn sort_of(ty: &Ty) -> R<String> {
    match ty {
        Ty::View(inner) => sort_of(inner),
        Ty::Bool => Ok("Bool".into()),
        Ty::Int(..) => Ok("Int".into()),
        Ty::Text => Ok("String".into()),
        Ty::Bytes => Ok("Bytes".into()),
        Ty::Record(name) => Ok(format!("R_{name}")),
        Ty::Enum(name) => Ok(format!("E_{name}")),
        Ty::Array(elem) | Ty::Slice(elem) => Ok(format!("Arr_{}", arr_key(elem))),
        Ty::Option(inner) => Ok(format!("Opt_{}", opt_key(inner))),
        Ty::Result(ok, err) => Ok(format!("Res_{}", res_key(ok, err))),
        Ty::List(inner) => Ok(list_sort(inner)),
        Ty::Map(key, value) => Ok(map_sort(key, value)),
        Ty::Set(elem) => Ok(format!("(Array {} Bool)", sort_of(elem)?)),
        Ty::Task(_) | Ty::Channel(_) => Ok("Int".into()),
    }
}

fn cmp_fn(ty: &Ty) -> String {
    format!("ax_cmp_{}", ty_key(ty))
}

fn smt_cmp_term(ty: &Ty, a: &str, b: &str) -> R<String> {
    match ty {
        Ty::Bool => Ok(format!("(ite {a} (ite {b} 0 1) (ite {b} (- 1) 0))")),
        Ty::Int(..) => Ok(format!("(ite (< {a} {b}) (- 1) (ite (> {a} {b}) 1 0))")),
        Ty::Text => Ok(format!(
            "(ite (str.< {a} {b}) (- 1) (ite (str.< {b} {a}) 1 0))"
        )),
        _ => Ok(format!("({} {a} {b})", cmp_fn(ty))),
    }
}

fn smt_lex_cmp(pairs: &[(Ty, String, String)]) -> R<String> {
    fn go(pairs: &[(Ty, String, String)], index: usize) -> R<String> {
        if index == pairs.len() {
            return Ok("0".into());
        }
        let (ty, a, b) = &pairs[index];
        let cmp = smt_cmp_term(ty, a, b)?;
        let rest = go(pairs, index + 1)?;
        let var = format!("c{index}");
        Ok(format!(
            "(let (({var} {cmp})) (ite (= {var} 0) {rest} {var}))"
        ))
    }
    go(pairs, 0)
}

fn smt_order_axioms(sort: &str, cmp: &str) -> String {
    format!(
        "(assert (forall ((a {sort}) (b {sort})) (or (= ({cmp} a b) (- 1)) (= ({cmp} a b) 0) (= ({cmp} a b) 1))))\n\
         (assert (forall ((a {sort}) (b {sort})) (= ({cmp} a b) (- ({cmp} b a)))))\n\
         (assert (forall ((a {sort}) (b {sort})) (= (= ({cmp} a b) 0) (= a b))))\n\
         (assert (forall ((a {sort}) (b {sort}) (c {sort})) (=> (and (<= ({cmp} a b) 0) (<= ({cmp} b c) 0)) (<= ({cmp} a c) 0))))\n"
    )
}

fn emit_cmp_define(
    ty: &Ty,
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
    emitted: &mut BTreeSet<String>,
    out: &mut String,
) -> R<()> {
    match ty {
        Ty::Bool
        | Ty::Int(..)
        | Ty::Text
        | Ty::Bytes
        | Ty::List(_)
        | Ty::Map(_, _)
        | Ty::Set(_)
        | Ty::Array(_)
        | Ty::Slice(_) => return Ok(()),
        _ => {}
    }
    let name = cmp_fn(ty);
    if !emitted.insert(name.clone()) {
        return Ok(());
    }
    let sort = sort_of(ty)?;
    let body = match ty {
        Ty::Record(rec_name) => {
            let rec = records
                .get(rec_name)
                .ok_or_else(|| format!("unknown record {rec_name}"))?;
            let mut pairs = Vec::new();
            for (field, fty) in &rec.fields {
                emit_cmp_define(fty, records, enums, emitted, out)?;
                pairs.push((
                    fty.clone(),
                    format!("(f_{rec_name}${field} a)"),
                    format!("(f_{rec_name}${field} b)"),
                ));
            }
            smt_lex_cmp(&pairs)?
        }
        Ty::Enum(enum_name) => {
            let decl = enums
                .get(enum_name)
                .ok_or_else(|| format!("unknown enum {enum_name}"))?;
            let tags: Vec<String> = decl
                .variants
                .iter()
                .map(|(variant, _)| smt_enum_tag(enum_name, variant))
                .collect();
            for (_, payload) in &decl.variants {
                for pty in payload {
                    emit_cmp_define(pty, records, enums, emitted, out)?;
                }
            }
            let mut payload_cmp = "0".to_string();
            for (variant, payload) in decl.variants.iter().rev() {
                if payload.is_empty() {
                    continue;
                }
                let mut pairs = Vec::new();
                for (index, pty) in payload.iter().enumerate() {
                    let sel = smt_enum_sel(enum_name, variant, index);
                    pairs.push((pty.clone(), format!("({sel} a)"), format!("({sel} b)")));
                }
                let arm = smt_lex_cmp(&pairs)?;
                let tag = smt_enum_tag(enum_name, variant);
                payload_cmp = format!("(ite ((_ is {tag}) a) {arm} {payload_cmp})");
            }
            if tags.len() <= 1 {
                payload_cmp
            } else {
                let rank = |term: &str| {
                    let last = tags.len() - 1;
                    let mut rank = last.to_string();
                    for (index, tag) in tags.iter().enumerate().rev().skip(1) {
                        rank = format!("(ite ((_ is {tag}) {term}) {index} {rank})");
                    }
                    rank
                };
                let ra = rank("a");
                let rb = rank("b");
                format!(
                    "(let ((ra {ra})) (let ((rb {rb})) (ite (< ra rb) (- 1) (ite (> ra rb) 1 {payload_cmp}))))"
                )
            }
        }
        Ty::Option(inner) => {
            emit_cmp_define(inner, records, enums, emitted, out)?;
            let none = opt_tag("none", inner);
            let sel = opt_sel("some", inner);
            let inner_cmp = smt_cmp_term(inner, &format!("({sel} a)"), &format!("({sel} b)"));
            match inner_cmp {
                Ok(inner_cmp) => format!(
                    "(ite ((_ is {none}) a) (ite ((_ is {none}) b) 0 (- 1)) (ite ((_ is {none}) b) 1 {inner_cmp}))"
                ),
                Err(error) => return Err(error),
            }
        }
        Ty::Result(ok, err) => {
            emit_cmp_define(ok, records, enums, emitted, out)?;
            emit_cmp_define(err, records, enums, emitted, out)?;
            let ok_tag = res_tag("ok", ok, err);
            let ok_sel = res_sel("ok", ok, err);
            let err_sel = res_sel("err", ok, err);
            let ok_cmp = smt_cmp_term(ok, &format!("({ok_sel} a)"), &format!("({ok_sel} b)"))?;
            let err_cmp = smt_cmp_term(err, &format!("({err_sel} a)"), &format!("({err_sel} b)"))?;
            format!(
                "(ite ((_ is {ok_tag}) a) (ite ((_ is {ok_tag}) b) {ok_cmp} (- 1)) (ite ((_ is {ok_tag}) b) 1 {err_cmp}))"
            )
        }
        _ => unreachable!(),
    };
    out.push_str(&format!(
        "(define-fun {name} ((a {sort}) (b {sort})) Int {body})\n"
    ));
    Ok(())
}

fn mark_cmp_needed(
    ty: &Ty,
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
    needed: &mut BTreeSet<String>,
) -> R<()> {
    if matches!(ty, Ty::Bool | Ty::Int(..) | Ty::Text | Ty::Task(_) | Ty::Channel(_)) {
        return Ok(());
    }
    if let Ty::View(inner) = ty {
        return mark_cmp_needed(inner, records, enums, needed);
    }
    if !needed.insert(ty_key(ty)) {
        return Ok(());
    }
    match ty {
        Ty::Record(name) => {
            let rec = records
                .get(name)
                .ok_or_else(|| format!("unknown record {name}"))?;
            for (_, fty) in &rec.fields {
                mark_cmp_needed(fty, records, enums, needed)?;
            }
        }
        Ty::Enum(name) => {
            let decl = enums
                .get(name)
                .ok_or_else(|| format!("unknown enum {name}"))?;
            for (_, payload) in &decl.variants {
                for pty in payload {
                    mark_cmp_needed(pty, records, enums, needed)?;
                }
            }
        }
        Ty::Option(inner) => mark_cmp_needed(inner, records, enums, needed)?,
        Ty::Result(ok, err) => {
            mark_cmp_needed(ok, records, enums, needed)?;
            mark_cmp_needed(err, records, enums, needed)?;
        }
        Ty::List(elem) => mark_cmp_needed(elem, records, enums, needed)?,
        Ty::Map(_, _) | Ty::Set(_) | Ty::Array(_) | Ty::Slice(_) | Ty::Bytes => {}
        Ty::Task(_) | Ty::Channel(_) => {}
        Ty::View(_) => {}
        Ty::Bool | Ty::Int(..) | Ty::Text => {}
    }
    Ok(())
}

fn emit_cmp_prelude(
    types: &[Ty],
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
    compared: &BTreeSet<String>,
    out: &mut String,
) -> R<()> {
    let mut needed = BTreeSet::new();
    for ty in types {
        if compared.contains(&ty_key(ty)) {
            mark_cmp_needed(ty, records, enums, &mut needed)?;
        }
    }
    if needed.is_empty() {
        return Ok(());
    }
    let mut opaque: Map<String, Ty> = Map::new();
    for ty in types {
        if needed.contains(&ty_key(ty)) {
            match ty {
                Ty::List(_) | Ty::Map(_, _) | Ty::Set(_) | Ty::Array(_) | Ty::Slice(_) | Ty::Bytes => {
                    opaque.entry(ty_key(ty)).or_insert_with(|| ty.clone());
                }
                _ => {}
            }
        }
    }
    for ty in opaque.values() {
        let sort = sort_of(ty)?;
        out.push_str(&format!(
            "(declare-fun {} ({sort} {sort}) Int)\n",
            cmp_fn(ty)
        ));
    }
    let mut emitted = BTreeSet::new();
    for ty in types {
        if needed.contains(&ty_key(ty)) {
            emit_cmp_define(ty, records, enums, &mut emitted, out)?;
        }
    }
    for ty in opaque.values() {
        let sort = sort_of(ty)?;
        let cmp = cmp_fn(ty);
        out.push_str(&smt_order_axioms(&sort, &cmp));
        match ty {
            Ty::List(elem) => {
                let empty = list_fn("empty", elem);
                let single = list_fn("singleton", elem);
                let prepend = list_fn("prepend", elem);
                let esort = sort_of(elem)?;
                let elem_cmp = smt_cmp_term(elem, "x", "y")?;
                out.push_str(&format!(
                    "(assert (forall ((l {sort})) (>= ({cmp} l {empty}) 0)))\n"
                ));
                out.push_str(&format!(
                    "(assert (forall ((x {esort})) (= ({single} x) ({prepend} x {empty}))))\n"
                ));
                out.push_str(&format!(
                    "(assert (forall ((x {esort}) (y {esort})) (= ({cmp} ({single} x) ({single} y)) {elem_cmp})))\n"
                ));
                out.push_str(&format!(
                    "(assert (forall ((x {esort}) (y {esort}) (l1 {sort}) (l2 {sort})) (= ({cmp} ({prepend} x l1) ({prepend} y l2)) (let ((c {elem_cmp})) (ite (= c 0) ({cmp} l1 l2) c)))))\n"
                ));
            }
            Ty::Map(key, value) => {
                let empty = map_fn("empty", key, value);
                out.push_str(&format!(
                    "(assert (forall ((m {sort})) (>= ({cmp} m {empty}) 0)))\n"
                ));
            }
            Ty::Set(elem) => {
                let empty = set_fn("empty", elem);
                out.push_str(&format!(
                    "(assert (forall ((s {sort})) (>= ({cmp} s {empty}) 0)))\n"
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

fn smt_string(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\"\""),
            '\\' => out.push_str("\\u{5c}"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                out.push_str(&format!("\\u{{{:x}}}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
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

#[derive(Clone)]
struct NetCache {
    results: String,
    present: String,
}

#[derive(Clone, Default)]
struct State {
    vars: Map<String, SVal>,
    arrays: Map<String, ArrVal>,
    net_cache: Option<NetCache>,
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
    obligation: OblKind,
    assumptions: Vec<String>,
    goal: String,
    sites: Vec<(u64, ProofKind)>,
}

#[derive(Clone)]
struct PendingSite {
    node_id: u64,
    kind: ProofKind,
    condition: String,
}

const SHORT_MIN_TEXT: &str = "-4611686018427387904";
const SHORT_MAX_TEXT: &str = "4611686018427387903";

fn short_range(term: &str) -> String {
    format!("(and (<= {SHORT_MIN_TEXT} {term}) (<= {term} {SHORT_MAX_TEXT}))")
}

fn short_range_all(terms: &[&str]) -> String {
    let mut out = "true".to_string();
    for term in terms {
        out = and_s(out, short_range(term));
    }
    out
}

#[derive(Clone)]
struct PendingProof {
    node_id: u64,
    kind: ProofKind,
    goal: String,
    guards: Vec<String>,
}

#[derive(Clone, Debug)]
struct ProofQuery {
    node_id: u64,
    kind: ProofKind,
    assumptions: Vec<String>,
    goal: String,
}

#[derive(Default)]
struct SmtBuilder {
    datatypes: String,
    extra_decls: BTreeSet<String>,
    decls: Map<String, String>,
    obligations: Vec<Check>,
    input_bindings: Vec<(String, String)>,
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
    fn slice_data(&mut self, elem: &Ty, base_data: &str, lo: &str, hi: &str) -> R<String> {
        let key = arr_key(elem);
        let data_sort = array_sort(elem)?;
        let name = format!("ax_slice_data_{key}");
        self.extra_decls.insert(format!(
            "(declare-fun {name} ({data_sort} Int Int) {data_sort})"
        ));
        Ok(format!("({name} {base_data} {lo} {hi})"))
    }
    fn obligation(
        &mut self,
        label: impl Into<String>,
        assumptions: &[String],
        goal: String,
        sites: Vec<(u64, ProofKind)>,
    ) {
        if goal == "true" {
            return;
        }
        let label = label.into();
        let obligation = classify_obligation(&label);
        self.obligations.push(Check {
            label,
            obligation,
            assumptions: assumptions
                .iter()
                .filter(|a| a.as_str() != "true")
                .cloned()
                .collect(),
            goal,
            sites,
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
    current_symbol: String,
    pending_sites: Vec<PendingSite>,
    pending_proofs: Vec<PendingProof>,
    proof_guards: Vec<String>,
    proof_queries: Vec<ProofQuery>,
    rec_assumptions: Vec<String>,
    invariant_stack: Vec<String>,
}

impl Vc<'_> {
    fn record_short_proof(
        &mut self,
        node_id: Option<u64>,
        bound: &Map<String, SVal>,
        kind: ProofKind,
        goal: String,
    ) {
        if !bound.is_empty() {
            return;
        }
        let Some(node_id) = node_id else {
            return;
        };
        self.pending_proofs.push(PendingProof {
            node_id,
            kind,
            goal,
            guards: self.proof_guards.clone(),
        });
    }

    fn flush_proofs(&mut self, assumptions: &[String]) {
        for pending in self.pending_proofs.drain(..) {
            let mut all = assumptions.to_vec();
            all.extend(pending.guards);
            let mut seen = BTreeSet::new();
            all.retain(|item| seen.insert(item.clone()));
            self.proof_queries.push(ProofQuery {
                node_id: pending.node_id,
                kind: pending.kind,
                assumptions: all,
                goal: pending.goal,
            });
        }
    }

    fn take_sites(&mut self, goal: &str) -> Vec<(u64, ProofKind)> {
        let mut taken = Vec::new();
        self.pending_sites.retain(|site| {
            if goal.contains(&site.condition) {
                taken.push((site.node_id, site.kind));
                false
            } else {
                true
            }
        });
        taken.sort();
        taken.dedup();
        taken
    }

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
            let guarded = if term == "true" {
                d
            } else {
                format!("(=> {term} {d})")
            };
            def = and_s(def, guarded);
            term = and_s(term, t);
        }
        self.invariant_stack.pop();
        Ok((term, def))
    }

    fn domain(&mut self, ty: &Ty, term: &str) -> R<String> {
        match ty {
            Ty::View(inner) => self.domain(inner, term),
            Ty::Bool | Ty::Text | Ty::Bytes => Ok("true".into()),
            Ty::Int(..) => Ok(domain_smt(ty, term)),
            Ty::Array(elem) | Ty::Slice(elem) => {
                let key = arr_key(elem);
                let alen = format!("(ax_alen_{key} {term})");
                let adata = format!("(ax_adata_{key} {term})");
                let mut out = format!("(>= {alen} 0)");
                let q = self.smt.fresh_bound("q");
                let dom = self.domain(elem, &format!("(select {adata} {q})"))?;
                if dom != "true" {
                    out = and_s(
                        out,
                        format!("(forall (({q} Int)) (=> (and (<= 0 {q}) (< {q} {alen})) {dom}))"),
                    );
                }
                Ok(out)
            }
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
                        let sel = format!("({} {term})", smt_enum_sel(name, variant, i));
                        let dom = self.domain(pty, &sel)?;
                        body = and_s(body, dom);
                    }
                    if body != "true" {
                        let tester = format!("((_ is {}) {term})", smt_enum_tag(name, variant));
                        out = and_s(out, format!("(=> {tester} {body})"));
                    }
                }
                Ok(out)
            }
            Ty::List(_) | Ty::Map(..) | Ty::Set(_) | Ty::Task(_) | Ty::Channel(_) => {
                Ok("true".into())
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
                    let sel = format!("(f_{name}${field} {term})");
                    let dom = self.domain(fty, &sel)?;
                    out = and_s(out, dom);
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
            Ty::Option(inner) => {
                let key = opt_key(inner);
                let tester = format!("((_ is {}) {term})", opt_tag("some", inner));
                let sel = format!("({} {term})", opt_sel("some", inner));
                let dom = self.domain(inner, &sel)?;
                let _ = key;
                if dom == "true" {
                    Ok("true".into())
                } else {
                    Ok(format!("(=> {tester} {dom})"))
                }
            }
            Ty::Result(ok, err) => {
                let ok_tester = format!("((_ is {}) {term})", res_tag("ok", ok, err));
                let ok_sel = format!("({} {term})", res_sel("ok", ok, err));
                let err_tester = format!("((_ is {}) {term})", res_tag("err", ok, err));
                let err_sel = format!("({} {term})", res_sel("err", ok, err));
                let ok_dom = self.domain(ok, &ok_sel)?;
                let err_dom = self.domain(err, &err_sel)?;
                let mut out = "true".to_string();
                if ok_dom != "true" {
                    out = and_s(out, format!("(=> {ok_tester} {ok_dom})"));
                }
                if err_dom != "true" {
                    out = and_s(out, format!("(=> {err_tester} {err_dom})"));
                }
                Ok(out)
            }
        }
    }

    fn variants_of(&self, ty: &Ty) -> R<Vec<(String, Vec<Ty>)>> {
        match ty {
            Ty::Enum(name) => self
                .enums
                .get(name)
                .map(|d| d.variants.clone())
                .ok_or_else(|| format!("unknown enum {name}").into()),
            Ty::Option(inner) => Ok(vec![
                ("Some".into(), vec![(**inner).clone()]),
                ("None".into(), vec![]),
            ]),
            Ty::Result(ok, err) => Ok(vec![
                ("Ok".into(), vec![(**ok).clone()]),
                ("Err".into(), vec![(**err).clone()]),
            ]),
            _ => Err("match expects an enum value".into()),
        }
    }

    fn infer_ty(
        &self,
        x: &E,
        state: &State,
        bound: &Map<String, SVal>,
        result: Option<&SVal>,
    ) -> R<Ty> {
        self.infer_ty_raw(x, state, bound, result)
            .map(|ty| erase_view(&ty))
    }

    fn infer_ty_raw(
        &self,
        x: &E,
        state: &State,
        bound: &Map<String, SVal>,
        result: Option<&SVal>,
    ) -> R<Ty> {
        budget::tick()?;
        let (op, _) = split_node_id(x.0.as_str());
        if op == "text_lit" {
            return Ok(Ty::Text);
        }
        if let Some(encoded) = op.strip_prefix("@typed:") {
            return decode_ty(encoded);
        }
        if x.1.is_empty()
            && !op.starts_with("record_new:")
            && !op.starts_with("enum_new:")
            && !op.starts_with('@')
        {
            if matches!(op, "true" | "false") {
                return Ok(Ty::Bool);
            }
            if op.parse::<N>().is_ok() {
                return Ok(int_ty());
            }
            if op == "result" {
                return Ok(result
                    .ok_or("result is not available in this context")?
                    .ty
                    .clone());
            }
            if let Some(v) = bound.get(op) {
                return Ok(v.ty.clone());
            }
            if let Some(v) = state.vars.get(op) {
                return Ok(v.ty.clone());
            }
            if let Some(arr) = state.arrays.get(op) {
                return Ok(Ty::Array(Box::new(arr.elem.clone())));
            }
            return Err(format!("unknown name {op}").into());
        }
        if let Some(bfn) = op.strip_prefix('@').and_then(registry::builtin_fn_id) {
            use registry::BuiltinFn as B;
            return match bfn {
                B::ToOwned => {
                    if x.1.len() != 1 {
                        return Err("to_owned expects one argument".into());
                    }
                    let t = self.infer_ty(&x.1[0], state, bound, result)?;
                    Ok(match t {
                        Ty::View(inner) => *inner,
                        other => other,
                    })
                }
                B::Old => {
                    if x.1.len() == 1 {
                        self.infer_ty(&x.1[0], state, bound, result)
                    } else {
                        Err("old expects one argument".into())
                    }
                }
                B::Length | B::TextIndexOf | B::MapSize | B::SetSize => Ok(int_ty()),
                B::StartsWith | B::EndsWith | B::MapContains | B::SetContains => Ok(Ty::Bool),
                B::Split => Ok(Ty::List(Box::new(Ty::Text))),
                B::Join | B::JsonEncode | B::IntToText | B::Trim => Ok(Ty::Text),
                B::Concat => match x.1.first().map(|a| self.infer_ty(a, state, bound, result)) {
                    Some(Ok(Ty::Bytes)) => Ok(Ty::Bytes),
                    _ => Ok(Ty::Text),
                },
                B::TextToBytes => Ok(Ty::Bytes),
                B::BytesToText | B::PercentDecode | B::UrlFormatQuery => {
                    Ok(Ty::Result(Box::new(Ty::Text), Box::new(Ty::Text)))
                }
                B::BytesToHex | B::BytesToBase64 | B::PercentEncode | B::UrlFormat => Ok(Ty::Text),
                B::BytesFromHex | B::BytesFromBase64 => {
                    Ok(Ty::Result(Box::new(Ty::Bytes), Box::new(Ty::Text)))
                }
                B::UrlParse => Ok(Ty::Result(
                    Box::new(Ty::Record("Url".into())),
                    Box::new(Ty::Text),
                )),
                B::UrlParseQuery => Ok(Ty::Result(
                    Box::new(Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text))),
                    Box::new(Ty::Text),
                )),
                B::HttpParseRequest => Ok(Ty::Result(
                    Box::new(Ty::Record("HttpRequest".into())),
                    Box::new(Ty::Text),
                )),
                B::HttpParseResponse => Ok(Ty::Result(
                    Box::new(Ty::Record("HttpResponse".into())),
                    Box::new(Ty::Text),
                )),
                B::HttpFormatRequest | B::HttpFormatResponse => {
                    Ok(Ty::Result(Box::new(Ty::Bytes), Box::new(Ty::Text)))
                }
                B::HttpHeaderGet => Ok(Ty::Option(Box::new(Ty::Text))),
                B::HttpHeaderPut | B::HttpHeaderRemove => {
                    Ok(Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text)))
                }
                B::ListSingleton => {
                    let inner = self.infer_ty(&x.1[0], state, bound, result)?;
                    Ok(Ty::List(Box::new(inner)))
                }
                B::ListPrepend => self.infer_ty(&x.1[1], state, bound, result),
                B::ListAppend | B::MapPut | B::MapMerge | B::SetInsert | B::SetRemove => {
                    self.infer_ty(&x.1[0], state, bound, result)
                }
                B::ListHead => match self.infer_ty(&x.1[0], state, bound, result)? {
                    Ty::List(inner) => Ok(Ty::Option(inner)),
                    _ => Err("list_head expects a List".into()),
                },
                B::ListTail | B::ListReverse | B::ListSlice | B::ListSort => {
                    match self.infer_ty(&x.1[0], state, bound, result)? {
                        Ty::List(_) => self.infer_ty(&x.1[0], state, bound, result),
                        _ => Err(format!("{op} expects a List").into()),
                    }
                }
                B::ListContains | B::ListIndexOf | B::ListRemove => match self
                    .infer_ty(&x.1[0], state, bound, result)?
                {
                    Ty::List(elem) => {
                        if bfn == B::ListContains {
                            Ok(Ty::Bool)
                        } else if bfn == B::ListIndexOf {
                            Ok(int_ty())
                        } else {
                            Ok(Ty::Option(Box::new(Ty::List(elem))))
                        }
                    }
                    _ => Err(format!("{op} expects a List").into()),
                },
                B::ListInsert => match self.infer_ty(&x.1[0], state, bound, result)? {
                    Ty::List(elem) => Ok(Ty::Option(Box::new(Ty::List(elem)))),
                    _ => Err("list_insert expects a List".into()),
                },
                B::ArrayToList => match self.infer_ty(&x.1[0], state, bound, result)? {
                    Ty::Array(elem) | Ty::Slice(elem) => Ok(Ty::List(elem)),
                    _ => Err("array_to_list expects an Array or Slice".into()),
                },
                B::ListToArray => match self.infer_ty(&x.1[0], state, bound, result)? {
                    Ty::List(elem) => Ok(Ty::Array(elem)),
                    _ => Err("list_to_array expects a List".into()),
                },
                B::MapGet => match self.infer_ty(&x.1[0], state, bound, result)? {
                    Ty::Map(_, value) => Ok(Ty::Option(value)),
                    _ => Err("map_get expects a Map".into()),
                },
                B::MapRemove => self.infer_ty(&x.1[0], state, bound, result),
                B::MapKeys => match self.infer_ty(&x.1[0], state, bound, result)? {
                    Ty::Map(key, _) => Ok(Ty::List(key)),
                    _ => Err("map_keys expects a Map".into()),
                },
                B::MapValues => match self.infer_ty(&x.1[0], state, bound, result)? {
                    Ty::Map(_, value) => Ok(Ty::List(value)),
                    _ => Err("map_values expects a Map".into()),
                },
                B::JsonParse => Ok(Ty::Result(
                    Box::new(Ty::Enum("Json".into())),
                    Box::new(Ty::Text),
                )),
                B::JsonDecimal => Ok(Ty::Result(
                    Box::new(Ty::Enum("Json".into())),
                    Box::new(Ty::Text),
                )),
                B::JsonDecimalText => Ok(Ty::Result(
                    Box::new(Ty::Text),
                    Box::new(Ty::Text),
                )),
                B::ListEmpty | B::MapEmpty | B::SetEmpty => {
                    Err(format!("{op} requires List, Map or Set type context").into())
                }
                B::Slice => {
                    let base = self.infer_ty(&x.1[0], state, bound, result)?;
                    match base {
                        Ty::Text => Ok(Ty::Text),
                        Ty::Bytes => Ok(Ty::Bytes),
                        Ty::Array(elem) | Ty::Slice(elem) => Ok(Ty::Slice(elem)),
                        _ => Err("slice expects Text, Bytes or an array".into()),
                    }
                }
                B::ParseInt => Ok(Ty::Result(Box::new(int_ty()), Box::new(Ty::Text))),
                B::ParseBool => Ok(Ty::Result(Box::new(Ty::Bool), Box::new(Ty::Text))),
            };
        }
        match op {
            "neg" => Ok(int_ty()),
            "not" | "and" | "or" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "forall_b"
            | "exists_b" | "forall_u" | "exists_u" => Ok(Ty::Bool),
            "+" => {
                let a = self.infer_ty(&x.1[0], state, bound, result)?;
                if a == Ty::Text {
                    Ok(Ty::Text)
                } else {
                    Ok(int_ty())
                }
            }
            "-" | "*" | "/" | "%" => Ok(int_ty()),
            "if" => match self.infer_ty(&x.1[1], state, bound, result) {
                Ok(t) => Ok(t),
                Err(_) => self.infer_ty(&x.1[2], state, bound, result),
            },
            "match" => {
                let scrut_ty = self.infer_ty(&x.1[0], state, bound, result)?;
                let variants = self.variants_of(&scrut_ty)?;
                for arm in &x.1[1..] {
                    let rest = arm.0.strip_prefix("arm:").ok_or("malformed match arm")?;
                    let (variant, pats_text) = rest.split_once(':').ok_or("malformed match arm")?;
                    if variant == "_" {
                        return self.infer_ty(&arm.1[0], state, bound, result);
                    }
                    if let Some((_, payload)) = variants.iter().find(|(v, _)| v == variant) {
                        let pats: Vec<&str> = if pats_text.is_empty() {
                            vec![]
                        } else {
                            pats_text.split(',').collect()
                        };
                        if pats.len() == payload.len() {
                            let mut b = bound.clone();
                            for (pat, pty) in pats.iter().zip(payload) {
                                b.insert(
                                    (*pat).into(),
                                    SVal {
                                        term: String::new(),
                                        ty: pty.clone(),
                                    },
                                );
                            }
                            return self.infer_ty(&arm.1[0], state, &b, result);
                        }
                    }
                }
                Err("cannot infer match type".into())
            }
            op if is_index_op(op) => {
                let base = self.infer_ty(&x.1[0], state, bound, result)?;
                match base {
                    Ty::Array(elem) | Ty::Slice(elem) | Ty::List(elem) => Ok(*elem),
                    Ty::Text => Ok(Ty::Text),
                    _ => Err("indexing expects an array or List".into()),
                }
            }
            "field" => {
                let base = self.infer_ty(&x.1[0], state, bound, result)?;
                let Ty::Record(name) = base else {
                    return Err("field access expects a record".into());
                };
                let field = &x.1[1].0;
                let rec = self
                    .records
                    .get(&name)
                    .ok_or_else(|| format!("unknown record {name}"))?;
                let (_, ty) = rec
                    .fields
                    .iter()
                    .find(|(n, _)| n == field)
                    .ok_or_else(|| format!("unknown field {field} in {name}"))?;
                Ok(ty.clone())
            }
            "record_update" => self.infer_ty(&x.1[0], state, bound, result),
            "some" => {
                let inner = self.infer_ty(&x.1[0], state, bound, result)?;
                Ok(Ty::Option(Box::new(inner)))
            }
            "option_none" | "ok" | "err" => Err(format!("cannot infer type of {op} here").into()),
            s if s.starts_with("record_new:") => Ok(Ty::Record(s["record_new:".len()..].into())),
            s if s.starts_with("enum_new:") => {
                let rest = &s["enum_new:".len()..];
                let (name, _) = rest.split_once(':').ok_or("malformed enum constructor")?;
                Ok(Ty::Enum(name.into()))
            }
            s if s.starts_with('@') => {
                let name = &s[1..];
                let f = self
                    .funs
                    .get(name)
                    .ok_or_else(|| format!("unknown function {name}"))?;
                Ok(f.out.clone())
            }
            _ => Err(format!("cannot infer type of expression {op}").into()),
        }
    }

    fn encode(
        &mut self,
        x: &E,
        state: &State,
        old: Option<&State>,
        bound: &Map<String, SVal>,
        result: Option<&SVal>,
    ) -> R<(String, String)> {
        self.encode_typed(x, state, old, bound, result, None)
    }

    fn encode_typed(
        &mut self,
        x: &E,
        state: &State,
        old: Option<&State>,
        bound: &Map<String, SVal>,
        result: Option<&SVal>,
        expected: Option<&Ty>,
    ) -> R<(String, String)> {
        budget::tick()?;
        let (op, node_id) = split_node_id(x.0.as_str());
        if op == "move" {
            if x.1.len() != 1 {
                return Err("move expects one argument".into());
            }
            return self.encode_typed(&x.1[0], state, old, bound, result, expected);
        }
        if op.strip_prefix('@').and_then(registry::builtin_fn_id)
            == Some(registry::BuiltinFn::ToOwned)
        {
            if x.1.len() != 1 {
                return Err("to_owned expects one argument".into());
            }
            let inner_expected = expected.map(|t| match t {
                Ty::View(inner) => inner.as_ref(),
                other => other,
            });
            return self.encode_typed(&x.1[0], state, old, bound, result, inner_expected);
        }
        if op == "text_lit" {
            if x.1.len() != 1 || !x.1[0].1.is_empty() {
                return Err("malformed text literal".into());
            }
            return Ok((smt_string(&x.1[0].0), "true".into()));
        }
        if let Some(encoded) = op.strip_prefix("@typed:") {
            if x.1.len() != 1 {
                return Err("malformed typed expression".into());
            }
            let ty = decode_ty(encoded)?;
            return self.encode_typed(&x.1[0], state, old, bound, result, Some(&ty));
        }
        if op == "option_none" {
            let Some(Ty::Option(inner)) = expected else {
                return Err("Option type context required for None".into());
            };
            return Ok((opt_tag("none", inner), "true".into()));
        }
        if op == "some" && x.1.len() == 1 {
            if x.1.len() != 1 {
                return Err("Some expects one argument".into());
            }
            let inner = if let Some(Ty::Option(inner)) = expected {
                (**inner).clone()
            } else {
                self.infer_ty(&x.1[0], state, bound, result)?
            };
            let (term, def) =
                self.encode_typed(&x.1[0], state, old, bound, result, Some(&inner))?;
            let dom = self.domain(&inner, &term)?;
            let term = format!("({} {term})", opt_tag("some", &inner));
            return Ok((term, and_s(def, dom)));
        }
        if (op == "ok" || op == "err") && x.1.len() == 1 {
            let Some(Ty::Result(ok_ty, err_ty)) = expected else {
                return Err(format!("Result type context required for {op}").into());
            };
            if x.1.len() != 1 {
                return Err(format!("{op} expects one argument").into());
            }
            let (param, ctor) = if op == "ok" {
                (&**ok_ty, res_tag("ok", ok_ty, err_ty))
            } else {
                (&**err_ty, res_tag("err", ok_ty, err_ty))
            };
            let (term, def) = self.encode_typed(&x.1[0], state, old, bound, result, Some(param))?;
            let dom = self.domain(param, &term)?;
            return Ok((format!("({ctor} {term})"), and_s(def, dom)));
        }
        if x.1.is_empty()
            && !op.starts_with("record_new:")
            && !op.starts_with("enum_new:")
            && !op.starts_with('@')
        {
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
                return Ok((q.term.clone(), "true".into()));
            }
            if let Some(v) = state.vars.get(op) {
                return Ok((v.term.clone(), "true".into()));
            }
            if let Some(arr) = state.arrays.get(op) {
                let key = arr_key(&arr.elem);
                return Ok((
                    format!("(mkarr_{key} {} {})", arr.len, arr.elems),
                    "true".into(),
                ));
            }
            return Err(format!("unknown name {op}").into());
        }
        if is_data_builtin(op) {
            return self.encode_data_builtin(x, state, old, bound, result, expected);
        }
        if builtin_id(op) == Some(registry::BuiltinFn::Old) {
            if x.1.len() != 1 {
                return Err("old expects one argument".into());
            }
            let old = old.ok_or("old is not available in this context")?;
            return self.encode_typed(&x.1[0], old, None, bound, result, expected);
        }
        if builtin_id(op) == Some(registry::BuiltinFn::Length) {
            if x.1.len() != 1 {
                return Err("length expects one argument".into());
            }
            let ty = self.infer_ty(&x.1[0], state, bound, result)?;
            if ty == Ty::Text {
                let (t, d) = self.encode(&x.1[0], state, old, bound, result)?;
                return Ok((format!("(str.len {t})"), d));
            }
            if ty == Ty::Bytes {
                if let Some(length) = literal_text_bytes_len(&x.1[0]) {
                    return Ok((length.to_string(), "true".into()));
                }
                let (t, d) =
                    self.encode_typed(&x.1[0], state, old, bound, result, Some(&Ty::Bytes))?;
                return Ok((format!("(ax_bytes_len {t})"), d));
            }
            if let Ty::List(elem) = &ty {
                let (t, d) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&ty))?;
                return Ok((format!("({} {t})", list_fn("len", elem)), d));
            }
            let (arr, d) = self.array_val(&x.1[0], state, old, bound)?;
            return Ok((arr.len, d));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::Slice) {
            if x.1.len() != 3 {
                return Err("slice expects value and two indices".into());
            }
            let base_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            if base_ty == Ty::Text {
                let (base, db) = self.encode(&x.1[0], state, old, bound, result)?;
                let (lo, dlo) = self.encode(&x.1[1], state, old, bound, result)?;
                let (hi, dhi) = self.encode(&x.1[2], state, old, bound, result)?;
                let mut def = and_s(and_s(db, dlo), dhi);
                let bounds = format!("(and (<= 0 {lo}) (<= {lo} {hi}) (<= {hi} (str.len {base})))");
                if let Some(node_id) = node_id {
                    self.pending_sites.push(PendingSite {
                        node_id,
                        kind: ProofKind::SliceRange,
                        condition: bounds.clone(),
                    });
                }
                def = and_s(def, bounds);
                let term = format!("(str.substr {base} {lo} (- {hi} {lo}))");
                return Ok((term, def));
            }
            if base_ty == Ty::Bytes {
                let (base, db) =
                    self.encode_typed(&x.1[0], state, old, bound, result, Some(&Ty::Bytes))?;
                let (lo, dlo) = self.encode(&x.1[1], state, old, bound, result)?;
                let (hi, dhi) = self.encode(&x.1[2], state, old, bound, result)?;
                let mut def = and_s(and_s(db, dlo), dhi);
                let base_len = match literal_text_bytes_len(&x.1[0]) {
                    Some(length) => length.to_string(),
                    None => format!("(ax_bytes_len {base})"),
                };
                let bounds = format!("(and (<= 0 {lo}) (<= {lo} {hi}) (<= {hi} {base_len}))");
                if let Some(node_id) = node_id {
                    self.pending_sites.push(PendingSite {
                        node_id,
                        kind: ProofKind::SliceRange,
                        condition: bounds.clone(),
                    });
                }
                def = and_s(def, bounds);
                let term = format!("(ax_bytes_slice {base} {lo} {hi})");
                return Ok((term, def));
            }
            let (arr, da) = self.array_val(&x.1[0], state, old, bound)?;
            let (lo, dlo) = self.encode(&x.1[1], state, old, bound, result)?;
            let (hi, dhi) = self.encode(&x.1[2], state, old, bound, result)?;
            let mut def = and_s(and_s(da, dlo), dhi);
            let bounds = format!("(and (<= 0 {lo}) (<= {lo} {hi}) (<= {hi} {}))", arr.len);
            if let Some(node_id) = node_id {
                self.pending_sites.push(PendingSite {
                    node_id,
                    kind: ProofKind::SliceRange,
                    condition: bounds.clone(),
                });
            }
            def = and_s(def, bounds);
            let key = arr_key(&arr.elem);
            let data = self.smt.slice_data(&arr.elem, &arr.elems, &lo, &hi)?;
            let term = format!("(mkarr_{key} (- {hi} {lo}) {data})");
            return Ok((term, def));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::StartsWith) {
            if x.1.len() != 2 {
                return Err("starts_with expects two texts".into());
            }
            let (a, da) = self.encode(&x.1[0], state, old, bound, result)?;
            let (b, db) = self.encode(&x.1[1], state, old, bound, result)?;
            return Ok((format!("(str.prefixof {b} {a})"), and_s(da, db)));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::Concat) {
            if x.1.len() != 2 {
                return Err("concat expects two values".into());
            }
            let left_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            if left_ty == Ty::Bytes {
                let (a, da) =
                    self.encode_typed(&x.1[0], state, old, bound, result, Some(&Ty::Bytes))?;
                let (b, db) =
                    self.encode_typed(&x.1[1], state, old, bound, result, Some(&Ty::Bytes))?;
                return Ok((format!("(ax_bytes_concat {a} {b})"), and_s(da, db)));
            }
            let (a, da) = self.encode(&x.1[0], state, old, bound, result)?;
            let (b, db) = self.encode(&x.1[1], state, old, bound, result)?;
            return Ok((format!("(str.++ {a} {b})"), and_s(da, db)));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::Trim) {
            if x.1.len() != 1 {
                return Err("trim expects one argument".into());
            }
            let (a, da) = self.encode(&x.1[0], state, old, bound, result)?;
            return Ok((format!("(ax_trim {a})"), da));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::IntToText) {
            if x.1.len() != 1 {
                return Err("int_to_text expects one argument".into());
            }
            let (a, da) = self.encode(&x.1[0], state, old, bound, result)?;
            return Ok((format!("(ax_int_to_text {a})"), da));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ParseInt) {
            if x.1.len() != 1 {
                return Err("parse_int expects one argument".into());
            }
            let (a, da) = self.encode(&x.1[0], state, old, bound, result)?;
            return Ok((format!("(ax_parse_int {a})"), da));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ParseBool) {
            if x.1.len() != 1 {
                return Err("parse_bool expects one argument".into());
            }
            let (a, da) = self.encode(&x.1[0], state, old, bound, result)?;
            return Ok((format!("(ax_parse_bool {a})"), da));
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
                    let (arr, def) = self.array_val(argument, state, old, bound)?;
                    valid = and_s(valid, def);
                    let dom = array_elem_domain_formula(self, elem, &arr.len, &arr.elems)?;
                    if dom != "true" {
                        valid = and_s(valid, dom);
                    }
                    callee_state.arrays.insert(param.clone(), arr);
                } else {
                    let (term, def) =
                        self.encode_typed(argument, state, old, bound, result, Some(pty))?;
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
            let body = f
                .body
                .as_ref()
                .ok_or_else(|| format!("call {name} has no body"))?;
            let (value, vdef) =
                self.encode_typed(body, &callee_state, None, &Map::new(), None, Some(&f.out))?;
            return Ok((value, and_s(valid, vdef)));
        }
        let enc = |vc: &mut Self, e: &E| -> R<(String, String)> {
            vc.encode(e, state, old, bound, result)
        };
        match op {
            "neg" => {
                let (a, da) = enc(self, &x.1[0])?;
                let term = format!("(- {a})");
                self.record_short_proof(
                    node_id,
                    bound,
                    ProofKind::ShortNeg,
                    short_range_all(&[&a, &term]),
                );
                Ok((term, da))
            }
            "not" => {
                let (a, da) = enc(self, &x.1[0])?;
                Ok((format!("(not {a})"), da))
            }
            op if is_index_op(op) => {
                if x.1.len() != 2 {
                    return Err("index expects two arguments".into());
                }
                let base_ty = self.infer_ty(&x.1[0], state, bound, result)?;
                if let Ty::List(elem) = &base_ty {
                    let (list, dl) =
                        self.encode_typed(&x.1[0], state, old, bound, result, Some(&base_ty))?;
                    let (idx, di) = enc(self, &x.1[1])?;
                    let len = format!("({} {list})", list_fn("len", elem));
                    let def = and_s(and_s(dl, di), format!("(and (<= 0 {idx}) (< {idx} {len}))"));
                    return Ok((format!("({} {list} {idx})", list_fn("get", elem)), def));
                }
                let (arr, da) = self.array_val(&x.1[0], state, old, bound)?;
                let (idx, di) = enc(self, &x.1[1])?;
                let bounds = format!("(and (<= 0 {idx}) (< {idx} {}))", arr.len);
                if matches!(base_ty, Ty::Array(_) | Ty::Slice(_))
                    && let Some(node_id) = node_id
                {
                    self.pending_sites.push(PendingSite {
                        node_id,
                        kind: ProofKind::BoundsRead,
                        condition: bounds.clone(),
                    });
                }
                let def = and_s(and_s(da, di), bounds);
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
                b.insert(
                    var,
                    SVal {
                        term: smt_var.clone(),
                        ty: int_ty(),
                    },
                );
                let (body, dbody) =
                    self.encode_typed(&x.1[3], state, old, &b, result, Some(&Ty::Bool))?;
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
                b.insert(
                    var,
                    SVal {
                        term: smt_var.clone(),
                        ty: int_ty(),
                    },
                );
                let (body, dbody) =
                    self.encode_typed(&x.1[1], state, old, &b, result, Some(&Ty::Bool))?;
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
                let branch_ty = expected.cloned().or_else(|| {
                    self.infer_ty(&x.1[1], state, bound, result)
                        .ok()
                        .or_else(|| self.infer_ty(&x.1[2], state, bound, result).ok())
                });
                let saved = self.proof_guards.len();
                self.proof_guards.push(c.clone());
                let then_result =
                    self.encode_typed(&x.1[1], state, old, bound, result, branch_ty.as_ref());
                self.proof_guards.truncate(saved);
                let (a, da) = then_result?;
                self.proof_guards.push(format!("(not {c})"));
                let else_result =
                    self.encode_typed(&x.1[2], state, old, bound, result, branch_ty.as_ref());
                self.proof_guards.truncate(saved);
                let (b, db) = else_result?;
                Ok((
                    format!("(ite {c} {a} {b})"),
                    and_s(dc, format!("(ite {c} {da} {db})")),
                ))
            }
            "and" => {
                let (a, da) = enc(self, &x.1[0])?;
                let saved = self.proof_guards.len();
                self.proof_guards.push(a.clone());
                let rhs = enc(self, &x.1[1]);
                self.proof_guards.truncate(saved);
                let (b, db) = rhs?;
                Ok((
                    format!("(and {a} {b})"),
                    and_s(da, format!("(=> {a} {db})")),
                ))
            }
            "or" => {
                let (a, da) = enc(self, &x.1[0])?;
                let saved = self.proof_guards.len();
                self.proof_guards.push(format!("(not {a})"));
                let rhs = enc(self, &x.1[1]);
                self.proof_guards.truncate(saved);
                let (b, db) = rhs?;
                Ok((
                    format!("(or {a} {b})"),
                    and_s(da, format!("(=> (not {a}) {db})")),
                ))
            }
            "+" => {
                let lty = self.infer_ty(&x.1[0], state, bound, result)?;
                if lty == Ty::Text {
                    let (a, da) = enc(self, &x.1[0])?;
                    let (b, db) = enc(self, &x.1[1])?;
                    return Ok((format!("(str.++ {a} {b})"), and_s(da, db)));
                }
                let (a, da) = enc(self, &x.1[0])?;
                let (b, db) = enc(self, &x.1[1])?;
                let term = format!("(+ {a} {b})");
                self.record_short_proof(
                    node_id,
                    bound,
                    ProofKind::ShortAdd,
                    short_range_all(&[&a, &b, &term]),
                );
                Ok((term, and_s(da, db)))
            }
            "-" | "*" => {
                let (a, da) = enc(self, &x.1[0])?;
                let (b, db) = enc(self, &x.1[1])?;
                let term = format!("({op} {a} {b})");
                let kind = if op == "-" {
                    ProofKind::ShortSub
                } else {
                    ProofKind::ShortMul
                };
                self.record_short_proof(node_id, bound, kind, short_range_all(&[&a, &b, &term]));
                Ok((term, and_s(da, db)))
            }
            "==" | "!=" => {
                let lty = match self.infer_ty(&x.1[0], state, bound, result) {
                    Ok(ty) => ty,
                    Err(_) => self.infer_ty(&x.1[1], state, bound, result)?,
                };
                let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&lty))?;
                let (b, db) = self.encode_typed(&x.1[1], state, old, bound, result, Some(&lty))?;
                let s = if op == "==" { "=" } else { "distinct" };
                let term = format!("({s} {a} {b})");
                if matches!(lty, Ty::Int(..)) {
                    self.record_short_proof(
                        node_id,
                        bound,
                        ProofKind::ShortCmp,
                        short_range_all(&[&a, &b]),
                    );
                }
                Ok((term, and_s(da, db)))
            }
            "<" | "<=" | ">" | ">=" => {
                let lty = match self.infer_ty(&x.1[0], state, bound, result) {
                    Ok(ty) => ty,
                    Err(_) => self.infer_ty(&x.1[1], state, bound, result)?,
                };
                let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&lty))?;
                let (b, db) = self.encode_typed(&x.1[1], state, old, bound, result, Some(&lty))?;
                let term = if lty == Ty::Text {
                    match op {
                        "<" => format!("(str.< {a} {b})"),
                        "<=" => format!("(str.<= {a} {b})"),
                        ">" => format!("(str.< {b} {a})"),
                        _ => format!("(str.<= {b} {a})"),
                    }
                } else if matches!(lty, Ty::Int(..)) {
                    format!("({op} {a} {b})")
                } else {
                    let cmp = smt_cmp_term(&lty, &a, &b)?;
                    match op {
                        "<" => format!("(< {cmp} 0)"),
                        "<=" => format!("(<= {cmp} 0)"),
                        ">" => format!("(> {cmp} 0)"),
                        _ => format!("(>= {cmp} 0)"),
                    }
                };
                if matches!(lty, Ty::Int(..)) {
                    self.record_short_proof(
                        node_id,
                        bound,
                        ProofKind::ShortCmp,
                        short_range_all(&[&a, &b]),
                    );
                }
                Ok((term, and_s(da, db)))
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
                let nonzero = format!("(distinct {b} 0)");
                if let Some(node_id) = node_id {
                    self.pending_sites.push(PendingSite {
                        node_id,
                        kind: ProofKind::NonZeroDivisor,
                        condition: nonzero.clone(),
                    });
                }
                let safe_min = format!("(not (and (= {a} {SHORT_MIN_TEXT}) (= {b} -1)))");
                let condition = and_s(
                    short_range_all(&[&a, &b, &term]),
                    and_s(nonzero.clone(), safe_min),
                );
                let kind = if op == "/" {
                    ProofKind::ShortDiv
                } else {
                    ProofKind::ShortRem
                };
                self.record_short_proof(node_id, bound, kind, condition);
                Ok((term, and_s(and_s(da, db), nonzero)))
            }
            "field" => {
                if x.1.len() != 2 || !x.1[1].1.is_empty() {
                    return Err("malformed field access".into());
                }
                let base_ty = self.infer_ty(&x.1[0], state, bound, result)?;
                let Ty::Record(name) = base_ty else {
                    return Err("field access expects a record".into());
                };
                let (base, def) = enc(self, &x.1[0])?;
                Ok((format!("(f_{name}${} {base})", x.1[1].0), def))
            }
            "record_update" => {
                if x.1.is_empty() || !(x.1.len() - 1).is_multiple_of(2) {
                    return Err("malformed record update".into());
                }
                let base_ty = self.infer_ty(&x.1[0], state, bound, result)?;
                let Ty::Record(name) = base_ty else {
                    return Err("record update expects a record".into());
                };
                let rec = self
                    .records
                    .get(&name)
                    .cloned()
                    .ok_or_else(|| format!("unknown record {name}"))?;
                let (base, mut def) = self.encode(&x.1[0], state, old, bound, result)?;
                let mut values: Map<String, E> = Map::new();
                for pair in x.1[1..].chunks(2) {
                    if pair.len() == 2 && pair[0].1.is_empty() {
                        values.insert(pair[0].0.clone(), pair[1].clone());
                    }
                }
                let mut field_terms = vec![];
                let mut field_state = State::default();
                for (field, fty) in &rec.fields {
                    if let Some(value) = values.get(field) {
                        let (term, d) =
                            self.encode_typed(value, state, old, bound, result, Some(fty))?;
                        def = and_s(def, d);
                        let dom = self.domain(fty, &term)?;
                        def = and_s(def, dom);
                        field_state.vars.insert(
                            field.clone(),
                            SVal {
                                term: term.clone(),
                                ty: fty.clone(),
                            },
                        );
                        field_terms.push(term);
                    } else {
                        let term = format!("(f_{name}${field} {base})");
                        field_state.vars.insert(
                            field.clone(),
                            SVal {
                                term: term.clone(),
                                ty: fty.clone(),
                            },
                        );
                        field_terms.push(term);
                    }
                }
                let (t, d) = self.record_invariants(&rec.name, &rec, &field_state)?;
                def = and_s(def, d);
                if t != "true" {
                    def = and_s(def, t);
                }
                Ok((format!("(mk_{name} {})", field_terms.join(" ")), def))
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
                    let (term, d) =
                        self.encode_typed(value, state, old, bound, result, Some(fty))?;
                    def = and_s(def, d);
                    let dom = self.domain(fty, &term)?;
                    def = and_s(def, dom);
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
                    let (t, d) =
                        self.encode_typed(argument, state, old, bound, result, Some(pty))?;
                    def = and_s(def, d);
                    let dom = self.domain(pty, &t)?;
                    def = and_s(def, dom);
                    terms.push(t);
                }
                let term = if terms.is_empty() {
                    smt_enum_tag(name, variant)
                } else {
                    format!("({} {})", smt_enum_tag(name, variant), terms.join(" "))
                };
                Ok((term, def))
            }
            "match" => {
                if x.1.len() < 2 {
                    return Err("malformed match".into());
                }
                let scrut_ty = self.infer_ty(&x.1[0], state, bound, result)?;
                let variants_decl = self.variants_of(&scrut_ty)?;
                let (scrut, sdef) = enc(self, &x.1[0])?;
                let mut variants = vec![];
                let mut terms = vec![];
                let mut defs = vec![];
                let arms = &x.1[1..];
                for (arm_index, arm) in arms.iter().enumerate() {
                    let rest = arm.0.strip_prefix("arm:").ok_or("malformed match arm")?;
                    let (variant, pats_text) = rest.split_once(':').ok_or("malformed match arm")?;
                    let payload: Vec<Ty> = if variant == "_" {
                        if arm_index + 1 != arms.len() {
                            return Err("wildcard match arm must be last".into());
                        }
                        if !pats_text.is_empty() {
                            return Err("wildcard match arm takes no pattern".into());
                        }
                        vec![]
                    } else {
                        variants_decl
                            .iter()
                            .find(|(v, _)| v == variant)
                            .map(|(_, payload)| payload.clone())
                            .ok_or_else(|| format!("unknown match variant {variant}"))?
                    };
                    let pats: Vec<&str> = if pats_text.is_empty() {
                        vec![]
                    } else {
                        pats_text.split(',').collect()
                    };
                    let mut b = bound.clone();
                    for (i, (pat, pty)) in pats.iter().zip(&payload).enumerate() {
                        let selector = match &scrut_ty {
                            Ty::Option(inner) if variant == "Some" => {
                                format!("({} {scrut})", opt_sel("some", inner))
                            }
                            Ty::Result(ok, err) if variant == "Ok" => {
                                format!("({} {scrut})", res_sel("ok", ok, err))
                            }
                            Ty::Result(ok, err) if variant == "Err" => {
                                format!("({} {scrut})", res_sel("err", ok, err))
                            }
                            Ty::Enum(name) => {
                                format!("({} {scrut})", smt_enum_sel(name, variant, i))
                            }
                            _ => return Err("match expects an enum value".into()),
                        };
                        b.insert(
                            (*pat).into(),
                            SVal {
                                term: selector,
                                ty: pty.clone(),
                            },
                        );
                    }
                    let (t, d) = self.encode_typed(&arm.1[0], state, old, &b, result, expected)?;
                    variants.push(variant.to_string());
                    terms.push(t);
                    defs.push(d);
                }
                let mut acc_term = terms.last().cloned().ok_or("empty match")?;
                let mut acc_def = defs.last().cloned().ok_or("empty match")?;
                let tester_for = |variant: &str| -> String {
                    match &scrut_ty {
                        Ty::Option(inner) => {
                            let tag = if variant == "Some" {
                                opt_tag("some", inner)
                            } else {
                                opt_tag("none", inner)
                            };
                            format!("((_ is {tag}) {scrut})")
                        }
                        Ty::Result(ok, err) => {
                            let tag = if variant == "Ok" {
                                res_tag("ok", ok, err)
                            } else {
                                res_tag("err", ok, err)
                            };
                            format!("((_ is {tag}) {scrut})")
                        }
                        Ty::Enum(name) => {
                            format!("((_ is {}) {scrut})", smt_enum_tag(name, variant))
                        }
                        _ => format!("unknown match type {scrut_ty:?}"),
                    }
                };
                for i in (0..terms.len() - 1).rev() {
                    let tester = tester_for(&variants[i]);
                    acc_term = format!("(ite {tester} {} {acc_term})", terms[i]);
                    acc_def = format!("(ite {tester} {} {acc_def})", defs[i]);
                }
                Ok((acc_term, and_s(sdef, acc_def)))
            }
            _ => Err(format!("unsupported expression {op}").into()),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn encode_data_builtin(
        &mut self,
        x: &E,
        state: &State,
        old: Option<&State>,
        bound: &Map<String, SVal>,
        result: Option<&SVal>,
        expected: Option<&Ty>,
    ) -> R<(String, String)> {
        let (op, node_id) = split_node_id(x.0.as_str());
        if builtin_id(op) == Some(registry::BuiltinFn::TextIndexOf) {
            if x.1.len() != 2 {
                return Err("text_index_of expects two arguments".into());
            }
            let (a, da) = self.encode(&x.1[0], state, old, bound, result)?;
            let (b, db) = self.encode(&x.1[1], state, old, bound, result)?;
            return Ok((format!("(ax_text_index_of {a} {b})"), and_s(da, db)));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::EndsWith) {
            if x.1.len() != 2 {
                return Err("ends_with expects two arguments".into());
            }
            let (a, da) = self.encode(&x.1[0], state, old, bound, result)?;
            let (b, db) = self.encode(&x.1[1], state, old, bound, result)?;
            return Ok((format!("(str.suffixof {b} {a})"), and_s(da, db)));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::Split) {
            if x.1.len() != 2 {
                return Err("split expects two arguments".into());
            }
            let (a, da) = self.encode(&x.1[0], state, old, bound, result)?;
            let (b, db) = self.encode(&x.1[1], state, old, bound, result)?;
            return Ok((format!("(ax_text_split {a} {b})"), and_s(da, db)));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::Join) {
            if x.1.len() != 2 {
                return Err("join expects two arguments".into());
            }
            let list_ty = Ty::List(Box::new(Ty::Text));
            let (parts, dp) =
                self.encode_typed(&x.1[0], state, old, bound, result, Some(&list_ty))?;
            let (sep, ds) =
                self.encode_typed(&x.1[1], state, old, bound, result, Some(&Ty::Text))?;
            return Ok((format!("(ax_text_join {parts} {sep})"), and_s(dp, ds)));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ListEmpty) {
            let Some(Ty::List(elem)) = expected else {
                return Err("List type context required for list_empty".into());
            };
            return Ok((list_fn("empty", elem), "true".into()));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ListSingleton) {
            if x.1.len() != 1 {
                return Err("list_singleton expects one argument".into());
            }
            let elem = match expected {
                Some(Ty::List(elem)) => (**elem).clone(),
                _ => self.infer_ty(&x.1[0], state, bound, result)?,
            };
            let (item, di) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&elem))?;
            let dom = self.domain(&elem, &item)?;
            return Ok((
                format!("({} {item})", list_fn("singleton", &elem)),
                and_s(di, dom),
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ListPrepend) {
            if x.1.len() != 2 {
                return Err("list_prepend expects two arguments".into());
            }
            let elem = match expected {
                Some(Ty::List(elem)) => (**elem).clone(),
                _ => match self.infer_ty(&x.1[1], state, bound, result)? {
                    Ty::List(elem) => *elem,
                    _ => return Err("list_prepend expects a List".into()),
                },
            };
            let list_ty = Ty::List(Box::new(elem.clone()));
            let (item, di) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&elem))?;
            let item_dom = self.domain(&elem, &item)?;
            let (list, dl) =
                self.encode_typed(&x.1[1], state, old, bound, result, Some(&list_ty))?;
            return Ok((
                format!("({} {item} {list})", list_fn("prepend", &elem)),
                and_s(and_s(di, item_dom), dl),
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ListAppend) {
            if x.1.len() != 2 {
                return Err("list_append expects two arguments".into());
            }
            let elem = match expected {
                Some(Ty::List(elem)) => (**elem).clone(),
                _ => match self.infer_ty(&x.1[0], state, bound, result)? {
                    Ty::List(elem) => *elem,
                    _ => return Err("list_append expects List arguments".into()),
                },
            };
            let list_ty = Ty::List(Box::new(elem.clone()));
            let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&list_ty))?;
            let (b, db) = self.encode_typed(&x.1[1], state, old, bound, result, Some(&list_ty))?;
            return Ok((
                format!("({} {a} {b})", list_fn("append", &elem)),
                and_s(da, db),
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ListHead) {
            if x.1.len() != 1 {
                return Err("list_head expects one argument".into());
            }
            let list_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::List(elem) = &list_ty else {
                return Err("list_head expects a List".into());
            };
            let (xs, dx) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&list_ty))?;
            return Ok((format!("({} {xs})", list_fn("head", elem)), dx));
        }
        if matches!(
            builtin_id(op),
            Some(registry::BuiltinFn::ListTail | registry::BuiltinFn::ListReverse)
        ) {
            if x.1.len() != 1 {
                return Err(format!("{op} expects one argument").into());
            }
            let list_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::List(elem) = &list_ty else {
                return Err(format!("{op} expects a List").into());
            };
            let (xs, dx) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&list_ty))?;
            let prefix = if builtin_id(op) == Some(registry::BuiltinFn::ListTail) {
                "tail"
            } else {
                "reverse"
            };
            return Ok((format!("({} {xs})", list_fn(prefix, elem)), dx));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ListSlice) {
            if x.1.len() != 3 {
                return Err("list_slice expects three arguments".into());
            }
            let list_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::List(elem) = &list_ty else {
                return Err("list_slice expects a List".into());
            };
            let (xs, dx) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&list_ty))?;
            let (lo, dlo) =
                self.encode_typed(&x.1[1], state, old, bound, result, Some(&int_ty()))?;
            let (hi, dhi) =
                self.encode_typed(&x.1[2], state, old, bound, result, Some(&int_ty()))?;
            let len = format!("({} {xs})", list_fn("len", elem));
            let bounds = format!("(and (<= 0 {lo}) (<= {lo} {hi}) (<= {hi} {len}))");
            if let Some(node_id) = node_id {
                self.pending_sites.push(PendingSite {
                    node_id,
                    kind: ProofKind::SliceRange,
                    condition: bounds.clone(),
                });
            }
            let mut def = and_s(and_s(dx, dlo), dhi);
            def = and_s(def, bounds);
            return Ok((format!("({} {xs} {lo} {hi})", list_fn("slice", elem)), def));
        }
        if matches!(
            builtin_id(op),
            Some(registry::BuiltinFn::ListContains | registry::BuiltinFn::ListIndexOf)
        ) {
            if x.1.len() != 2 {
                return Err(format!("{op} expects two arguments").into());
            }
            let list_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::List(elem) = &list_ty else {
                return Err(format!("{op} expects a List").into());
            };
            let (xs, dx) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&list_ty))?;
            let (item, di) = self.encode_typed(&x.1[1], state, old, bound, result, Some(elem))?;
            let item_dom = self.domain(elem, &item)?;
            let prefix = if builtin_id(op) == Some(registry::BuiltinFn::ListContains) {
                "contains"
            } else {
                "index_of"
            };
            return Ok((
                format!("({} {xs} {item})", list_fn(prefix, elem)),
                and_s(and_s(dx, di), item_dom),
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ListInsert) {
            if x.1.len() != 3 {
                return Err("list_insert expects three arguments".into());
            }
            let list_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::List(elem) = &list_ty else {
                return Err("list_insert expects a List".into());
            };
            let (xs, dx) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&list_ty))?;
            let (idx, di) =
                self.encode_typed(&x.1[1], state, old, bound, result, Some(&int_ty()))?;
            let (item, ditem) =
                self.encode_typed(&x.1[2], state, old, bound, result, Some(elem))?;
            let item_dom = self.domain(elem, &item)?;
            return Ok((
                format!("({} {xs} {idx} {item})", list_fn("insert", elem)),
                and_s(and_s(and_s(dx, di), ditem), item_dom),
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ListRemove) {
            if x.1.len() != 2 {
                return Err("list_remove expects two arguments".into());
            }
            let list_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::List(elem) = &list_ty else {
                return Err("list_remove expects a List".into());
            };
            let (xs, dx) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&list_ty))?;
            let (idx, di) =
                self.encode_typed(&x.1[1], state, old, bound, result, Some(&int_ty()))?;
            return Ok((
                format!("({} {xs} {idx})", list_fn("remove", elem)),
                and_s(dx, di),
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ListSort) {
            if x.1.len() != 1 {
                return Err("list_sort expects one argument".into());
            }
            let list_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::List(elem) = &list_ty else {
                return Err("list_sort expects a List".into());
            };
            if !matches!(**elem, Ty::Int(..) | Ty::Text) {
                return Err("list_sort expects List<Integer> or List<Text>".into());
            }
            let (xs, dx) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&list_ty))?;
            return Ok((format!("({} {xs})", list_fn("sort", elem)), dx));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ArrayToList) {
            if x.1.len() != 1 {
                return Err("array_to_list expects one argument".into());
            }
            let arg_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let (elem, arr) = match &arg_ty {
                Ty::Array(elem) | Ty::Slice(elem) => {
                    let (arr, da) = self.array_val(&x.1[0], state, old, bound)?;
                    let key = arr_key(elem);
                    let term = format!("(mkarr_{key} {} {})", arr.len, arr.elems);
                    ((**elem).clone(), (term, da))
                }
                _ => return Err("array_to_list expects an Array or Slice".into()),
            };
            let (arr_term, da) = arr;
            return Ok((
                format!("({} {arr_term})", list_fn("from_arr", &elem)),
                da,
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::ListToArray) {
            if x.1.len() != 1 {
                return Err("list_to_array expects one argument".into());
            }
            let list_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::List(elem) = &list_ty else {
                return Err("list_to_array expects a List".into());
            };
            let (xs, dx) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&list_ty))?;
            return Ok((format!("({} {xs})", list_fn("to_arr", elem)), dx));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::MapEmpty) {
            let Some(Ty::Map(key, value)) = expected else {
                return Err("Map type context required for map_empty".into());
            };
            return Ok((map_fn("empty", key, value), "true".into()));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::MapPut) {
            if x.1.len() != 3 {
                return Err("map_put expects three arguments".into());
            }
            let map_ty = match expected {
                Some(t @ Ty::Map(..)) => t.clone(),
                _ => match self.infer_ty(&x.1[0], state, bound, result)? {
                    t @ Ty::Map(..) => t,
                    _ => return Err("map_put expects a Map".into()),
                },
            };
            let Ty::Map(key_ty, value_ty) = &map_ty else {
                unreachable!()
            };
            let (m, dm) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&map_ty))?;
            let (k, dk) = self.encode_typed(&x.1[1], state, old, bound, result, Some(key_ty))?;
            let kdom = self.domain(key_ty, &k)?;
            let (v, dv) = self.encode_typed(&x.1[2], state, old, bound, result, Some(value_ty))?;
            let vdom = self.domain(value_ty, &v)?;
            return Ok((
                format!("({} {m} {k} {v})", map_fn("put", key_ty, value_ty)),
                and_s(and_s(and_s(dm, dk), and_s(kdom, dv)), vdom),
            ));
        }
        if matches!(
            builtin_id(op),
            Some(
                registry::BuiltinFn::MapGet
                    | registry::BuiltinFn::MapContains
                    | registry::BuiltinFn::MapSize
            )
        ) {
            if x.1.is_empty() {
                return Err(format!("{op} expects arguments").into());
            }
            let map_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::Map(key_ty, value_ty) = &map_ty else {
                return Err(format!("{op} expects a Map").into());
            };
            let (m, dm) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&map_ty))?;
            if builtin_id(op) == Some(registry::BuiltinFn::MapSize) {
                return Ok((format!("({} {m})", map_fn("size", key_ty, value_ty)), dm));
            }
            if x.1.len() != 2 {
                return Err(format!("{op} expects two arguments").into());
            }
            let (k, dk) = self.encode_typed(&x.1[1], state, old, bound, result, Some(key_ty))?;
            let kdom = self.domain(key_ty, &k)?;
            let fn_prefix = if builtin_id(op) == Some(registry::BuiltinFn::MapGet) {
                "get"
            } else {
                "contains"
            };
            return Ok((
                format!("({} {m} {k})", map_fn(fn_prefix, key_ty, value_ty)),
                and_s(and_s(dm, dk), kdom),
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::MapRemove) {
            if x.1.len() != 2 {
                return Err("map_remove expects map and key".into());
            }
            let map_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::Map(key_ty, value_ty) = &map_ty else {
                return Err("map_remove expects a Map".into());
            };
            let (m, dm) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&map_ty))?;
            let (k, dk) = self.encode_typed(&x.1[1], state, old, bound, result, Some(key_ty))?;
            let kdom = self.domain(key_ty, &k)?;
            return Ok((
                format!("({} {m} {k})", map_fn("remove", key_ty, value_ty)),
                and_s(and_s(dm, dk), kdom),
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::SetEmpty) {
            let Some(Ty::Set(elem)) = expected else {
                return Err("Set type context required for set_empty".into());
            };
            return Ok((set_fn("empty", elem), "true".into()));
        }
        if matches!(
            builtin_id(op),
            Some(registry::BuiltinFn::SetInsert | registry::BuiltinFn::SetRemove)
        ) {
            if x.1.len() != 2 {
                return Err(format!("{op} expects set and element").into());
            }
            let set_ty = match expected {
                Some(t @ Ty::Set(..)) => t.clone(),
                _ => match self.infer_ty(&x.1[0], state, bound, result)? {
                    t @ Ty::Set(..) => t,
                    _ => return Err(format!("{op} expects a Set").into()),
                },
            };
            let Ty::Set(elem_ty) = &set_ty else {
                unreachable!()
            };
            let (s, ds) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&set_ty))?;
            let (e, de) = self.encode_typed(&x.1[1], state, old, bound, result, Some(elem_ty))?;
            let edom = self.domain(elem_ty, &e)?;
            let prefix = if builtin_id(op) == Some(registry::BuiltinFn::SetInsert) {
                "insert"
            } else {
                "remove"
            };
            return Ok((
                format!("({} {s} {e})", set_fn(prefix, elem_ty)),
                and_s(and_s(ds, de), edom),
            ));
        }
        if matches!(
            builtin_id(op),
            Some(registry::BuiltinFn::MapKeys | registry::BuiltinFn::MapValues)
        ) {
            if x.1.len() != 1 {
                return Err(format!("{op} expects one argument").into());
            }
            let map_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::Map(key_ty, value_ty) = &map_ty else {
                return Err(format!("{op} expects a Map").into());
            };
            let (m, dm) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&map_ty))?;
            let prefix = if builtin_id(op) == Some(registry::BuiltinFn::MapKeys) {
                "keys"
            } else {
                "values"
            };
            return Ok((
                format!("({} {m})", map_fn(prefix, key_ty, value_ty)),
                dm,
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::MapMerge) {
            if x.1.len() != 2 {
                return Err("map_merge expects two maps".into());
            }
            let map_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::Map(key_ty, value_ty) = &map_ty else {
                return Err("map_merge expects Maps".into());
            };
            let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&map_ty))?;
            let (b, db) = self.encode_typed(&x.1[1], state, old, bound, result, Some(&map_ty))?;
            return Ok((
                format!("({} {a} {b})", map_fn("merge", key_ty, value_ty)),
                and_s(da, db),
            ));
        }
        if matches!(
            builtin_id(op),
            Some(registry::BuiltinFn::SetContains | registry::BuiltinFn::SetSize)
        ) {
            if x.1.is_empty() {
                return Err(format!("{op} expects arguments").into());
            }
            let set_ty = self.infer_ty(&x.1[0], state, bound, result)?;
            let Ty::Set(elem_ty) = &set_ty else {
                return Err(format!("{op} expects a Set").into());
            };
            let (s, ds) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&set_ty))?;
            if builtin_id(op) == Some(registry::BuiltinFn::SetSize) {
                return Ok((format!("({} {s})", set_fn("size", elem_ty)), ds));
            }
            if x.1.len() != 2 {
                return Err(format!("{op} expects two arguments").into());
            }
            let (e, de) = self.encode_typed(&x.1[1], state, old, bound, result, Some(elem_ty))?;
            let edom = self.domain(elem_ty, &e)?;
            return Ok((
                format!("({} {s} {e})", set_fn("contains", elem_ty)),
                and_s(and_s(ds, de), edom),
            ));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::JsonParse) {
            if x.1.len() != 1 {
                return Err("json_parse expects one argument".into());
            }
            let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&Ty::Text))?;
            return Ok((format!("(ax_json_parse {a})"), da));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::JsonEncode) {
            if x.1.len() != 1 {
                return Err("json_encode expects one argument".into());
            }
            let json_ty = Ty::Enum("Json".into());
            let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&json_ty))?;
            return Ok((format!("(ax_json_encode {a})"), da));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::JsonDecimal) {
            if x.1.len() != 1 {
                return Err("json_decimal expects one argument".into());
            }
            let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&Ty::Text))?;
            return Ok((format!("(ax_json_decimal {a})"), da));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::JsonDecimalText) {
            if x.1.len() != 1 {
                return Err("json_decimal_text expects one argument".into());
            }
            let json_ty = Ty::Enum("Json".into());
            let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&json_ty))?;
            return Ok((format!("(ax_json_decimal_text {a})"), da));
        }
        let bfn = builtin_id(op);
        if matches!(
            bfn,
            Some(
                registry::BuiltinFn::TextToBytes
                    | registry::BuiltinFn::BytesToText
                    | registry::BuiltinFn::BytesToHex
                    | registry::BuiltinFn::BytesFromHex
                    | registry::BuiltinFn::BytesToBase64
                    | registry::BuiltinFn::BytesFromBase64
                    | registry::BuiltinFn::PercentEncode
                    | registry::BuiltinFn::PercentDecode
                    | registry::BuiltinFn::UrlParse
                    | registry::BuiltinFn::UrlParseQuery
            )
        ) {
            if x.1.len() != 1 {
                return Err(format!("{op} expects one argument").into());
            }
            let (arg_ty, smt_name) = match bfn {
                Some(registry::BuiltinFn::TextToBytes) => (Ty::Text, "ax_text_to_bytes"),
                Some(registry::BuiltinFn::BytesToText) => (Ty::Bytes, "ax_bytes_to_text"),
                Some(registry::BuiltinFn::BytesToHex) => (Ty::Bytes, "ax_bytes_to_hex"),
                Some(registry::BuiltinFn::BytesFromHex) => (Ty::Text, "ax_bytes_from_hex"),
                Some(registry::BuiltinFn::BytesToBase64) => (Ty::Bytes, "ax_bytes_to_base64"),
                Some(registry::BuiltinFn::BytesFromBase64) => (Ty::Text, "ax_bytes_from_base64"),
                Some(registry::BuiltinFn::PercentEncode) => (Ty::Text, "ax_percent_encode"),
                Some(registry::BuiltinFn::PercentDecode) => (Ty::Text, "ax_percent_decode"),
                Some(registry::BuiltinFn::UrlParse) => (Ty::Text, "ax_url_parse"),
                Some(registry::BuiltinFn::UrlParseQuery) => (Ty::Text, "ax_url_parse_query"),
                _ => unreachable!(),
            };
            let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&arg_ty))?;
            return Ok((format!("({smt_name} {a})"), da));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::UrlFormat) {
            if x.1.len() != 1 {
                return Err("url_format expects one argument".into());
            }
            let url_ty = Ty::Record("Url".into());
            let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&url_ty))?;
            return Ok((format!("(ax_url_format {a})"), da));
        }
        if builtin_id(op) == Some(registry::BuiltinFn::UrlFormatQuery) {
            if x.1.len() != 1 {
                return Err("url_format_query expects one argument".into());
            }
            let map_ty = Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text));
            let (a, da) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&map_ty))?;
            return Ok((format!("(ax_url_format_query {a})"), da));
        }
        if matches!(
            bfn,
            Some(registry::BuiltinFn::HttpParseRequest | registry::BuiltinFn::HttpParseResponse)
        ) {
            if x.1.len() != 1 {
                return Err(format!("{op} expects one argument").into());
            }
            let (a, da) =
                self.encode_typed(&x.1[0], state, old, bound, result, Some(&Ty::Bytes))?;
            let smt_name = if bfn == Some(registry::BuiltinFn::HttpParseRequest) {
                "ax_http_parse_request"
            } else {
                "ax_http_parse_response"
            };
            return Ok((format!("({smt_name} {a})"), da));
        }
        if matches!(
            bfn,
            Some(registry::BuiltinFn::HttpFormatRequest | registry::BuiltinFn::HttpFormatResponse)
        ) {
            if x.1.len() != 1 {
                return Err(format!("{op} expects one argument").into());
            }
            let (record, smt_name) = if bfn == Some(registry::BuiltinFn::HttpFormatRequest) {
                ("HttpRequest", "ax_http_format_request")
            } else {
                ("HttpResponse", "ax_http_format_response")
            };
            let record_ty = Ty::Record(record.into());
            let (a, da) =
                self.encode_typed(&x.1[0], state, old, bound, result, Some(&record_ty))?;
            return Ok((format!("({smt_name} {a})"), da));
        }
        if matches!(
            bfn,
            Some(
                registry::BuiltinFn::HttpHeaderGet
                    | registry::BuiltinFn::HttpHeaderPut
                    | registry::BuiltinFn::HttpHeaderRemove
            )
        ) {
            let expected_len = if bfn == Some(registry::BuiltinFn::HttpHeaderPut) {
                3
            } else {
                2
            };
            if x.1.len() != expected_len {
                return Err(format!("{op} expects {expected_len} arguments").into());
            }
            let map_ty = Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text));
            let (map, dm) = self.encode_typed(&x.1[0], state, old, bound, result, Some(&map_ty))?;
            let (name, dn) = self.encode_header_name_arg(&x.1[1], state, old, bound, result)?;
            if bfn == Some(registry::BuiltinFn::HttpHeaderPut) {
                let (value, dv) =
                    self.encode_typed(&x.1[2], state, old, bound, result, Some(&Ty::Text))?;
                return Ok((
                    format!("(ax_http_header_put {map} {name} {value})"),
                    and_s(and_s(dm, dn), dv),
                ));
            }
            let smt_name = if bfn == Some(registry::BuiltinFn::HttpHeaderGet) {
                "ax_http_header_get"
            } else {
                "ax_http_header_remove"
            };
            return Ok((format!("({smt_name} {map} {name})"), and_s(dm, dn)));
        }
        Err(format!("unsupported data builtin {op}").into())
    }

    fn encode_header_name_arg(
        &mut self,
        x: &E,
        state: &State,
        old: Option<&State>,
        bound: &Map<String, SVal>,
        result: Option<&SVal>,
    ) -> R<(String, String)> {
        let (op, _) = split_node_id(x.0.as_str());
        if op == "text_lit"
            && let Some(child) = x.1.first()
            && child.1.is_empty()
        {
            return Ok((smt_string(&child.0.to_ascii_lowercase()), "true".into()));
        }
        let (term, def) = self.encode_typed(x, state, old, bound, result, Some(&Ty::Text))?;
        Ok((format!("(ax_http_lower {term})"), def))
    }

    fn array_from_term(&self, elem: &Ty, term: &str) -> ArrVal {
        let key = arr_key(elem);
        ArrVal {
            len: format!("(ax_alen_{key} {term})"),
            elems: format!("(ax_adata_{key} {term})"),
            elem: elem.clone(),
        }
    }

    fn array_val(
        &mut self,
        x: &E,
        state: &State,
        old: Option<&State>,
        bound: &Map<String, SVal>,
    ) -> R<(ArrVal, String)> {
        if builtin_id(&x.0) == Some(registry::BuiltinFn::Old) && x.1.len() == 1 {
            let old = old.ok_or("old is not available in this context")?;
            return self.array_val(&x.1[0], old, None, bound);
        }
        if x.1.is_empty() {
            if let Some(a) = state.arrays.get(&x.0) {
                return Ok((a.clone(), "true".into()));
            }
            if let Some(v) = bound.get(&x.0)
                && let Ty::Array(elem) | Ty::Slice(elem) = &v.ty
            {
                return Ok((self.array_from_term(elem, &v.term), "true".into()));
            }
            if let Some(v) = state.vars.get(&x.0)
                && let Ty::Array(elem) | Ty::Slice(elem) = &v.ty
            {
                return Ok((self.array_from_term(elem, &v.term), "true".into()));
            }
        }
        let ty = self.infer_ty(x, state, bound, None)?;
        match ty {
            Ty::Array(elem) | Ty::Slice(elem) => {
                let (term, def) = self.encode(x, state, old, bound, None)?;
                Ok((self.array_from_term(&elem, &term), def))
            }
            _ => Err("array expression must be an array or slice".into()),
        }
    }
}

/// Exact UTF-8 length of `length(text_to_bytes("literal"))`, which keeps
/// literal slice bounds provable without a quantified string-length axiom.
fn literal_text_bytes_len(x: &E) -> Option<usize> {
    let (op, _) = split_node_id(x.0.as_str());
    if builtin_id(op) != Some(registry::BuiltinFn::TextToBytes) || x.1.len() != 1 {
        return None;
    }
    let (inner_op, _) = split_node_id(x.1[0].0.as_str());
    if inner_op != "text_lit" {
        return None;
    }
    let child = x.1[0].1.first()?;
    child.1.is_empty().then_some(child.0.len())
}

fn is_data_builtin(op: &str) -> bool {
    registry::is_data_builtin_op(op)
}

fn builtin_id(op: &str) -> Option<registry::BuiltinFn> {
    op.strip_prefix('@').and_then(registry::builtin_fn_id)
}

fn encode_to_smt(vc: &mut Vc, x: &E, state: &State, old: Option<&State>) -> R<(String, String)> {
    vc.encode(x, state, old, &Map::new(), None)
}

fn encode_expected(
    vc: &mut Vc,
    x: &E,
    state: &State,
    old: Option<&State>,
    expected: Option<&Ty>,
) -> R<(String, String)> {
    vc.encode_typed(x, state, old, &Map::new(), None, expected)
}

fn array_elem_domain_formula(vc: &mut Vc, elem: &Ty, len: &str, elems: &str) -> R<String> {
    let q = vc.smt.fresh_bound("q");
    let dom = vc.domain(elem, &format!("(select {elems} {q})"))?;
    Ok(if dom == "true" {
        "true".into()
    } else {
        format!("(forall (({q} Int)) (=> (and (<= 0 {q}) (< {q} {len})) {dom}))")
    })
}

fn check_defined(vc: &mut Vc, ctx: &[String], def: String, label: &str) {
    let sites = vc.take_sites(&def);
    if def != "true" {
        vc.smt
            .obligation(format!("{label}: definedness"), ctx, def, sites);
    }
}

fn check_goal(vc: &mut Vc, ctx: &[String], goal: String, label: &str) {
    let sites = vc.take_sites(&goal);
    if goal != "true" {
        vc.smt.obligation(label.to_string(), ctx, goal, sites);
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
        let erased = erase_view(ty);
        match &erased {
            Ty::Bool
            | Ty::Int(..)
            | Ty::Text
            | Ty::Bytes
            | Ty::Slice(_)
            | Ty::Record(_)
            | Ty::Enum(_)
            | Ty::Option(_)
            | Ty::Result(..)
            | Ty::List(_)
            | Ty::Map(..)
            | Ty::Set(_)
            | Ty::Task(_)
            | Ty::Channel(_)
            | Ty::View(_) => {
                let sort = sort_of(ty)?;
                let sym = vc.smt.fresh_const(&format!("s_{name}"), &sort);
                if matches!(ty, Ty::Bool | Ty::Int(..)) {
                    vc.smt.input_bindings.push((name.clone(), sym.clone()));
                }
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
            let (term, def) = encode_expected(vc, expr, &path.state, None, Some(ty))?;
            check_defined(vc, &ctx, def.clone(), "return value");
            let ctx2 = add_ctx(&ctx, &[def]);
            check_domain(vc, &ctx2, ty, &term, "return result domain")?;
            vc.flush_proofs(&ctx2);
            let res = SVal {
                term,
                ty: ty.clone(),
            };
            let env = path.state.vars.clone();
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

fn builtin_post_assumptions(name: &str, fresh: &str, arg_terms: &[String]) -> Vec<String> {
    use registry::BuiltinProc as P;
    match registry::builtin_proc_id(name) {
        Some(P::NowMs) => vec![format!("(>= {fresh} 0)")],
        Some(P::RandomBounded) => vec![
            format!("(>= {fresh} 0)"),
            format!("(< {fresh} {})", arg_terms[0]),
        ],
        Some(P::SchedulerNew) => vec![format!("(> {fresh} 0)")],
        _ => vec![],
    }
}

fn network_key_term(request_term: &str) -> String {
    format!("(f_NetworkRequest$idempotency_key {request_term})")
}

fn network_result_model(
    vc: &mut Vc,
    proc: registry::BuiltinProc,
    arg_terms: &[String],
    state: &mut State,
    fresh: &str,
    ty: &Ty,
) -> R<(String, Vec<String>)> {
    use registry::BuiltinProc as P;
    let ok_ty = Ty::Record("HttpResponse".into());
    let err_ty = Ty::Enum("NetworkError".into());
    let sort = sort_of(ty)?;
    let key = network_key_term(&arg_terms[0]);
    let (results, present) = match &state.net_cache {
        Some(cache) => (cache.results.clone(), cache.present.clone()),
        None => {
            let results = vc
                .smt
                .fresh_const("net_results", &format!("(Array String {sort})"));
            let present = vc.smt.fresh_const("net_present", "(Array String Bool)");
            state.net_cache = Some(NetCache {
                results: results.clone(),
                present: present.clone(),
            });
            (results, present)
        }
    };
    let cached = format!("(select {results} {key})");
    let present_term = format!("(select {present} {key})");
    let cond = if proc == P::NetworkRetry {
        present_term.clone()
    } else {
        format!("(and (> (str.len {key}) 0) {present_term})")
    };
    let term = format!("(ite {cond} {cached} {fresh})");
    let ok_tag = res_tag("ok", &ok_ty, &err_ty);
    let cached_is_ok = format!("((_ is {ok_tag}) {cached})");
    let term_is_ok = format!("((_ is {ok_tag}) {term})");
    let guard = if proc == P::NetworkRetry {
        term_is_ok
    } else {
        format!("(and (> (str.len {key}) 0) {term_is_ok})")
    };
    let new_results = format!("(ite {guard} (store {results} {key} {term}) {results})");
    let new_present = format!("(ite {guard} (store {present} {key} true) {present})");
    state.net_cache = Some(NetCache {
        results: new_results,
        present: new_present,
    });
    let mut assumptions = vec![format!("(=> {present_term} {cached_is_ok})")];
    let dom = vc.domain(ty, &term)?;
    if dom != "true" {
        assumptions.push(dom);
    }
    Ok((term, assumptions))
}

fn exec_async_builtin_call(
    vc: &mut Vc,
    base: &[String],
    path: &Path,
    name: &str,
    args: &[E],
    mode: &CallMode,
) -> R<Path> {
    let ctx = add_ctx(base, &path.assume);
    let mut types: Vec<Ty> = Vec::new();
    let mut expected: Vec<Ty> = Vec::new();
    match name {
        "channel_new" | "task_cancelled" => {}
        "channel_send" => {
            let t0 = vc.infer_ty(&args[0], &path.state, &Map::new(), None)?;
            let Ty::Channel(inner) = t0.clone() else {
                return Err("channel_send expects a Channel<T> handle".into());
            };
            expected.push(t0);
            expected.push(inner.as_ref().clone());
        }
        "channel_recv" | "channel_try_recv" | "channel_close" | "channel_is_closed" => {
            let t0 = vc.infer_ty(&args[0], &path.state, &Map::new(), None)?;
            if !matches!(t0, Ty::Channel(_)) {
                return Err(format!("{name} expects a Channel<T> handle").into());
            }
            expected.push(t0);
        }
        "select_recv" => {
            let t0 = vc.infer_ty(&args[0], &path.state, &Map::new(), None)?;
            if !matches!(t0, Ty::List(ref inner) if matches!(**inner, Ty::Channel(_))) {
                return Err("select_recv expects List<Channel<T>>".into());
            }
            expected.push(t0);
            expected.push(int_ty());
        }
        "await" | "await_timeout" => {
            let t0 = vc.infer_ty(&args[0], &path.state, &Map::new(), None)?;
            if !matches!(t0, Ty::Task(_)) {
                return Err(format!("{name} expects a Task<T> handle").into());
            }
            expected.push(t0);
            if name == "await_timeout" {
                expected.push(int_ty());
            }
        }
        "cancel" => {
            let t0 = vc.infer_ty(&args[0], &path.state, &Map::new(), None)?;
            if !matches!(t0, Ty::Task(_)) {
                return Err("cancel expects a Task<T> handle".into());
            }
            expected.push(t0);
        }
        _ => return Err(format!("unknown async builtin {name}").into()),
    }
    let mut arg_terms = Vec::new();
    let mut arg_assumes = Vec::new();
    for (i, arg) in args.iter().enumerate() {
        let ty = expected[i].clone();
        let (term, def) = encode_expected(vc, arg, &path.state, None, Some(&ty))?;
        let ctx_now = add_ctx(&ctx, &arg_assumes);
        check_defined(vc, &ctx_now, def.clone(), "async argument definedness");
        let ctx2 = add_ctx(&ctx_now, std::slice::from_ref(&def));
        check_domain(vc, &ctx2, &ty, &term, "async argument domain")?;
        let dom = vc.domain(&ty, &term)?;
        arg_assumes.push(def);
        if dom != "true" {
            arg_assumes.push(dom);
        }
        arg_terms.push(term);
        types.push(ty);
    }
    if matches!(name, "select_recv" | "await_timeout") {
        let pre_ctx = add_ctx(&ctx, &arg_assumes);
        vc.flush_proofs(&pre_ctx);
        check_goal(
            vc,
            &pre_ctx,
            format!("(>= {} -1)", arg_terms[1]),
            "precondition of async timeout: timeout_ms >= -1",
        );
    }
    let mode_ty = match mode {
        CallMode::Discard => None,
        CallMode::Bind { ty, .. } => Some(ty.clone()),
        CallMode::Assign { name } => Some(
            path.state
                .vars
                .get(name)
                .ok_or_else(|| format!("unknown variable {name}"))?
                .ty
                .clone(),
        ),
    };
    let out_ty: Option<Ty> = match name {
        "channel_new" => match mode_ty {
            Some(t @ Ty::Channel(_)) => Some(t),
            _ => return Err("channel_new requires Channel<T> type context".into()),
        },
        "channel_recv" | "channel_try_recv" => match &types[0] {
            Ty::Channel(inner) => Some(Ty::Option(inner.clone())),
            _ => return Err("channel_recv expects a Channel<T> handle".into()),
        },
        "channel_is_closed" | "task_cancelled" => Some(Ty::Bool),
        "select_recv" => match &types[0] {
            Ty::List(item) => match &**item {
                Ty::Channel(inner) => Some(Ty::Option(inner.clone())),
                _ => return Err("select_recv expects List<Channel<T>>".into()),
            },
            _ => return Err("select_recv expects List<Channel<T>>".into()),
        },
        "await" | "await_timeout" => match &types[0] {
            Ty::Task(inner) => Some(Ty::Option(inner.clone())),
            _ => return Err("await expects a Task<T> handle".into()),
        },
        _ => None,
    };
    let mut result_state = path.state.clone();
    match (mode, out_ty) {
        (CallMode::Discard, None) => {}
        (CallMode::Discard, Some(_)) => {
            return Err(format!("call to {name} returns a value; bind it").into());
        }
        (CallMode::Bind { name: var, ty, .. }, Some(src_ty)) => {
            if !kind_compatible(&src_ty, ty) || !kind_compatible(ty, &src_ty) {
                return Err(format!("type mismatch binding result of {name}").into());
            }
            let sort = sort_of(ty)?;
            let fresh = vc.smt.fresh_const("io_res", &sort);
            let dom = vc.domain(ty, &fresh)?;
            let mut assume = path.assume.clone();
            if dom != "true" {
                assume.push(dom);
            }
            if name == "channel_new" {
                assume.push(format!("(> {fresh} 0)"));
            }
            result_state.vars.insert(
                var.clone(),
                SVal {
                    term: fresh,
                    ty: ty.clone(),
                },
            );
            return Ok(Path {
                state: result_state,
                assume,
                control: Control::Normal,
            });
        }
        (CallMode::Assign { name: var }, Some(src_ty)) => {
            let target = result_state
                .vars
                .get(var)
                .cloned()
                .ok_or_else(|| format!("unknown variable {var}"))?;
            if !kind_compatible(&src_ty, &target.ty) || !kind_compatible(&target.ty, &src_ty) {
                return Err(format!("type mismatch assigning result of {name}").into());
            }
            let sort = sort_of(&target.ty)?;
            let fresh = vc.smt.fresh_const("io_res", &sort);
            let dom = vc.domain(&target.ty, &fresh)?;
            let mut assume = path.assume.clone();
            if dom != "true" {
                assume.push(dom);
            }
            result_state.vars.insert(
                var.clone(),
                SVal {
                    term: fresh,
                    ty: target.ty,
                },
            );
            return Ok(Path {
                state: result_state,
                assume,
                control: Control::Normal,
            });
        }
        (_, None) => return Err(format!("procedure {name} has no result").into()),
    }
    Ok(Path {
        state: result_state,
        assume: path.assume.clone(),
        control: Control::Normal,
    })
}

fn exec_spawn_call(
    vc: &mut Vc,
    base: &[String],
    path: &Path,
    callee: &Proc,
    args: &[E],
    target_name: &Option<String>,
    target_ty: &Option<Ty>,
) -> R<Path> {
    let ctx = add_ctx(base, &path.assume);
    let mut arg_terms = Vec::new();
    let mut arg_defs = Vec::new();
    for ((_, pty), arg) in callee.args.iter().zip(args) {
        if matches!(pty, Ty::Array(_) | Ty::Slice(_)) {
            return Err("spawn arguments cannot be arrays or slices".into());
        }
        let (term, def) = encode_expected(vc, arg, &path.state, None, Some(pty))?;
        check_defined(vc, &ctx, def.clone(), "spawn argument definedness");
        arg_terms.push(term);
        arg_defs.push(def);
    }
    let ctx2 = add_ctx(&ctx, &arg_defs);
    let mut callee_pre = State::default();
    for (((formal, pty), _), term) in callee.args.iter().zip(args).zip(&arg_terms) {
        check_domain(vc, &ctx2, pty, term, "spawn argument domain")?;
        callee_pre.vars.insert(
            formal.clone(),
            SVal {
                term: term.clone(),
                ty: pty.clone(),
            },
        );
    }
    vc.flush_proofs(&ctx2);
    let (pterm, pdef) = encode_to_smt(vc, &callee.p, &callee_pre, None)?;
    check_defined(vc, &ctx2, pdef.clone(), "spawn callee precondition definedness");
    check_goal(
        vc,
        &add_ctx(&ctx2, &[pdef]),
        pterm,
        "spawn callee precondition",
    );
    let mut result_state = path.state.clone();
    let mut assume = path.assume.clone();
    if let (Some(var), Some(var_ty)) = (target_name, target_ty) {
        match (&callee.out, var_ty) {
            (Some(out_ty), Ty::Task(inner)) => {
                let expected = Ty::Task(Box::new(out_ty.clone()));
                if !kind_compatible(inner, out_ty) || !kind_compatible(&expected, var_ty) {
                    return Err("spawn binding type mismatch".into());
                }
            }
            _ => return Err("spawn binding type must be Task<T>".into()),
        }
        let sort = sort_of(var_ty)?;
        let fresh = vc.smt.fresh_const("spawn_task", &sort);
        assume.push(format!("(> {fresh} 0)"));
        result_state.vars.insert(
            var.clone(),
            SVal {
                term: fresh,
                ty: var_ty.clone(),
            },
        );
    } else if let Some(var_ty) = target_ty {
        let _ = var_ty;
        return Err("malformed spawn binding".into());
    }
    Ok(Path {
        state: result_state,
        assume,
        control: Control::Normal,
    })
}

fn exec_builtin_call(
    vc: &mut Vc,
    base: &[String],
    path: &Path,
    name: &str,
    args: &[E],
    mode: &CallMode,
) -> R<Path> {
    let (arg_types, out_ty, _effect) =
        registry::builtin_proc(name).ok_or_else(|| format!("unknown builtin {name}"))?;
    let ctx = add_ctx(base, &path.assume);
    let mut arg_terms = vec![];
    let mut arg_assumes = vec![];
    for (arg, pty) in args.iter().zip(&arg_types) {
        let (term, def) = encode_expected(vc, arg, &path.state, None, Some(pty))?;
        let ctx_now = add_ctx(&ctx, &arg_assumes);
        check_defined(vc, &ctx_now, def.clone(), "builtin argument definedness");
        let ctx2 = add_ctx(&ctx_now, std::slice::from_ref(&def));
        check_domain(vc, &ctx2, pty, &term, "builtin argument domain")?;
        let dom = vc.domain(pty, &term)?;
        arg_assumes.push(def);
        if dom != "true" {
            arg_assumes.push(dom);
        }
        arg_terms.push(term);
    }
    let pre_ctx = add_ctx(&ctx, &arg_assumes);
    vc.flush_proofs(&pre_ctx);
    use registry::BuiltinProc as P;
    match registry::builtin_proc_id(name) {
        Some(P::SleepMs) => {
            check_goal(
                vc,
                &pre_ctx,
                format!("(>= {} 0)", arg_terms[0]),
                "precondition of sleep_ms: non-negative duration",
            );
        }
        Some(P::RandomBounded) => {
            check_goal(
                vc,
                &pre_ctx,
                format!("(> {} 0)", arg_terms[0]),
                "precondition of random_bounded: positive bound",
            );
        }
        Some(P::SchedulerSchedule) => {
            check_goal(
                vc,
                &pre_ctx,
                format!("(> {} 0)", arg_terms[0]),
                "precondition of scheduler_schedule: positive scheduler handle",
            );
            check_goal(
                vc,
                &pre_ctx,
                format!("(> {} 0)", arg_terms[1]),
                "precondition of scheduler_schedule: positive event id",
            );
            check_goal(
                vc,
                &pre_ctx,
                format!("(>= {} 0)", arg_terms[2]),
                "precondition of scheduler_schedule: non-negative due time",
            );
        }
        Some(P::SchedulerCancel | P::SchedulerTake) => {
            check_goal(
                vc,
                &pre_ctx,
                format!("(> {} 0)", arg_terms[0]),
                "precondition of scheduler operation: positive scheduler handle",
            );
            check_goal(
                vc,
                &pre_ctx,
                format!("(> {} 0)", arg_terms[1]),
                "precondition of scheduler operation: positive event id",
            );
        }
        Some(P::SchedulerNextDue) => {
            check_goal(
                vc,
                &pre_ctx,
                format!("(> {} 0)", arg_terms[0]),
                "precondition of scheduler_next_due: positive scheduler handle",
            );
            check_goal(
                vc,
                &pre_ctx,
                format!("(>= {} 0)", arg_terms[1]),
                "precondition of scheduler_next_due: non-negative now",
            );
        }
        Some(P::NetworkRetry) => {
            let key = network_key_term(&arg_terms[0]);
            check_goal(
                vc,
                &pre_ctx,
                format!("(>= {} 1)", arg_terms[1]),
                "precondition of network_retry: positive max_attempts",
            );
            check_goal(
                vc,
                &pre_ctx,
                format!("(> (str.len {key}) 0)"),
                "precondition of network_retry: non-empty idempotency_key",
            );
        }
        _ => {}
    }
    let mut result_state = path.state.clone();
    match (mode, out_ty) {
        (CallMode::Discard, None) => {}
        (CallMode::Discard, Some(_)) => {
            return Err(format!("call to {name} returns a value; bind it").into());
        }
        (CallMode::Bind { name: var, ty, .. }, Some(src_ty)) => {
            if !kind_compatible(&src_ty, ty) {
                return Err(format!("type mismatch binding result of {name}").into());
            }
            let sort = sort_of(ty)?;
            let fresh = vc.smt.fresh_const("io_res", &sort);
            let dom = vc.domain(ty, &fresh)?;
            let mut assume = path.assume.clone();
            if dom != "true" {
                assume.push(dom);
            }
            assume.extend(builtin_post_assumptions(name, &fresh, &arg_terms));
            let mut bound_term = fresh;
            if let Some(proc_id) = registry::builtin_proc_id(name)
                && matches!(
                    proc_id,
                    registry::BuiltinProc::NetworkRequest | registry::BuiltinProc::NetworkRetry
                )
            {
                let (term, extra) = network_result_model(
                    vc,
                    proc_id,
                    &arg_terms,
                    &mut result_state,
                    &bound_term,
                    ty,
                )?;
                assume.extend(extra);
                bound_term = term;
            }
            result_state.vars.insert(
                var.clone(),
                SVal {
                    term: bound_term,
                    ty: ty.clone(),
                },
            );
            return Ok(Path {
                state: result_state,
                assume,
                control: Control::Normal,
            });
        }
        (CallMode::Assign { name: var }, Some(src_ty)) => {
            let target = result_state
                .vars
                .get(var)
                .cloned()
                .ok_or_else(|| format!("unknown variable {var}"))?;
            if !kind_compatible(&src_ty, &target.ty) {
                return Err(format!("type mismatch assigning result of {name}").into());
            }
            let sort = sort_of(&target.ty)?;
            let fresh = vc.smt.fresh_const("io_res", &sort);
            let dom = vc.domain(&target.ty, &fresh)?;
            let mut assume = path.assume.clone();
            if dom != "true" {
                assume.push(dom);
            }
            assume.extend(builtin_post_assumptions(name, &fresh, &arg_terms));
            let mut assigned_term = fresh;
            if let Some(proc_id) = registry::builtin_proc_id(name)
                && matches!(
                    proc_id,
                    registry::BuiltinProc::NetworkRequest | registry::BuiltinProc::NetworkRetry
                )
            {
                let (term, extra) = network_result_model(
                    vc,
                    proc_id,
                    &arg_terms,
                    &mut result_state,
                    &assigned_term,
                    &target.ty,
                )?;
                assume.extend(extra);
                assigned_term = term;
            }
            result_state.vars.insert(
                var.clone(),
                SVal {
                    term: assigned_term,
                    ty: target.ty,
                },
            );
            return Ok(Path {
                state: result_state,
                assume,
                control: Control::Normal,
            });
        }
        (_, None) => return Err(format!("procedure {name} has no result").into()),
    }
    Ok(Path {
        state: result_state,
        assume: path.assume.clone(),
        control: Control::Normal,
    })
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
            let (term, def) = encode_expected(vc, arg, &path.state, None, Some(pty))?;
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
            let dom = array_elem_domain_formula(vc, elem, &arr.len, &arr.elems)?;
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
    vc.flush_proofs(&ctx2);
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
    let mut cond_ctx = base.to_vec();
    cond_ctx.extend(inv_loop_defs.iter().cloned());
    cond_ctx.extend(inv_loop_terms.iter().cloned());
    check_defined(
        vc,
        &cond_ctx,
        cond_def.clone(),
        "loop condition definedness",
    );
    let mut cond_proof_ctx = cond_ctx.clone();
    if cond_def != "true" {
        cond_proof_ctx.push(cond_def.clone());
    }
    vc.flush_proofs(&cond_proof_ctx);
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
                    let (term, def) = encode_expected(vc, init, &path.state, None, Some(ty))?;
                    check_defined(vc, &ctx, def.clone(), "local initializer");
                    let ctx2 = add_ctx(&ctx, &[def]);
                    check_domain(vc, &ctx2, ty, &term, "local initializer domain")?;
                    let dom = vc.domain(ty, &term)?;
                    let mut proof_ctx = ctx2.clone();
                    if dom != "true" {
                        proof_ctx.push(dom.clone());
                    }
                    vc.flush_proofs(&proof_ctx);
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
                    let (term, def) =
                        encode_expected(vc, value, &path.state, None, Some(&target.ty))?;
                    check_defined(vc, &ctx, def.clone(), "assignment definedness");
                    let ctx2 = add_ctx(&ctx, &[def]);
                    check_domain(vc, &ctx2, &target.ty, &term, "assignment domain")?;
                    let dom = vc.domain(&target.ty, &term)?;
                    let mut proof_ctx = ctx2.clone();
                    if dom != "true" {
                        proof_ctx.push(dom.clone());
                    }
                    vc.flush_proofs(&proof_ctx);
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
                    node,
                } => {
                    let arr = path
                        .state
                        .arrays
                        .get(array)
                        .cloned()
                        .ok_or_else(|| format!("unknown array {array}"))?;
                    let (idx, di) = encode_to_smt(vc, index, &path.state, None)?;
                    let (val, dv) = encode_expected(vc, value, &path.state, None, Some(&arr.elem))?;
                    check_defined(vc, &ctx, di.clone(), "array index definedness");
                    check_defined(vc, &ctx, dv.clone(), "array value definedness");
                    let ctx2 = add_ctx(&ctx, &[di.clone(), dv.clone()]);
                    let bounds = format!("(and (<= 0 {idx}) (< {idx} {}))", arr.len);
                    if *node != 0 {
                        vc.pending_sites.push(PendingSite {
                            node_id: *node,
                            kind: ProofKind::BoundsWrite,
                            condition: bounds.clone(),
                        });
                    }
                    check_goal(vc, &ctx2, bounds, "array index bounds");
                    check_domain(vc, &ctx2, &arr.elem, &val, "array element domain")?;
                    vc.flush_proofs(&add_ctx(&ctx, &[di, dv]));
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
                Stmt::Provide { .. } => {
                    return Err("provide is only allowed inside test declarations".into());
                }
                Stmt::Assert(cond, _, node) => {
                    let (t, d) = encode_to_smt(vc, cond, &path.state, None)?;
                    check_defined(vc, &ctx, d.clone(), "assert definedness");
                    let ctx2 = add_ctx(&ctx, std::slice::from_ref(&d));
                    vc.flush_proofs(&ctx2);
                    if *node != 0 {
                        vc.pending_sites.push(PendingSite {
                            node_id: *node,
                            kind: ProofKind::AssertTrue,
                            condition: t.clone(),
                        });
                    }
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
                    vc.flush_proofs(&cond_ctx);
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
                    if async_builtin_kind(callee_name).is_some() {
                        let out = exec_async_builtin_call(vc, base, &path, callee_name, args, mode)?;
                        next.push(out);
                    } else if registry::builtin_proc(callee_name).is_some() {
                        let out = exec_builtin_call(vc, base, &path, callee_name, args, mode)?;
                        next.push(out);
                    } else {
                        let callee = vc
                            .procs
                            .get(callee_name)
                            .cloned()
                            .ok_or_else(|| format!("unknown procedure {callee_name}"))?;
                        let out = exec_call(vc, proc, base, &path, &callee, args, mode)?;
                        next.push(out);
                    }
                }
                Stmt::Spawn {
                    name,
                    ty,
                    proc: callee_name,
                    args,
                    ..
                } => {
                    let callee = vc
                        .procs
                        .get(callee_name)
                        .cloned()
                        .ok_or_else(|| format!("unknown procedure {callee_name}"))?;
                    let out = exec_spawn_call(vc, base, &path, &callee, args, name, ty)?;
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
    let (bt, bd) = encode_expected(vc, body, &state, None, Some(&f.out))?;
    check_defined(vc, &base, bd.clone(), "body definedness");
    let mut base2 = add_ctx(&base, &[bd]);
    base2.extend(vc.rec_assumptions.clone());
    check_domain(vc, &base2, &f.out, &bt, "body result domain")?;
    vc.flush_proofs(&base2);
    let result = SVal {
        term: bt,
        ty: f.out.clone(),
    };
    let env = state.vars.clone();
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
    let env = state.vars.clone();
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

fn extract_smt_model(
    z3: &str,
    script: &str,
    bindings: &[(String, String)],
    ms: u64,
    secs: u64,
) -> Env {
    if bindings.is_empty() {
        return Env::new();
    }
    let Some(pos) = script.rfind("(check-sat)") else {
        return Env::new();
    };
    let mut model_script = String::with_capacity(script.len() + 16);
    model_script.push_str(&script[..pos]);
    model_script.push_str("(check-sat)\n(get-model)\n");
    let Ok(mut child) = Command::new(z3)
        .args(["-in", "-smt2", &format!("-T:{secs}")])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    else {
        return Env::new();
    };
    if child
        .stdin
        .take()
        .is_none_or(|mut stdin| stdin.write_all(model_script.as_bytes()).is_err())
    {
        let _ = child.kill();
        let _ = child.wait();
        return Env::new();
    }
    let started = std::time::Instant::now();
    loop {
        if child.try_wait().ok().flatten().is_some() {
            break;
        }
        if started.elapsed() >= std::time::Duration::from_millis(ms.max(50)) {
            let _ = child.kill();
            let _ = child.wait();
            return Env::new();
        }
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
    let Ok(out) = child.wait_with_output() else {
        return Env::new();
    };
    let model = String::from_utf8_lossy(&out.stdout);
    let mut inputs = Env::new();
    for (name, term) in bindings {
        if let Some(value) = parse_smt_model_const(&model, term)
            && let Ok(n) = value.parse::<N>()
        {
            inputs.insert(name.clone(), n);
        }
    }
    inputs
}

fn parse_smt_model_const(model: &str, term: &str) -> Option<String> {
    let needle = format!("(define-fun {term} () ");
    let pos = model.find(&needle)?;
    let rest = &model[pos + needle.len()..];
    let mut parts = rest.split_whitespace();
    let sort = parts.next()?;
    let _ = sort;
    let first = parts.next()?;
    if first == "(-" {
        let magnitude = parts.next()?.trim_end_matches(')');
        return Some(format!("-{magnitude}"));
    }
    let digits = first.trim_end_matches(')');
    if digits == "true" {
        return Some("1".into());
    }
    if digits == "false" {
        return Some("0".into());
    }
    Some(digits.to_string())
}

fn is_fatal_verification_diag(diagnostic: &Diagnostic) -> bool {
    matches!(
        diagnostic.kind,
        Kind::Budget | Kind::Internal | Kind::NotApplicable
    )
}

enum SolverVerdict {
    Unsat,
    Sat,
}

fn run_z3_script(z3: &str, script: &str, ob: &Check, secs: u64) -> R<SolverVerdict> {
    budget::tick()?;
    let mut child = Command::new(z3)
        .args(["-in", "-smt2", &format!("-T:{secs}")])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| Diagnostic::new(Kind::NotApplicable, format!("solver unavailable: {e}")))?;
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
        if stdout.contains("timeout")
            || verdict == "unknown"
            || verdict.contains("timeout")
            || verdict.is_empty()
        {
            return Err(Diagnostic::new(
                Kind::Unknown,
                format!("solver timed out at {}", ob.label),
            )
            .with_obligation(ob.obligation.clone()));
        }
        return Err(Diagnostic::new(
            Kind::Internal,
            format!("solver error at {}: {}", ob.label, stderr.trim()),
        )
        .with_obligation(ob.obligation.clone()));
    }
    match verdict {
        "unsat" => Ok(SolverVerdict::Unsat),
        "sat" => Ok(SolverVerdict::Sat),
        "unknown" | "timeout" => Err(Diagnostic::new(
            Kind::Unknown,
            format!("solver returned unknown at {}", ob.label),
        )
        .with_obligation(ob.obligation.clone())),
        other => Err(Diagnostic::new(
            Kind::Internal,
            format!("unexpected solver verdict at {}: {other}", ob.label),
        )
        .with_obligation(ob.obligation.clone())),
    }
}

struct SemanticContext<'a> {
    module: &'a Module,
    function: &'a str,
}

fn refuted_diagnostic(ob: &Check, inputs: Env) -> Diagnostic {
    Diagnostic::new(
        Kind::Refuted(Box::new(Counterexample {
            obligation: ob.obligation.clone(),
            inputs,
            outputs: vec![],
        })),
        format!("counterexample: {}", ob.label),
    )
    .with_obligation(ob.obligation.clone())
}

fn solve_one_obligation(
    smt: &SmtBuilder,
    prelude: &str,
    z3: &str,
    ob: &Check,
    strict_proofs: bool,
    cache: &mut axiom::cache::CacheSession,
    semantic: Option<&SemanticContext<'_>>,
) -> R<()> {
    if strict_proofs {
        budget::tick()?;
        let variables = smt
            .decls
            .iter()
            .filter_map(|(name, sort)| match sort.as_str() {
                "Int" => Some((name.clone(), axiom::certificate::VarSort::Int)),
                "Bool" => Some((name.clone(), axiom::certificate::VarSort::Bool)),
                _ => None,
            })
            .collect();
        let problem =
            axiom::certificate::Problem::new(variables, ob.assumptions.clone(), ob.goal.clone());
        if let Err(error) = axiom::certificate::prove_and_verify(&problem) {
            return Err(Diagnostic::new(
                Kind::Unknown,
                format!("strict proofs: {error} at {}", ob.label),
            )
            .with_obligation(ob.obligation.clone()));
        }
        return Ok(());
    }
    let ms = budget::remaining_ms()?.clamp(100, 5000);
    let secs = ms.div_ceil(1000).max(1);
    let mut script = format!(
        "(set-option :timeout {ms})\n(set-option :memory_max_size {})\n{}",
        budget::memory_mb(),
        prelude
    );
    script += &format!("; obligation: {}\n", ob.label);
    for a in &ob.assumptions {
        script += &format!("(assert {a})\n");
    }
    script += &format!("(assert (not {}))\n(check-sat)\n", ob.goal);

    let semantic_postcondition = (ob.label == "postcondition").then_some(semantic).flatten();

    let mut fingerprint = None;
    if cache.enabled() {
        let solver = cache.solver(z3).map_err(|error| {
            Diagnostic::new(Kind::NotApplicable, format!("solver unavailable: {error}"))
                .with_obligation(ob.obligation.clone())
        })?;
        if let Ok(fp) = axiom::cache::fingerprint(&script, axiom::cache::ENCODING_VERSION, &solver)
        {
            fingerprint = Some(fp);
        }
    }

    if let Some(fp) = &fingerprint {
        if cache.reads()
            && let Some(entry) = cache.lookup(fp)
            && entry.confirmed
        {
            match entry.verdict {
                axiom::cache::Verdict::Unsat if entry.witness.is_none() => {
                    cache.record_hit();
                    if cache.verify_hits() {
                        budget::text(script.len())?;
                        match run_z3_script(z3, &script, ob, secs) {
                            Ok(SolverVerdict::Unsat) => cache.record_verified_hit(),
                            Ok(SolverVerdict::Sat) => {
                                return Err(Diagnostic::new(
                                    Kind::Internal,
                                    format!(
                                        "cache verification mismatch at {}: cached unsat, solver returned sat",
                                        ob.label
                                    ),
                                )
                                .with_obligation(ob.obligation.clone()));
                            }
                            Err(error) => {
                                return Err(Diagnostic::new(
                                    Kind::Internal,
                                    format!(
                                        "cache verification mismatch at {}: cached unsat, fresh verification failed: {error}",
                                        ob.label
                                    ),
                                )
                                .with_obligation(ob.obligation.clone()));
                            }
                        }
                    }
                    return Ok(());
                }
                axiom::cache::Verdict::Sat => {
                    let cached_inputs = semantic_postcondition
                        .zip(entry.witness.as_ref())
                        .and_then(|(semantic, witness)| {
                            crate::testing::confirm_cached_postcondition(
                                semantic.module,
                                semantic.function,
                                witness,
                            )
                        });
                    if let Some(inputs) = cached_inputs {
                        cache.record_hit();
                        cache.record_reused_refuted();
                        if cache.verify_hits() {
                            budget::text(script.len())?;
                            match run_z3_script(z3, &script, ob, secs) {
                                Ok(SolverVerdict::Sat) => cache.record_verified_hit(),
                                Ok(SolverVerdict::Unsat) => {
                                    return Err(Diagnostic::new(
                                        Kind::Internal,
                                        format!(
                                            "cache verification mismatch at {}: cached sat, solver returned unsat",
                                            ob.label
                                        ),
                                    )
                                    .with_obligation(ob.obligation.clone()));
                                }
                                Err(error) => {
                                    return Err(Diagnostic::new(
                                        Kind::Internal,
                                        format!(
                                            "cache verification mismatch at {}: cached sat, fresh verification failed: {error}",
                                            ob.label
                                        ),
                                    )
                                    .with_obligation(ob.obligation.clone()));
                                }
                            }
                        }
                        return Err(refuted_diagnostic(ob, inputs));
                    }
                    if cache.verify_hits() && semantic_postcondition.is_some() {
                        return Err(Diagnostic::new(
                            Kind::Internal,
                            format!(
                                "cache verification mismatch at {}: cached sat witness failed semantic confirmation",
                                ob.label
                            ),
                        )
                        .with_obligation(ob.obligation.clone()));
                    }
                }
                _ => {}
            }
        }
        cache.record_miss();
    } else if cache.enabled() {
        cache.record_miss();
    }

    budget::text(script.len())?;
    match run_z3_script(z3, &script, ob, secs)? {
        SolverVerdict::Unsat => {
            if cache.writes()
                && let Some(fp) = &fingerprint
            {
                let entry =
                    axiom::cache::CacheEntry::new(fp, axiom::cache::Verdict::Unsat, None, true);
                if cache.put(&entry).is_ok() {
                    cache.record_write();
                }
            }
            Ok(())
        }
        SolverVerdict::Sat => {
            let inputs = extract_smt_model(z3, &script, &smt.input_bindings, ms, secs);
            if let Some(semantic) = semantic_postcondition
                && cache.writes()
                && let Some(fp) = &fingerprint
                && let Some(witness) = crate::testing::confirm_postcondition_counterexample(
                    semantic.module,
                    semantic.function,
                    &inputs,
                )
            {
                let entry = axiom::cache::CacheEntry::new(
                    fp,
                    axiom::cache::Verdict::Sat,
                    Some(witness),
                    true,
                );
                if cache.put(&entry).is_ok() {
                    cache.record_write();
                }
            }
            Err(refuted_diagnostic(ob, inputs))
        }
    }
}

fn run_solver(
    smt: &SmtBuilder,
    z3: &str,
    all_errors: bool,
    strict_proofs: bool,
    cache: &mut axiom::cache::CacheSession,
    semantic: Option<&SemanticContext<'_>>,
) -> Vec<Diagnostic> {
    let mut declarations = String::new();
    for (name, sort) in &smt.decls {
        declarations += &format!("(declare-const {name} {sort})\n");
    }
    let mut extra_decls = String::new();
    for decl in &smt.extra_decls {
        extra_decls += decl;
        extra_decls.push('\n');
    }
    let prelude = format!("{}{extra_decls}{declarations}", smt.datatypes);
    let mut diagnostics = Vec::new();
    for ob in &smt.obligations {
        if let Err(error) =
            solve_one_obligation(smt, &prelude, z3, ob, strict_proofs, cache, semantic)
        {
            let fatal = is_fatal_verification_diag(&error);
            diagnostics.push(error);
            if !all_errors || fatal {
                break;
            }
        }
    }
    diagnostics
}

fn collect_all_types(
    ty: &Ty,
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<Ty>,
) -> R<()> {
    let key = format!("{ty:?}");
    if !seen.insert(key) {
        return Ok(());
    }
    out.push(ty.clone());
    match ty {
        Ty::Bool | Ty::Int(..) | Ty::Text | Ty::Bytes => {}
        Ty::View(inner) => collect_all_types(inner, records, enums, seen, out)?,
        Ty::Array(elem) | Ty::Slice(elem) | Ty::Option(elem) | Ty::List(elem) => {
            collect_all_types(elem, records, enums, seen, out)?;
        }
        Ty::Result(ok, err) => {
            collect_all_types(ok, records, enums, seen, out)?;
            collect_all_types(err, records, enums, seen, out)?;
        }
        Ty::Map(key, value) => {
            collect_all_types(key, records, enums, seen, out)?;
            collect_all_types(value, records, enums, seen, out)?;
            collect_all_types(&Ty::Option(value.clone()), records, enums, seen, out)?;
        }
        Ty::Set(inner) => {
            collect_all_types(inner, records, enums, seen, out)?;
        }
        Ty::Task(_) | Ty::Channel(_) => {}
        Ty::Record(name) => {
            if let Some(rec) = records.get(name) {
                for (_, fty) in &rec.fields {
                    collect_all_types(fty, records, enums, seen, out)?;
                }
            }
        }
        Ty::Enum(name) => {
            if let Some(decl) = enums.get(name) {
                for (_, payload) in &decl.variants {
                    for pty in payload {
                        collect_all_types(pty, records, enums, seen, out)?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn emit_list_functions(
    elem: &Ty,
    out: &mut String,
    with_axioms: bool,
    ext_ops: &BTreeSet<&'static str>,
    with_arrays: bool,
) -> R<()> {
    let extended = !ext_ops.is_empty();
    let lsort = list_sort(elem);
    let esort = sort_of(elem)?;
    let len = list_fn("len", elem);
    let get = list_fn("get", elem);
    let empty = list_fn("empty", elem);
    let single = list_fn("singleton", elem);
    let prepend = list_fn("prepend", elem);
    let append = list_fn("append", elem);
    let head = list_fn("head", elem);
    let tail = list_fn("tail", elem);
    let reverse = list_fn("reverse", elem);
    let slice = list_fn("slice", elem);
    let contains = list_fn("contains", elem);
    let index_of = list_fn("index_of", elem);
    let insert = list_fn("insert", elem);
    let remove = list_fn("remove", elem);
    let sort = list_fn("sort", elem);
    let from_arr = list_fn("from_arr", elem);
    let to_arr = list_fn("to_arr", elem);
    let head_opt_sort = sort_of(&Ty::Option(Box::new(elem.clone())))?;
    let head_none = opt_tag("none", elem);
    let head_some = opt_tag("some", elem);
    let list_ty = Ty::List(Box::new(elem.clone()));
    let list_opt_sort = sort_of(&Ty::Option(Box::new(list_ty.clone())))?;
    let list_none = opt_tag("none", &list_ty);
    let list_some = opt_tag("some", &list_ty);
    let list_some_sel = opt_sel("some", &list_ty);
    let arr_sort = format!("Arr_{}", arr_key(elem));
    let alen = format!("ax_alen_{}", arr_key(elem));
    let adata = format!("ax_adata_{}", arr_key(elem));
    out.push_str(&format!("(declare-fun {len} ({lsort}) Int)\n"));
    out.push_str(&format!("(declare-fun {get} ({lsort} Int) {esort})\n"));
    out.push_str(&format!("(declare-fun {empty} () {lsort})\n"));
    out.push_str(&format!("(declare-fun {single} ({esort}) {lsort})\n"));
    out.push_str(&format!(
        "(declare-fun {prepend} ({esort} {lsort}) {lsort})\n"
    ));
    out.push_str(&format!(
        "(declare-fun {append} ({lsort} {lsort}) {lsort})\n"
    ));
    if extended {
        out.push_str(&format!(
            "(declare-fun {head} ({lsort}) {head_opt_sort})\n"
        ));
        out.push_str(&format!("(declare-fun {tail} ({lsort}) {lsort})\n"));
        out.push_str(&format!("(declare-fun {reverse} ({lsort}) {lsort})\n"));
        out.push_str(&format!(
            "(declare-fun {slice} ({lsort} Int Int) {lsort})\n"
        ));
        out.push_str(&format!(
            "(declare-fun {contains} ({lsort} {esort}) Bool)\n"
        ));
        out.push_str(&format!(
            "(declare-fun {index_of} ({lsort} {esort}) Int)\n"
        ));
        out.push_str(&format!(
            "(declare-fun {insert} ({lsort} Int {esort}) {list_opt_sort})\n"
        ));
        out.push_str(&format!(
            "(declare-fun {remove} ({lsort} Int) {list_opt_sort})\n"
        ));
        if matches!(elem, Ty::Int(..) | Ty::Text) {
            out.push_str(&format!("(declare-fun {sort} ({lsort}) {lsort})\n"));
        }
        if with_arrays {
            out.push_str(&format!(
                "(declare-fun {from_arr} ({arr_sort}) {lsort})\n"
            ));
            out.push_str(&format!(
                "(declare-fun {to_arr} ({lsort}) {arr_sort})\n"
            ));
        }
    }
    if !with_axioms {
        return Ok(());
    }
    out.push_str(&format!(
        "(assert (forall ((l {lsort})) (>= ({len} l) 0)))\n"
    ));
    out.push_str(&format!("(assert (= ({len} {empty}) 0))\n"));
    out.push_str(&format!(
        "(assert (forall ((x {esort})) (= ({len} ({single} x)) 1)))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((x {esort}) (l {lsort})) (= ({len} ({prepend} x l)) (+ 1 ({len} l)))))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((a {lsort}) (b {lsort})) (= ({len} ({append} a b)) (+ ({len} a) ({len} b)))))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((x {esort}) (l {lsort})) (= ({get} ({prepend} x l) 0) x)))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((x {esort}) (l {lsort}) (i Int)) (=> (> i 0) (= ({get} ({prepend} x l) i) ({get} l (- i 1))))))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((x {esort})) (= ({get} ({single} x) 0) x)))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((a {lsort}) (b {lsort}) (i Int)) (=> (and (>= i 0) (< i ({len} a))) (= ({get} ({append} a b) i) ({get} a i)))))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((a {lsort}) (b {lsort}) (i Int)) (=> (and (>= i ({len} a)) (< i (+ ({len} a) ({len} b)))) (= ({get} ({append} a b) i) ({get} b (- i ({len} a)))))))\n"
    ));
    if !extended {
        return Ok(());
    }
    if ext_ops.contains("head") {
        out.push_str(&format!(
            "(assert (forall ((l {lsort})) (= ({head} l) (ite (= ({len} l) 0) {head_none} ({head_some} ({get} l 0))))))\n"
        ));
    }
    if ext_ops.contains("tail") {
        out.push_str(&format!(
            "(assert (forall ((l {lsort})) (= ({len} ({tail} l)) (ite (= ({len} l) 0) 0 (- ({len} l) 1)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int)) (=> (and (>= i 0) (< i ({len} ({tail} l)))) (= ({get} ({tail} l) i) ({get} l (+ i 1))))))\n"
        ));
    }
    if ext_ops.contains("reverse") {
        out.push_str(&format!(
            "(assert (forall ((l {lsort})) (= ({len} ({reverse} l)) ({len} l))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int)) (=> (and (>= i 0) (< i ({len} l))) (= ({get} ({reverse} l) i) ({get} l (- ({len} l) (+ i 1)))))))\n"
        ));
    }
    if ext_ops.contains("slice") {
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (lo Int) (hi Int)) (=> (and (<= 0 lo) (<= lo hi) (<= hi ({len} l))) (= ({len} ({slice} l lo hi)) (- hi lo)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (lo Int) (hi Int) (i Int)) (=> (and (<= 0 lo) (<= lo hi) (<= hi ({len} l)) (<= 0 i) (< i (- hi lo))) (= ({get} ({slice} l lo hi) i) ({get} l (+ lo i))))))\n"
        ));
    }
    if ext_ops.contains("contains") {
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (x {esort})) (= ({contains} l x) (>= ({index_of} l x) 0))))\n"
        ));
    }
    if ext_ops.contains("contains") || ext_ops.contains("index_of") {
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (x {esort})) (and (>= ({index_of} l x) -1) (<= ({index_of} l x) ({len} l)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (x {esort})) (=> (>= ({index_of} l x) 0) (and (< ({index_of} l x) ({len} l)) (= ({get} l ({index_of} l x)) x)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (x {esort}) (j Int)) (=> (and (>= j 0) (< j ({index_of} l x))) (not (= ({get} l j) x)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (x {esort})) (=> (= ({index_of} l x) -1) (forall ((j Int)) (=> (and (>= j 0) (< j ({len} l))) (not (= ({get} l j) x)))))))\n"
        ));
    }
    if ext_ops.contains("insert") {
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int) (x {esort})) (=> (and (<= 0 i) (<= i ({len} l))) ((_ is {list_some}) ({insert} l i x)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int) (x {esort})) (=> (and (<= 0 i) (<= i ({len} l))) (= ({len} ({list_some_sel} ({insert} l i x))) (+ ({len} l) 1)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int) (x {esort}) (j Int)) (=> (and (<= 0 i) (<= i ({len} l)) (<= 0 j) (< j (+ ({len} l) 1))) (= ({get} ({list_some_sel} ({insert} l i x)) j) (ite (< j i) ({get} l j) (ite (= j i) x ({get} l (- j 1))))))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int) (x {esort})) (=> (not (and (<= 0 i) (<= i ({len} l)))) (= ({insert} l i x) {list_none}))))\n"
        ));
    }
    if ext_ops.contains("remove") {
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int)) (=> (and (<= 0 i) (< i ({len} l))) ((_ is {list_some}) ({remove} l i)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int)) (=> (and (<= 0 i) (< i ({len} l))) (= ({len} ({list_some_sel} ({remove} l i))) (- ({len} l) 1)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int) (j Int)) (=> (and (<= 0 i) (< i ({len} l)) (<= 0 j) (< j (- ({len} l) 1))) (= ({get} ({list_some_sel} ({remove} l i)) j) (ite (< j i) ({get} l j) ({get} l (+ j 1)))))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int)) (=> (not (and (<= 0 i) (< i ({len} l)))) (= ({remove} l i) {list_none}))))\n"
        ));
    }
    if ext_ops.contains("sort") && matches!(elem, Ty::Int(..) | Ty::Text) {
        let le = if matches!(elem, Ty::Text) {
            "str.<="
        } else {
            "<="
        };
        out.push_str(&format!(
            "(assert (forall ((l {lsort})) (= ({len} ({sort} l)) ({len} l))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int) (j Int)) (=> (and (<= 0 i) (< i j) (< j ({len} l))) ({le} ({get} ({sort} l) i) ({get} ({sort} l) j)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (x {esort})) (= ({contains} ({sort} l) x) ({contains} l x))))\n"
        ));
    }
    if with_arrays && ext_ops.contains("from_arr") {
        out.push_str(&format!(
            "(assert (forall ((a {arr_sort})) (= ({len} ({from_arr} a)) ({alen} a))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((a {arr_sort}) (i Int)) (=> (and (<= 0 i) (< i ({alen} a))) (= ({get} ({from_arr} a) i) (select ({adata} a) i)))))\n"
        ));
    }
    if with_arrays && ext_ops.contains("to_arr") {
        out.push_str(&format!(
            "(assert (forall ((l {lsort})) (= ({alen} ({to_arr} l)) ({len} l))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((l {lsort}) (i Int)) (=> (and (<= 0 i) (< i ({len} l))) (= (select ({adata} ({to_arr} l)) i) ({get} l i)))))\n"
        ));
    }
    Ok(())
}

fn emit_map_functions(
    key: &Ty,
    value: &Ty,
    out: &mut String,
    with_axioms: bool,
    ext_ops: &BTreeSet<&'static str>,
) -> R<()> {
    let extended = !ext_ops.is_empty();
    let msort = map_sort(key, value);
    let ksort = sort_of(key)?;
    let vsort = sort_of(value)?;
    let optsort = sort_of(&Ty::Option(Box::new(value.clone())))?;
    let none = opt_tag("none", value);
    let some = opt_tag("some", value);
    let empty = map_fn("empty", key, value);
    let size = map_fn("size", key, value);
    let put = map_fn("put", key, value);
    let get = map_fn("get", key, value);
    let contains = map_fn("contains", key, value);
    let remove = map_fn("remove", key, value);
    let keys = map_fn("keys", key, value);
    let values = map_fn("values", key, value);
    let merge = map_fn("merge", key, value);
    let key_list = list_sort(key);
    let value_list = list_sort(value);
    let key_len = list_fn("len", key);
    let key_get = list_fn("get", key);
    let key_contains = list_fn("contains", key);
    let value_len = list_fn("len", value);
    let value_get = list_fn("get", value);
    out.push_str(&format!("(declare-fun {empty} () {msort})\n"));
    out.push_str(&format!("(declare-fun {size} ({msort}) Int)\n"));
    out.push_str(&format!(
        "(declare-fun {put} ({msort} {ksort} {vsort}) {msort})\n"
    ));
    out.push_str(&format!(
        "(declare-fun {get} ({msort} {ksort}) {optsort})\n"
    ));
    out.push_str(&format!(
        "(declare-fun {contains} ({msort} {ksort}) Bool)\n"
    ));
    if extended {
        out.push_str(&format!(
            "(declare-fun {remove} ({msort} {ksort}) {msort})\n"
        ));
        out.push_str(&format!("(declare-fun {keys} ({msort}) {key_list})\n"));
        out.push_str(&format!(
            "(declare-fun {values} ({msort}) {value_list})\n"
        ));
        out.push_str(&format!(
            "(declare-fun {merge} ({msort} {msort}) {msort})\n"
        ));
    }
    if !with_axioms {
        return Ok(());
    }
    out.push_str(&format!(
        "(assert (forall ((m {msort})) (>= ({size} m) 0)))\n"
    ));
    out.push_str(&format!("(assert (= ({size} {empty}) 0))\n"));
    out.push_str(&format!(
        "(assert (forall ((k {ksort})) (not ({contains} {empty} k))))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((k {ksort})) (= ({get} {empty} k) {none})))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((m {msort}) (k {ksort}) (v {vsort})) (= ({contains} ({put} m k v) k) true)))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((m {msort}) (k {ksort}) (v {vsort})) (= ({get} ({put} m k v) k) ({some} v))))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((m {msort}) (k1 {ksort}) (k2 {ksort}) (v {vsort})) (=> (not (= k1 k2)) (= ({contains} ({put} m k1 v) k2) ({contains} m k2)))))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((m {msort}) (k1 {ksort}) (k2 {ksort}) (v {vsort})) (=> (not (= k1 k2)) (= ({get} ({put} m k1 v) k2) ({get} m k2)))))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((m {msort}) (k {ksort}) (v {vsort})) (= ({size} ({put} m k v)) (ite ({contains} m k) ({size} m) (+ ({size} m) 1)))))\n"
    ));
    if !extended {
        return Ok(());
    }
    if ext_ops.contains("remove") {
        out.push_str(&format!(
            "(assert (forall ((m {msort}) (k1 {ksort}) (k2 {ksort})) (= ({contains} ({remove} m k1) k2) (and (not (= k1 k2)) ({contains} m k2)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((m {msort}) (k1 {ksort}) (k2 {ksort})) (= ({get} ({remove} m k1) k2) (ite (= k1 k2) {none} ({get} m k2)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((m {msort}) (k {ksort})) (= ({size} ({remove} m k)) (ite ({contains} m k) (- ({size} m) 1) ({size} m)))))\n"
        ));
    }
    if ext_ops.contains("keys") || ext_ops.contains("values") {
        out.push_str(&format!(
            "(assert (forall ((m {msort})) (= ({key_len} ({keys} m)) ({size} m))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((m {msort}) (i Int)) (=> (and (<= 0 i) (< i ({size} m))) ({contains} m ({key_get} ({keys} m) i)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((m {msort}) (k {ksort})) (= ({key_contains} ({keys} m) k) ({contains} m k))))\n"
        ));
    }
    if ext_ops.contains("values") {
        out.push_str(&format!(
            "(assert (forall ((m {msort})) (= ({value_len} ({values} m)) ({size} m))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((m {msort}) (i Int)) (=> (and (<= 0 i) (< i ({size} m))) (= ({get} m ({key_get} ({keys} m) i)) ({some} ({value_get} ({values} m) i))))))\n"
        ));
    }
    if ext_ops.contains("merge") {
        out.push_str(&format!(
            "(assert (forall ((a {msort}) (b {msort}) (k {ksort})) (= ({contains} ({merge} a b) k) (or ({contains} a k) ({contains} b k)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((a {msort}) (b {msort}) (k {ksort})) (= ({get} ({merge} a b) k) (ite ({contains} b k) ({get} b k) ({get} a k)))))\n"
        ));
        out.push_str(&format!(
            "(assert (forall ((a {msort}) (b {msort})) (and (>= ({size} ({merge} a b)) ({size} a)) (>= ({size} ({merge} a b)) ({size} b)) (<= ({size} ({merge} a b)) (+ ({size} a) ({size} b))))))\n"
        ));
    }
    Ok(())
}

fn emit_set_functions(elem: &Ty, out: &mut String, with_axioms: bool) -> R<()> {
    // A Set is encoded as an SMT array from element to Bool. Arrays are
    // extensional in SMT-LIB, so equality of Set values matches the native
    // runtime: insert(insert(empty, 1), 2) equals insert(insert(empty, 2), 1).
    // Only `size` is uninterpreted; membership, insert and remove are fixed
    // by the array semantics (select/store) and need no extra axioms.
    let esort = sort_of(elem)?;
    let ssort = format!("(Array {esort} Bool)");
    let empty = set_fn("empty", elem);
    let size = set_fn("size", elem);
    let insert = set_fn("insert", elem);
    let remove = set_fn("remove", elem);
    let contains = set_fn("contains", elem);
    out.push_str(&format!(
        "(define-fun {empty} () {ssort} ((as const {ssort}) false))\n"
    ));
    out.push_str(&format!("(declare-fun {size} ({ssort}) Int)\n"));
    out.push_str(&format!(
        "(define-fun {insert} ((s {ssort}) (x {esort})) {ssort} (store s x true))\n"
    ));
    out.push_str(&format!(
        "(define-fun {remove} ((s {ssort}) (x {esort})) {ssort} (store s x false))\n"
    ));
    out.push_str(&format!(
        "(define-fun {contains} ((s {ssort}) (x {esort})) Bool (select s x))\n"
    ));
    if !with_axioms {
        return Ok(());
    }
    out.push_str(&format!(
        "(assert (forall ((s {ssort})) (>= ({size} s) 0)))\n"
    ));
    out.push_str(&format!("(assert (= ({size} {empty}) 0))\n"));
    out.push_str(&format!(
        "(assert (forall ((s {ssort}) (x {esort})) (= ({size} ({insert} s x)) (ite ({contains} s x) ({size} s) (+ ({size} s) 1)))))\n"
    ));
    out.push_str(&format!(
        "(assert (forall ((s {ssort}) (x {esort})) (= ({size} ({remove} s x)) (ite ({contains} s x) (- ({size} s) 1) ({size} s)))))\n"
    ));
    Ok(())
}

fn emit_datatype(
    ty: &Ty,
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
    emitted: &mut BTreeSet<String>,
    out: &mut String,
) -> R<()> {
    match ty {
        Ty::Bool | Ty::Int(..) | Ty::Text | Ty::Bytes | Ty::Task(_) | Ty::Channel(_) => Ok(()),
        Ty::View(inner) => emit_datatype(inner, records, enums, emitted, out),
        Ty::Record(name) => {
            let key = format!("R_{name}");
            if !emitted.insert(key) {
                return Ok(());
            }
            let rec = records
                .get(name)
                .ok_or_else(|| format!("unknown record {name}"))?;
            for (_, fty) in &rec.fields {
                emit_datatype(fty, records, enums, emitted, out)?;
            }
            let selectors = rec
                .fields
                .iter()
                .map(|(field, fty)| Ok(format!("(f_{name}${field} {})", sort_of(fty)?)))
                .collect::<R<Vec<_>>>()?
                .join(" ");
            let ctor = if selectors.is_empty() {
                format!("mk_{name}")
            } else {
                format!("(mk_{name} {selectors})")
            };
            out.push_str(&format!("(declare-datatypes ((R_{name} 0)) (({ctor})))\n"));
            Ok(())
        }
        Ty::Enum(name) => {
            let key = format!("E_{name}");
            if !emitted.insert(key) {
                return Ok(());
            }
            let decl = enums
                .get(name)
                .ok_or_else(|| format!("unknown enum {name}"))?;
            for (_, payload) in &decl.variants {
                for pty in payload {
                    emit_datatype(pty, records, enums, emitted, out)?;
                }
            }
            let variants = decl
                .variants
                .iter()
                .map(|(variant, payload)| {
                    let tag = smt_enum_tag(name, variant);
                    if payload.is_empty() {
                        Ok(tag)
                    } else {
                        Ok(format!(
                            "({tag} {})",
                            payload
                                .iter()
                                .enumerate()
                                .map(|(i, pty)| Ok(format!(
                                    "({} {})",
                                    smt_enum_sel(name, variant, i),
                                    sort_of(pty)?
                                )))
                                .collect::<R<Vec<_>>>()?
                                .join(" ")
                        ))
                    }
                })
                .collect::<R<Vec<_>>>()?
                .join(" ");
            out.push_str(&format!(
                "(declare-datatypes ((E_{name} 0)) (({variants})))\n"
            ));
            Ok(())
        }
        Ty::Option(inner) => {
            let key = format!("Opt_{}", opt_key(inner));
            if !emitted.insert(key.clone()) {
                return Ok(());
            }
            emit_datatype(inner, records, enums, emitted, out)?;
            let sort = sort_of(inner)?;
            let none = opt_tag("none", inner);
            let some = opt_tag("some", inner);
            let sel = opt_sel("some", inner);
            let variants = format!("{none} ({some} ({sel} {sort}))");
            out.push_str(&format!("(declare-datatypes (({key} 0)) (({variants})))\n"));
            Ok(())
        }
        Ty::Result(ok, err) => {
            let key = format!("Res_{}", res_key(ok, err));
            if !emitted.insert(key.clone()) {
                return Ok(());
            }
            emit_datatype(ok, records, enums, emitted, out)?;
            emit_datatype(err, records, enums, emitted, out)?;
            let ok_sort = sort_of(ok)?;
            let err_sort = sort_of(err)?;
            let ok_tag = res_tag("ok", ok, err);
            let err_tag = res_tag("err", ok, err);
            let ok_sel = res_sel("ok", ok, err);
            let err_sel = res_sel("err", ok, err);
            let variants =
                format!("({ok_tag} ({ok_sel} {ok_sort})) ({err_tag} ({err_sel} {err_sort}))");
            out.push_str(&format!("(declare-datatypes (({key} 0)) (({variants})))\n"));
            Ok(())
        }
        Ty::Array(elem) | Ty::Slice(elem) => {
            let key = format!("Arr_{}", arr_key(elem));
            if !emitted.insert(key.clone()) {
                return Ok(());
            }
            emit_datatype(elem, records, enums, emitted, out)?;
            let sort = sort_of(elem)?;
            let len = format!("ax_alen_{}", arr_key(elem));
            let data = format!("ax_adata_{}", arr_key(elem));
            let ctor = format!(
                "(mkarr_{} ({len} Int) ({data} (Array Int {sort})))",
                arr_key(elem)
            );
            out.push_str(&format!("(declare-datatypes (({key} 0)) (({ctor})))\n"));
            Ok(())
        }
        Ty::List(elem) => {
            let key = list_sort(elem);
            if !emitted.insert(key) {
                return Ok(());
            }
            emit_datatype(elem, records, enums, emitted, out)?;
            Ok(())
        }
        Ty::Map(key_ty, value_ty) => {
            let key = map_sort(key_ty, value_ty);
            if !emitted.insert(key) {
                return Ok(());
            }
            emit_datatype(key_ty, records, enums, emitted, out)?;
            emit_datatype(value_ty, records, enums, emitted, out)?;
            Ok(())
        }
        Ty::Set(elem) => {
            let key = set_sort(elem);
            if !emitted.insert(key) {
                return Ok(());
            }
            emit_datatype(elem, records, enums, emitted, out)?;
            Ok(())
        }
    }
}

fn collect_stmt_all_types(
    stmts: &[Stmt],
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<Ty>,
) -> R<()> {
    for stmt in stmts {
        match stmt {
            Stmt::Let { ty, .. } => collect_all_types(ty, records, enums, seen, out)?,
            Stmt::Call {
                mode: CallMode::Bind { ty, .. },
                ..
            } => collect_all_types(ty, records, enums, seen, out)?,
            Stmt::Spawn { ty: Some(ty), .. } => {
                collect_all_types(ty, records, enums, seen, out)?
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_stmt_all_types(then_body, records, enums, seen, out)?;
                collect_stmt_all_types(else_body, records, enums, seen, out)?;
            }
            Stmt::While { body, .. } | Stmt::Block(body) => {
                collect_stmt_all_types(body, records, enums, seen, out)?;
            }
            _ => {}
        }
    }
    Ok(())
}

#[derive(Default)]
struct DataFeatures {
    json: bool,
    list: bool,
    map: bool,
    set: bool,
    list_ops: bool,
    map_ops: bool,
    list_ext: BTreeSet<&'static str>,
    map_ext: BTreeSet<&'static str>,
    set_ops: bool,
    split_join: bool,
    text_find: bool,
    network: bool,
    bytes: bool,
    bytes_type: bool,
    url: bool,
    url_type: bool,
    url_query: bool,
    http: bool,
    http_type: bool,
    http_headers: bool,
}

fn scan_feature_expr(x: &E, features: &mut DataFeatures) {
    let (op, _) = split_node_id(x.0.as_str());
    if is_index_op(op) {
        features.list_ops = true;
    }
    match op.strip_prefix('@').and_then(registry::builtin_fn_id) {
        Some(
            registry::BuiltinFn::JsonParse
            | registry::BuiltinFn::JsonEncode
            | registry::BuiltinFn::JsonDecimal
            | registry::BuiltinFn::JsonDecimalText,
        ) => {
            features.json = true;
        }
        Some(registry::BuiltinFn::Split | registry::BuiltinFn::Join) => {
            features.list = true;
            features.list_ops = true;
            features.split_join = true;
        }
        Some(registry::BuiltinFn::ListEmpty) => features.list = true,
        Some(
            registry::BuiltinFn::ListSingleton
            | registry::BuiltinFn::ListPrepend
            | registry::BuiltinFn::ListAppend,
        ) => {
            features.list = true;
            features.list_ops = true;
        }
        Some(
            registry::BuiltinFn::ListHead
            | registry::BuiltinFn::ListTail
            | registry::BuiltinFn::ListReverse
            | registry::BuiltinFn::ListSlice
            | registry::BuiltinFn::ListContains
            | registry::BuiltinFn::ListIndexOf
            | registry::BuiltinFn::ListInsert
            | registry::BuiltinFn::ListRemove
            | registry::BuiltinFn::ListSort
            | registry::BuiltinFn::ArrayToList
            | registry::BuiltinFn::ListToArray,
        ) => {
            let name = match registry::builtin_fn_id(op.strip_prefix('@').unwrap_or(op)).unwrap() {
                registry::BuiltinFn::ListHead => "head",
                registry::BuiltinFn::ListTail => "tail",
                registry::BuiltinFn::ListReverse => "reverse",
                registry::BuiltinFn::ListSlice => "slice",
                registry::BuiltinFn::ListContains => "contains",
                registry::BuiltinFn::ListIndexOf => "index_of",
                registry::BuiltinFn::ListInsert => "insert",
                registry::BuiltinFn::ListRemove => "remove",
                registry::BuiltinFn::ListSort => "sort",
                registry::BuiltinFn::ArrayToList => "from_arr",
                _ => "to_arr",
            };
            features.list = true;
            features.list_ops = true;
            features.list_ext.insert(name);
        }
        Some(registry::BuiltinFn::MapEmpty) => features.map = true,
        Some(
            registry::BuiltinFn::MapPut
            | registry::BuiltinFn::MapGet
            | registry::BuiltinFn::MapContains
            | registry::BuiltinFn::MapSize,
        ) => {
            features.map = true;
            features.map_ops = true;
        }
        Some(
            registry::BuiltinFn::MapRemove
            | registry::BuiltinFn::MapKeys
            | registry::BuiltinFn::MapValues
            | registry::BuiltinFn::MapMerge,
        ) => {
            let name = match registry::builtin_fn_id(op.strip_prefix('@').unwrap_or(op)).unwrap() {
                registry::BuiltinFn::MapRemove => "remove",
                registry::BuiltinFn::MapKeys => "keys",
                registry::BuiltinFn::MapValues => "values",
                _ => "merge",
            };
            features.map = true;
            features.map_ops = true;
            features.list_ops = true;
            features.map_ext.insert(name);
        }
        Some(registry::BuiltinFn::SetEmpty) => features.set = true,
        Some(
            registry::BuiltinFn::SetInsert
            | registry::BuiltinFn::SetRemove
            | registry::BuiltinFn::SetContains
            | registry::BuiltinFn::SetSize,
        ) => {
            features.set = true;
            features.set_ops = true;
        }
        Some(registry::BuiltinFn::Length) => features.list_ops = true,
        Some(registry::BuiltinFn::TextIndexOf) => features.text_find = true,
        Some(
            registry::BuiltinFn::TextToBytes
            | registry::BuiltinFn::BytesToText
            | registry::BuiltinFn::BytesToHex
            | registry::BuiltinFn::BytesFromHex
            | registry::BuiltinFn::BytesToBase64
            | registry::BuiltinFn::BytesFromBase64,
        ) => features.bytes = true,
        Some(registry::BuiltinFn::PercentEncode | registry::BuiltinFn::PercentDecode) => {
            features.bytes = true;
        }
        Some(registry::BuiltinFn::UrlParse | registry::BuiltinFn::UrlFormat) => {
            features.url = true;
        }
        Some(registry::BuiltinFn::UrlParseQuery | registry::BuiltinFn::UrlFormatQuery) => {
            features.url_query = true;
            features.url = true;
        }
        Some(
            registry::BuiltinFn::HttpParseRequest
            | registry::BuiltinFn::HttpFormatRequest
            | registry::BuiltinFn::HttpParseResponse
            | registry::BuiltinFn::HttpFormatResponse,
        ) => features.http = true,
        Some(
            registry::BuiltinFn::HttpHeaderGet
            | registry::BuiltinFn::HttpHeaderPut
            | registry::BuiltinFn::HttpHeaderRemove,
        ) => features.http_headers = true,
        _ => {
            if op.starts_with("enum_new:Json:") {
                features.json = true;
            }
        }
    }
    for child in &x.1 {
        scan_feature_expr(child, features);
    }
}

fn scan_feature_ty(ty: &Ty, features: &mut DataFeatures) {
    match ty {
        Ty::Bytes => features.bytes_type = true,
        Ty::Record(name) if name == "Url" => features.url_type = true,
        Ty::Record(name) if name == "HttpRequest" || name == "HttpResponse" => {
            features.http_type = true;
            features.bytes_type = true;
        }
        Ty::List(inner) => {
            features.list = true;
            scan_feature_ty(inner, features);
        }
        Ty::Map(key, value) => {
            features.map = true;
            scan_feature_ty(key, features);
            scan_feature_ty(value, features);
        }
        Ty::Set(inner) => {
            features.set = true;
            scan_feature_ty(inner, features);
        }
        Ty::Enum(name) if name == "Json" => features.json = true,
        Ty::Array(e) | Ty::Slice(e) | Ty::Option(e) => scan_feature_ty(e, features),
        Ty::Result(a, b) => {
            scan_feature_ty(a, features);
            scan_feature_ty(b, features);
        }
        _ => {}
    }
}

fn scan_feature_stmts(stmts: &[Stmt], features: &mut DataFeatures) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { ty, init, .. } => {
                scan_feature_ty(ty, features);
                scan_feature_expr(init, features);
            }
            Stmt::Assign { value, .. } => scan_feature_expr(value, features),
            Stmt::IndexAssign { index, value, .. } => {
                scan_feature_expr(index, features);
                scan_feature_expr(value, features);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                scan_feature_expr(cond, features);
                scan_feature_stmts(then_body, features);
                scan_feature_stmts(else_body, features);
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                scan_feature_expr(cond, features);
                for inv in invariants {
                    scan_feature_expr(inv, features);
                }
                for dec in decreases {
                    scan_feature_expr(dec, features);
                }
                scan_feature_stmts(body, features);
            }
            Stmt::Assert(expr, _, _) => scan_feature_expr(expr, features),
            Stmt::Return(Some(value)) => scan_feature_expr(value, features),
            Stmt::Block(body) => scan_feature_stmts(body, features),
            Stmt::Call { proc, args, mode } => {
                if matches!(
                    registry::builtin_proc_id(proc),
                    Some(
                        registry::BuiltinProc::NetworkRequest | registry::BuiltinProc::NetworkRetry
                    )
                ) {
                    features.network = true;
                }
                for arg in args {
                    scan_feature_expr(arg, features);
                }
                if let CallMode::Bind { ty, .. } = mode {
                    scan_feature_ty(ty, features);
                }
            }
            Stmt::Spawn { ty, args, .. } => {
                for arg in args {
                    scan_feature_expr(arg, features);
                }
                if let Some(ty) = ty {
                    scan_feature_ty(ty, features);
                }
            }
            _ => {}
        }
    }
}

fn module_data_features(module: &Module) -> DataFeatures {
    let mut features = DataFeatures::default();
    for rec in &module.records {
        for (_, ty) in &rec.fields {
            scan_feature_ty(ty, &mut features);
        }
        for inv in &rec.invariants {
            scan_feature_expr(inv, &mut features);
        }
    }
    for decl in &module.enums {
        for (_, payload) in &decl.variants {
            for ty in payload {
                scan_feature_ty(ty, &mut features);
            }
        }
    }
    for f in &module.funs {
        for (_, ty) in &f.args {
            scan_feature_ty(ty, &mut features);
        }
        scan_feature_ty(&f.out, &mut features);
        scan_feature_expr(&f.p, &mut features);
        scan_feature_expr(&f.q, &mut features);
        if let Some(body) = &f.body {
            scan_feature_expr(body, &mut features);
        }
        if let Some(dec) = &f.decreases {
            scan_feature_expr(dec, &mut features);
        }
    }
    for p in &module.procs {
        for (_, ty) in &p.args {
            scan_feature_ty(ty, &mut features);
        }
        if let Some(ty) = &p.out {
            scan_feature_ty(ty, &mut features);
        }
        scan_feature_expr(&p.p, &mut features);
        scan_feature_expr(&p.q, &mut features);
        scan_feature_stmts(&p.body, &mut features);
    }
    for decl in &module.concurrents {
        scan_feature_ty(&decl.state, &mut features);
        if let Some(ty) = &decl.abstract_ty {
            scan_feature_ty(ty, &mut features);
        }
        for inv in &decl.invariants {
            scan_feature_expr(inv, &mut features);
        }
        if let Some(term) = &decl.terminal {
            scan_feature_expr(term, &mut features);
        }
        for task in &decl.tasks {
            if let Some(rely) = &task.rely {
                scan_feature_expr(rely, &mut features);
            }
            if let Some(guarantee) = &task.guarantee {
                scan_feature_expr(guarantee, &mut features);
            }
        }
        for live in &decl.liveness {
            scan_feature_expr(&live.from, &mut features);
            scan_feature_expr(&live.to, &mut features);
            scan_feature_expr(&live.measure, &mut features);
        }
    }
    features
}

fn datatype_declarations(
    module: &Module,
    records: &Map<String, RecordDecl>,
    enums: &Map<String, EnumDecl>,
    compared: &BTreeSet<String>,
) -> R<String> {
    let features = module_data_features(module);
    let mut types = vec![];
    let mut seen = BTreeSet::new();
    for rec in &module.records {
        for (_, ty) in &rec.fields {
            collect_all_types(ty, records, enums, &mut seen, &mut types)?;
        }
    }
    for decl in &module.enums {
        for (_, payload) in &decl.variants {
            for ty in payload {
                collect_all_types(ty, records, enums, &mut seen, &mut types)?;
            }
        }
    }
    for f in &module.funs {
        for (_, ty) in &f.args {
            collect_all_types(ty, records, enums, &mut seen, &mut types)?;
        }
        collect_all_types(&f.out, records, enums, &mut seen, &mut types)?;
    }
    for p in &module.procs {
        for (_, ty) in &p.args {
            collect_all_types(ty, records, enums, &mut seen, &mut types)?;
        }
        if let Some(ty) = &p.out {
            collect_all_types(ty, records, enums, &mut seen, &mut types)?;
        }
        collect_stmt_all_types(&p.body, records, enums, &mut seen, &mut types)?;
    }
    for decl in &module.concurrents {
        collect_all_types(&decl.state, records, enums, &mut seen, &mut types)?;
        if let Some(ty) = &decl.abstract_ty {
            collect_all_types(ty, records, enums, &mut seen, &mut types)?;
        }
    }
    let mut roots = vec![
        Ty::Option(Box::new(Ty::Text)),
        Ty::Result(Box::new(int_ty()), Box::new(Ty::Text)),
        Ty::Result(Box::new(Ty::Bool), Box::new(Ty::Text)),
    ];
    let has_map_ext = !features.map_ext.is_empty();
    let has_list_ext = !features.list_ext.is_empty();
    if features.split_join || (features.list && !has_list_ext && !has_map_ext) {
        roots.push(Ty::List(Box::new(Ty::Text)));
    }
    if features.json {
        roots.push(Ty::Enum("Json".into()));
        roots.push(Ty::Result(
            Box::new(Ty::Enum("Json".into())),
            Box::new(Ty::Text),
        ));
        roots.push(Ty::Result(Box::new(Ty::Text), Box::new(Ty::Text)));
    }
    if features.network {
        roots.push(Ty::Record("NetworkRequest".into()));
        roots.push(Ty::Enum("NetworkError".into()));
        roots.push(Ty::Record("HttpResponse".into()));
        roots.push(Ty::Result(
            Box::new(Ty::Record("HttpResponse".into())),
            Box::new(Ty::Enum("NetworkError".into())),
        ));
    }
    let map_text_text = Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text));
    let result_text_text = Ty::Result(Box::new(Ty::Text), Box::new(Ty::Text));
    if features.bytes || features.http {
        roots.push(Ty::Bytes);
        roots.push(Ty::Result(Box::new(Ty::Bytes), Box::new(Ty::Text)));
        roots.push(result_text_text.clone());
    }
    if features.url || features.url_type {
        roots.push(Ty::Record("Url".into()));
    }
    if features.url {
        roots.push(Ty::Result(
            Box::new(Ty::Record("Url".into())),
            Box::new(Ty::Text),
        ));
        roots.push(result_text_text.clone());
    }
    if features.url_query {
        roots.push(map_text_text.clone());
        roots.push(Ty::Result(
            Box::new(map_text_text.clone()),
            Box::new(Ty::Text),
        ));
        roots.push(result_text_text.clone());
    }
    if features.http || features.http_type {
        roots.push(Ty::Record("HttpRequest".into()));
        roots.push(Ty::Record("HttpResponse".into()));
    }
    if features.http {
        roots.push(Ty::Result(
            Box::new(Ty::Record("HttpRequest".into())),
            Box::new(Ty::Text),
        ));
        roots.push(Ty::Result(
            Box::new(Ty::Record("HttpResponse".into())),
            Box::new(Ty::Text),
        ));
        roots.push(map_text_text.clone());
        roots.push(result_text_text.clone());
    }
    if features.http_headers {
        roots.push(map_text_text.clone());
        roots.push(result_text_text.clone());
    }
    for ty in &roots {
        collect_all_types(ty, records, enums, &mut seen, &mut types)?;
    }
    if has_map_ext {
        let mut extra = vec![];
        for ty in &types {
            if let Ty::Map(key, value) = ty {
                extra.push(Ty::List(key.clone()));
                extra.push(Ty::List(value.clone()));
            }
        }
        for ty in &extra {
            collect_all_types(ty, records, enums, &mut seen, &mut types)?;
        }
    }
    if has_list_ext || has_map_ext {
        let lists: Vec<Ty> = types
            .iter()
            .filter(|ty| matches!(ty, Ty::List(_)))
            .cloned()
            .collect();
        let mut extra = vec![];
        for ty in lists {
            if let Ty::List(elem) = ty {
                extra.push(Ty::Option(elem.clone()));
                extra.push(Ty::Option(Box::new(Ty::List(elem))));
            }
        }
        for ty in &extra {
            collect_all_types(ty, records, enums, &mut seen, &mut types)?;
        }
    }

    let array_elems: BTreeSet<String> = types
        .iter()
        .filter_map(|ty| match ty {
            Ty::Array(elem) | Ty::Slice(elem) => Some(ty_key(elem)),
            _ => None,
        })
        .collect();
    let mut sort_decls = BTreeSet::new();
    if features.bytes || features.http || features.bytes_type || features.http_type {
        sort_decls.insert("(declare-sort Bytes 0)".to_string());
    }
    for ty in &types {
        match ty {
            Ty::List(elem) => {
                sort_decls.insert(format!("(declare-sort {} 0)", list_sort(elem)));
            }
            Ty::Map(key, value) => {
                sort_decls.insert(format!("(declare-sort {} 0)", map_sort(key, value)));
                if has_map_ext {
                    sort_decls.insert(format!("(declare-sort {} 0)", list_sort(key)));
                    sort_decls.insert(format!("(declare-sort {} 0)", list_sort(value)));
                }
            }
            // Set sorts are SMT arrays (Array elem Bool), declared inline by
            // define-fun/declare-fun signatures; no uninterpreted sort is needed.
            Ty::Set(_) => {}
            _ => {}
        }
    }
    let mut out = String::new();
    for decl in sort_decls {
        out.push_str(&decl);
        out.push('\n');
    }
    let mut emitted = BTreeSet::new();
    if features.json {
        // Json's payload sorts are opaque List/Map sorts, so its datatype can
        // be declared before Option<Json> and other types that mention Json.
        emit_datatype(
            &Ty::Enum("Json".into()),
            records,
            enums,
            &mut emitted,
            &mut out,
        )?;
    }
    for ty in &types {
        emit_datatype(ty, records, enums, &mut emitted, &mut out)?;
    }
    let list_axioms = features.list_ops || has_map_ext;
    let mut map_list_ops = features.list_ext.clone();
    if has_map_ext
        && (features.map_ext.contains("keys") || features.map_ext.contains("values"))
    {
        map_list_ops.insert("contains");
        map_list_ops.insert("index_of");
    }
    let mut emitted_lists = BTreeSet::new();
    let mut emitted_maps = BTreeSet::new();
    let mut emitted_sets = BTreeSet::new();
    for ty in &types {
        match ty {
            Ty::List(elem) if emitted_lists.insert(list_sort(elem)) => {
                let with_arrays = array_elems.contains(&ty_key(elem));
                emit_list_functions(
                    elem,
                    &mut out,
                    list_axioms,
                    &features.list_ext,
                    with_arrays,
                )?;
            }
            Ty::Map(key, value) if emitted_maps.insert(map_sort(key, value)) => {
                if has_map_ext {
                    for part in [key.as_ref(), value.as_ref()] {
                        if emitted_lists.insert(list_sort(part)) {
                            let with_arrays = array_elems.contains(&ty_key(part));
                            emit_list_functions(
                                part,
                                &mut out,
                                true,
                                &map_list_ops,
                                with_arrays,
                            )?;
                        }
                    }
                }
                emit_map_functions(
                    key,
                    value,
                    &mut out,
                    features.map_ops,
                    &features.map_ext,
                )?;
            }
            Ty::Set(elem) if emitted_sets.insert(set_sort(elem)) => {
                emit_set_functions(elem, &mut out, true)?;
            }
            _ => {}
        }
    }
    emit_cmp_prelude(&types, records, enums, compared, &mut out)?;
    out.push_str("(declare-fun ax_parse_int (String) Res_i_s)\n");
    out.push_str("(declare-fun ax_parse_bool (String) Res_b_s)\n");
    out.push_str("(declare-fun ax_int_to_text (Int) String)\n");
    out.push_str("(declare-fun ax_trim (String) String)\n");
    out.push_str("(assert (forall ((s String)) (=> ((_ is err_i_s) (ax_parse_int s)) (> (str.len (ax_err_i_s (ax_parse_int s))) 0))))\n");
    out.push_str("(assert (forall ((s String)) (=> ((_ is err_b_s) (ax_parse_bool s)) (> (str.len (ax_err_b_s (ax_parse_bool s))) 0))))\n");
    if features.text_find {
        out.push_str("(declare-fun ax_text_index_of (String String) Int)\n");
        out.push_str("(assert (forall ((s String) (p String)) (and (>= (ax_text_index_of s p) -1) (<= (ax_text_index_of s p) (str.len s)))))\n");
    }
    if features.split_join {
        out.push_str("(declare-fun ax_text_split (String String) Lst_s)\n");
        out.push_str("(declare-fun ax_text_join (Lst_s String) String)\n");
        out.push_str("(assert (forall ((s String) (p String)) (= (ax_text_join (ax_text_split s p) p) s)))\n");
        out.push_str("(assert (forall ((s String) (p String)) (>= (ax_list_len_s (ax_text_split s p)) 1)))\n");
    }
    if features.json {
        out.push_str("(declare-fun ax_json_parse (String) Res_e_Json_s)\n");
        out.push_str("(declare-fun ax_json_encode (E_Json) String)\n");
        out.push_str("(declare-fun ax_json_decimal (String) Res_e_Json_s)\n");
        out.push_str("(declare-fun ax_json_decimal_text (E_Json) Res_s_s)\n");
        out.push_str("(assert (forall ((s String)) (=> ((_ is err_e_Json_s) (ax_json_decimal s)) (> (str.len (ax_err_e_Json_s (ax_json_decimal s))) 0))))\n");
        out.push_str("(assert (forall ((j E_Json)) (= (ax_json_parse (ax_json_encode j)) (ok_e_Json_s j))))\n");
        out.push_str("(assert (forall ((s String)) (=> ((_ is err_e_Json_s) (ax_json_parse s)) (> (str.len (ax_err_e_Json_s (ax_json_parse s))) 0))))\n");
    }
    if features.bytes || features.http {
        out.push_str(concat!(
            "(declare-fun ax_bytes_len (Bytes) Int)\n",
            "(declare-fun ax_bytes_slice (Bytes Int Int) Bytes)\n",
            "(declare-fun ax_bytes_concat (Bytes Bytes) Bytes)\n",
            "(declare-fun ax_text_to_bytes (String) Bytes)\n",
            "(declare-fun ax_bytes_to_text (Bytes) Res_s_s)\n",
            "(declare-fun ax_bytes_to_hex (Bytes) String)\n",
            "(declare-fun ax_bytes_from_hex (String) Res_y_s)\n",
            "(declare-fun ax_bytes_to_base64 (Bytes) String)\n",
            "(declare-fun ax_bytes_from_base64 (String) Res_y_s)\n",
            "(declare-fun ax_percent_encode (String) String)\n",
            "(declare-fun ax_percent_decode (String) Res_s_s)\n",
            "(assert (forall ((b Bytes)) (>= (ax_bytes_len b) 0)))\n",
            "(assert (forall ((b Bytes) (lo Int) (hi Int)) (! (=> (and (<= 0 lo) (<= lo hi) (<= hi (ax_bytes_len b))) (= (ax_bytes_len (ax_bytes_slice b lo hi)) (- hi lo))) :pattern ((ax_bytes_slice b lo hi)))))\n",
            "(assert (forall ((a Bytes) (b Bytes)) (! (= (ax_bytes_len (ax_bytes_concat a b)) (+ (ax_bytes_len a) (ax_bytes_len b))) :pattern ((ax_bytes_concat a b)))))\n",
            "(assert (forall ((b Bytes)) (! (=> ((_ is err_s_s) (ax_bytes_to_text b)) (> (str.len (ax_err_s_s (ax_bytes_to_text b))) 0)) :pattern ((ax_bytes_to_text b)))))\n",
            "(assert (forall ((b Bytes)) (! (= (ax_bytes_from_hex (ax_bytes_to_hex b)) (ok_y_s b)) :pattern ((ax_bytes_to_hex b)))))\n",
            "(assert (forall ((b Bytes)) (! (= (ax_bytes_from_base64 (ax_bytes_to_base64 b)) (ok_y_s b)) :pattern ((ax_bytes_to_base64 b)))))\n",
            "(assert (forall ((s String)) (! (=> ((_ is err_y_s) (ax_bytes_from_hex s)) (> (str.len (ax_err_y_s (ax_bytes_from_hex s))) 0)) :pattern ((ax_bytes_from_hex s)))))\n",
            "(assert (forall ((s String)) (! (=> ((_ is err_y_s) (ax_bytes_from_base64 s)) (> (str.len (ax_err_y_s (ax_bytes_from_base64 s))) 0)) :pattern ((ax_bytes_from_base64 s)))))\n",
            "(assert (forall ((s String)) (! (=> ((_ is err_s_s) (ax_percent_decode s)) (> (str.len (ax_err_s_s (ax_percent_decode s))) 0)) :pattern ((ax_percent_decode s)))))\n",
            "(assert (forall ((b Bytes)) (! (= (str.len (ax_bytes_to_hex b)) (* 2 (ax_bytes_len b))) :pattern ((ax_bytes_to_hex b)))))\n",
        ));
    }
    if features.url {
        out.push_str("(declare-fun ax_url_parse (String) Res_r_Url_s)\n");
        out.push_str("(declare-fun ax_url_format (R_Url) String)\n");
        out.push_str("(assert (forall ((s String)) (! (=> ((_ is err_r_Url_s) (ax_url_parse s)) (> (str.len (ax_err_r_Url_s (ax_url_parse s))) 0)) :pattern ((ax_url_parse s)))))\n");
    }
    if features.url_query {
        out.push_str("(declare-fun ax_url_parse_query (String) Res_m_s_s_s)\n");
        out.push_str("(declare-fun ax_url_format_query (Map_s_s) Res_s_s)\n");
        out.push_str("(assert (forall ((s String)) (! (=> ((_ is err_m_s_s_s) (ax_url_parse_query s)) (> (str.len (ax_err_m_s_s_s (ax_url_parse_query s))) 0)) :pattern ((ax_url_parse_query s)))))\n");
        out.push_str("(assert (forall ((m Map_s_s)) (! (=> ((_ is err_s_s) (ax_url_format_query m)) (> (str.len (ax_err_s_s (ax_url_format_query m))) 0)) :pattern ((ax_url_format_query m)))))\n");
    }
    if features.http || features.http_headers {
        out.push_str(concat!(
            "(declare-fun ax_http_lower (String) String)\n",
            "(declare-fun ax_http_header_get (Map_s_s String) Opt_s)\n",
            "(declare-fun ax_http_header_put (Map_s_s String String) Map_s_s)\n",
            "(declare-fun ax_http_header_remove (Map_s_s String) Map_s_s)\n",
            "(assert (forall ((m Map_s_s) (k String) (v String)) (! (= (ax_http_header_get (ax_http_header_put m k v) k) (some_s v)) :pattern ((ax_http_header_put m k v)))))\n",
            "(assert (forall ((m Map_s_s) (k1 String) (k2 String) (v String)) (! (=> (not (= k1 k2)) (= (ax_http_header_get (ax_http_header_put m k1 v) k2) (ax_http_header_get m k2))) :pattern ((ax_http_header_put m k1 v) (ax_http_header_get m k2)))))\n",
            "(assert (forall ((m Map_s_s) (k String)) (! (= (ax_http_header_get (ax_http_header_remove m k) k) none_s) :pattern ((ax_http_header_remove m k)))))\n",
            "(assert (forall ((m Map_s_s) (k1 String) (k2 String)) (! (=> (not (= k1 k2)) (= (ax_http_header_get (ax_http_header_remove m k1) k2) (ax_http_header_get m k2))) :pattern ((ax_http_header_remove m k1) (ax_http_header_get m k2)))))\n",
        ));
    }
    if features.http {
        out.push_str(concat!(
            "(declare-fun ax_http_parse_request (Bytes) Res_r_HttpRequest_s)\n",
            "(declare-fun ax_http_format_request (R_HttpRequest) Res_y_s)\n",
            "(declare-fun ax_http_parse_response (Bytes) Res_r_HttpResponse_s)\n",
            "(declare-fun ax_http_format_response (R_HttpResponse) Res_y_s)\n",
            "(assert (forall ((b Bytes)) (! (=> ((_ is err_r_HttpRequest_s) (ax_http_parse_request b)) (> (str.len (ax_err_r_HttpRequest_s (ax_http_parse_request b))) 0)) :pattern ((ax_http_parse_request b)))))\n",
            "(assert (forall ((b Bytes)) (! (=> ((_ is err_r_HttpResponse_s) (ax_http_parse_response b)) (> (str.len (ax_err_r_HttpResponse_s (ax_http_parse_response b))) 0)) :pattern ((ax_http_parse_response b)))))\n",
            "(assert (forall ((r R_HttpRequest)) (! (=> ((_ is err_y_s) (ax_http_format_request r)) (> (str.len (ax_err_y_s (ax_http_format_request r))) 0)) :pattern ((ax_http_format_request r)))))\n",
            "(assert (forall ((r R_HttpResponse)) (! (=> ((_ is err_y_s) (ax_http_format_response r)) (> (str.len (ax_err_y_s (ax_http_format_response r))) 0)) :pattern ((ax_http_format_response r)))))\n",
            "(assert (forall ((b Bytes)) (! (and (> (str.len (f_HttpRequest$method (ax_ok_r_HttpRequest_s (ax_http_parse_request b)))) 0) (> (str.len (f_HttpRequest$path (ax_ok_r_HttpRequest_s (ax_http_parse_request b)))) 0)) :pattern ((ax_http_parse_request b)))))\n",
            "(assert (forall ((b Bytes)) (! (and (>= (f_HttpResponse$status (ax_ok_r_HttpResponse_s (ax_http_parse_response b))) 100) (<= (f_HttpResponse$status (ax_ok_r_HttpResponse_s (ax_http_parse_response b))) 599)) :pattern ((ax_http_parse_response b)))))\n",
        ));
    }
    Ok(out)
}

fn solve_proof_queries(
    smt: &SmtBuilder,
    queries: &[ProofQuery],
    z3: &str,
    cache: &mut axiom::cache::CacheSession,
) -> Vec<(u64, ProofKind)> {
    if queries.is_empty() || z3.is_empty() {
        return vec![];
    }
    let remaining = match budget::remaining_ms() {
        Ok(ms) => ms,
        Err(_) => return vec![],
    };
    if remaining < 500 {
        return vec![];
    }
    let mut declarations = String::new();
    for (name, sort) in &smt.decls {
        declarations += &format!("(declare-const {name} {sort})\n");
    }
    let mut extra_decls = String::new();
    for decl in &smt.extra_decls {
        extra_decls += decl;
        extra_decls.push('\n');
    }
    let mut query_fingerprints: Vec<Option<axiom::cache::Fingerprint>> = vec![None; queries.len()];
    if cache.enabled()
        && let Ok(solver) = cache.solver(z3)
    {
        for (index, query) in queries.iter().enumerate() {
            let mut query_script = format!(
                "(set-option :timeout 80)\n(set-option :memory_max_size {})\n{}{extra_decls}{declarations}",
                budget::memory_mb(),
                smt.datatypes
            );
            query_script.push_str(&format!(
                "; proof {} {}\n",
                query.node_id,
                query.kind.as_str()
            ));
            for assumption in &query.assumptions {
                query_script.push_str(&format!("(assert {assumption})\n"));
            }
            query_script.push_str(&format!("(assert (not {}))\n(check-sat)\n", query.goal));
            query_fingerprints[index] =
                axiom::cache::fingerprint(&query_script, axiom::cache::ENCODING_VERSION, &solver)
                    .ok();
        }
    }
    let mut positive = vec![false; queries.len()];
    let mut negative = vec![false; queries.len()];
    if cache.enabled() && !cache.verify_hits() && cache.reads() {
        for (index, fp) in query_fingerprints.iter().enumerate() {
            if let Some(fp) = fp {
                if let Some(entry) = cache.lookup(fp)
                    && entry.verdict == axiom::cache::Verdict::Unsat
                    && entry.confirmed
                {
                    positive[index] = true;
                    continue;
                }
                if cache.proof_sat_lookup(fp) {
                    negative[index] = true;
                }
            }
        }
    }
    if cache.enabled() {
        for index in 0..queries.len() {
            if positive[index] || negative[index] {
                cache.record_hit();
            }
        }
    }
    let pending: Vec<usize> = (0..queries.len())
        .filter(|index| !positive[*index] && !negative[*index])
        .collect();
    let proven_from_flags = |flags: &[bool]| -> Vec<(u64, ProofKind)> {
        let mut proven: Map<(u64, ProofKind), bool> = Map::new();
        for (index, query) in queries.iter().enumerate() {
            let entry = proven.entry((query.node_id, query.kind)).or_insert(true);
            if !flags[index] {
                *entry = false;
            }
        }
        proven
            .into_iter()
            .filter_map(|((node_id, kind), ok)| ok.then_some((node_id, kind)))
            .collect()
    };
    if pending.is_empty() {
        return proven_from_flags(&positive);
    }
    if cache.enabled() {
        for _ in &pending {
            cache.record_miss();
        }
    }
    let mut groups: Map<Vec<String>, Vec<usize>> = Map::new();
    for &index in &pending {
        groups
            .entry(queries[index].assumptions.clone())
            .or_default()
            .push(index);
    }
    let mut script = format!(
        "(set-option :timeout 80)\n(set-option :memory_max_size {})\n{}{extra_decls}{declarations}",
        budget::memory_mb(),
        smt.datatypes
    );
    let mut ordered = Vec::with_capacity(pending.len());
    for (assumptions, indices) in groups {
        script.push_str("(push 1)\n");
        for assumption in &assumptions {
            script.push_str(&format!("(assert {assumption})\n"));
        }
        for index in indices {
            let query = &queries[index];
            script.push_str(&format!(
                "; proof {} {}\n(push 1)\n(assert (not {}))\n(check-sat)\n(pop 1)\n",
                query.node_id,
                query.kind.as_str(),
                query.goal
            ));
            ordered.push(index);
        }
        script.push_str("(pop 1)\n");
    }
    let cap_ms = (remaining / 3).clamp(150, 800);
    let Ok(mut child) = Command::new(z3)
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    else {
        return proven_from_flags(&positive);
    };
    let Some(mut stdin) = child.stdin.take() else {
        let _ = child.kill();
        let _ = child.wait();
        return proven_from_flags(&positive);
    };
    if stdin.write_all(script.as_bytes()).is_err() {
        let _ = child.kill();
        let _ = child.wait();
        return proven_from_flags(&positive);
    }
    drop(stdin);
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(cap_ms);
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if std::time::Instant::now() >= deadline {
                    let _ = child.kill();
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            Err(_) => {
                let _ = child.kill();
                break;
            }
        }
    }
    let Ok(output) = child.wait_with_output() else {
        return proven_from_flags(&positive);
    };
    let stdout = String::from_utf8_lossy(&output.stdout);
    let lines: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .collect();
    if lines.len() != ordered.len()
        || lines
            .iter()
            .any(|line| !matches!(*line, "sat" | "unsat" | "unknown" | "timeout"))
    {
        return proven_from_flags(&positive);
    }
    let mut proven_flags = positive.clone();
    for (position, index) in ordered.iter().enumerate() {
        let status = lines[position];
        if status == "unsat" {
            proven_flags[*index] = true;
            if cache.enabled()
                && cache.writes()
                && let Some(fp) = &query_fingerprints[*index]
            {
                let entry =
                    axiom::cache::CacheEntry::new(fp, axiom::cache::Verdict::Unsat, None, true);
                if cache.put(&entry).is_ok() {
                    cache.record_write();
                }
            }
        } else if status == "sat"
            && cache.enabled()
            && cache.writes()
            && let Some(fp) = &query_fingerprints[*index]
        {
            cache.put_proof_sat(fp);
        }
    }
    proven_from_flags(&proven_flags)
}

fn collect_proven(
    vc: &Vc,
    z3: &str,
    cache: &mut axiom::cache::CacheSession,
    out: &mut Vec<ProvenObligation>,
) {
    for check in &vc.smt.obligations {
        for &(node_id, kind) in &check.sites {
            out.push(ProvenObligation {
                symbol: vc.current_symbol.clone(),
                node_id,
                kind,
            });
        }
    }
    for (node_id, kind) in solve_proof_queries(&vc.smt, &vc.proof_queries, z3, cache) {
        out.push(ProvenObligation {
            symbol: vc.current_symbol.clone(),
            node_id,
            kind,
        });
    }
}

fn symbol_reused(cache: &axiom::cache::CacheSession, hits_before: u64, misses_before: u64) -> bool {
    cache.enabled()
        && cache.counters().misses == misses_before
        && cache.counters().hits > hits_before
}

fn conc_fun(vc: &Vc, name: &str) -> R<Fun> {
    vc.funs
        .get(name)
        .cloned()
        .ok_or_else(|| format!("unknown function {name}").into())
}

fn conc_state_env(term: &str, ty: &Ty) -> State {
    let mut st = State::default();
    st.vars.insert(
        "state".to_string(),
        SVal {
            term: term.to_string(),
            ty: ty.clone(),
        },
    );
    st
}

fn conc_expr(
    vc: &mut Vc,
    expr: &E,
    state: &State,
    old: Option<&State>,
    base: &[String],
    label: &str,
) -> R<String> {
    let (term, def) = vc.encode(expr, state, old, &Map::new(), None)?;
    check_defined(vc, base, def, label);
    Ok(term)
}

fn conc_preds(
    vc: &mut Vc,
    exprs: &[E],
    state: &State,
    old: Option<&State>,
    base: &[String],
    label: &str,
) -> R<String> {
    let mut out = "true".to_string();
    for (i, expr) in exprs.iter().enumerate() {
        let l = if exprs.len() > 1 {
            format!("{label} #{i}")
        } else {
            label.to_string()
        };
        let term = conc_expr(vc, expr, state, old, base, &l)?;
        out = and_s(out, term);
    }
    Ok(out)
}

fn conc_guard(vc: &mut Vc, f: &Fun, state_term: &str, base: &[String], label: &str) -> R<String> {
    let (param, pty) = f
        .args
        .first()
        .cloned()
        .ok_or("concurrent action requires one parameter")?;
    let mut callee = State::default();
    callee.vars.insert(
        param,
        SVal {
            term: state_term.to_string(),
            ty: pty,
        },
    );
    let (term, def) = vc.encode(&f.p, &callee, None, &Map::new(), None)?;
    check_defined(vc, base, def, label);
    Ok(term)
}

fn conc_call(
    vc: &mut Vc,
    name: &str,
    arg_names: &[&str],
    state: &State,
    out_ty: &Ty,
) -> R<(String, String)> {
    let expr = E(
        format!("@{name}"),
        arg_names.iter().map(|n| leaf(n)).collect(),
    );
    vc.encode_typed(&expr, state, None, &Map::new(), None, Some(out_ty))
}

struct ConcRel<'a> {
    name: &'a str,
    concrete_ty: &'a Ty,
    abstract_ty: &'a Ty,
}

impl ConcRel<'_> {
    fn check(
        &self,
        vc: &mut Vc,
        concrete: &str,
        abstract_state: &str,
        base: &[String],
        label: &str,
    ) -> R<String> {
        let mut env = State::default();
        env.vars.insert(
            "c".into(),
            SVal {
                term: concrete.to_string(),
                ty: self.concrete_ty.clone(),
            },
        );
        env.vars.insert(
            "ab".into(),
            SVal {
                term: abstract_state.to_string(),
                ty: self.abstract_ty.clone(),
            },
        );
        let expr = E(format!("@{}", self.name), vec![leaf("c"), leaf("ab")]);
        let (term, def) = vc.encode_typed(&expr, &env, None, &Map::new(), None, Some(&Ty::Bool))?;
        check_defined(vc, base, def, label);
        Ok(term)
    }
}

struct ConcActionInfo {
    task_idx: usize,
    task_name: String,
    func: String,
    maps: Option<String>,
    guard: String,
    next: String,
}

fn verify_concurrent(vc: &mut Vc, decl: &ConcurrentDecl) -> R<()> {
    let spec = decl.name.clone();
    let state_ty = decl.state.clone();
    let state_sort = sort_of(&state_ty)?;
    let s = vc.smt.fresh_const("conc_state", &state_sort);
    let st_s = conc_state_env(&s, &state_ty);
    let mut base_dom: Vec<String> = vec![];
    let dom_s = vc.domain(&state_ty, &s)?;
    if dom_s != "true" {
        base_dom.push(dom_s);
    }
    let inv_s = conc_preds(
        vc,
        &decl.invariants,
        &st_s,
        None,
        &base_dom,
        &format!("concurrent invariant {spec}"),
    )?;
    let mut ctx_inv = base_dom.clone();
    if inv_s != "true" {
        ctx_inv.push(inv_s.clone());
    }

    // Initial state satisfies the shared invariant.
    let init_fun = conc_fun(vc, &decl.init)?;
    let init_expr = format!("@{}", init_fun.name);
    let (init_term, init_def) = vc.encode_typed(
        &E(init_expr, vec![]),
        &State::default(),
        None,
        &Map::new(),
        None,
        Some(&state_ty),
    )?;
    check_defined(vc, &[], init_def, &format!("concurrent init {spec}"));
    let st_init = conc_state_env(&init_term, &state_ty);
    let inv_init = conc_preds(
        vc,
        &decl.invariants,
        &st_init,
        None,
        &[],
        &format!("concurrent invariant initial {spec}"),
    )?;
    check_goal(
        vc,
        &[],
        inv_init,
        &format!("concurrent invariant initial {spec}"),
    );

    // Actions: safety (invariant preservation), guarantee, and metadata.
    let mut infos: Vec<ConcActionInfo> = Vec::new();
    for (task_idx, task) in decl.tasks.iter().enumerate() {
        for action in &task.actions {
            let f = conc_fun(vc, &action.func)?;
            let guard_label = format!("concurrent guard {spec} {}.{}", task.name, action.func);
            let guard = conc_guard(vc, &f, &s, &ctx_inv, &guard_label)?;
            let mut ctx_act = ctx_inv.clone();
            if guard != "true" {
                ctx_act.push(guard.clone());
            }
            let (next, call_def) = conc_call(vc, &action.func, &["state"], &st_s, &state_ty)?;
            check_defined(
                vc,
                &ctx_act,
                call_def,
                &format!("concurrent action {spec} {}.{}", task.name, action.func),
            );
            let st_next = conc_state_env(&next, &state_ty);
            let step_label = format!(
                "concurrent invariant preservation {spec} {}.{}",
                task.name, action.func
            );
            let inv_next = conc_preds(vc, &decl.invariants, &st_next, None, &ctx_act, &step_label)?;
            check_goal(vc, &ctx_act, inv_next, &step_label);
            if let Some(guarantee) = &task.guarantee {
                let label = format!("concurrent guarantee {spec} {}.{}", task.name, action.func);
                let g_term = conc_expr(vc, guarantee, &st_next, Some(&st_s), &ctx_act, &label)?;
                check_goal(vc, &ctx_act, g_term, &label);
            }
            infos.push(ConcActionInfo {
                task_idx,
                task_name: task.name.clone(),
                func: action.func.clone(),
                maps: action.maps.clone(),
                guard,
                next,
            });
        }
    }

    // Rely-guarantee: stability under the assumed environment relation, and
    // adequacy of rely by the guarantees of all other tasks (or stuttering).
    if decl.tasks.iter().any(|t| t.rely.is_some()) {
        let env_sort = state_sort.clone();
        let s_env = vc.smt.fresh_const("conc_env", &env_sort);
        let st_env = conc_state_env(&s_env, &state_ty);
        let mut env_base = base_dom.clone();
        let dom_env = vc.domain(&state_ty, &s_env)?;
        if dom_env != "true" {
            env_base.push(dom_env.clone());
        }
        for task in &decl.tasks {
            let Some(rely) = &task.rely else {
                continue;
            };
            let mut ctx_rel = base_dom.clone();
            if inv_s != "true" {
                ctx_rel.push(inv_s.clone());
            }
            if dom_env != "true" {
                ctx_rel.push(dom_env.clone());
            }
            let rely_label = format!("concurrent rely {spec} {}", task.name);
            let r_term = conc_expr(vc, rely, &st_env, Some(&st_s), &env_base, &rely_label)?;
            let mut ctx_stable = ctx_rel.clone();
            if r_term != "true" {
                ctx_stable.push(r_term.clone());
            }
            let stability_label = format!("concurrent rely stability {spec} {}", task.name);
            let inv_env = conc_preds(
                vc,
                &decl.invariants,
                &st_env,
                None,
                &ctx_stable,
                &stability_label,
            )?;
            check_goal(vc, &ctx_stable, inv_env, &stability_label);

            let mut steps: Vec<String> = Vec::new();
            for other in &decl.tasks {
                if other.name == task.name {
                    continue;
                }
                if let Some(guarantee) = &other.guarantee {
                    let g_label = format!(
                        "concurrent rely input {spec} {} from {}",
                        task.name, other.name
                    );
                    let g_term =
                        conc_expr(vc, guarantee, &st_env, Some(&st_s), &env_base, &g_label)?;
                    steps.push(g_term);
                }
            }
            let adequacy_label = format!("concurrent rely adequacy {spec} {}", task.name);
            let mut ctx_adequacy = ctx_rel.clone();
            let step_any = if steps.is_empty() {
                "false".to_string()
            } else if steps.len() == 1 {
                steps[0].clone()
            } else {
                format!("(or {})", steps.join(" "))
            };
            if step_any != "true" {
                ctx_adequacy.push(step_any);
            }
            check_goal(vc, &ctx_adequacy, r_term, &adequacy_label);
        }
    }

    // Deadlock freedom: from every reachable non-terminal state at least one
    // action is enabled.
    let terminal = if let Some(term_expr) = &decl.terminal {
        conc_expr(
            vc,
            term_expr,
            &st_s,
            None,
            &base_dom,
            &format!("concurrent terminal {spec}"),
        )?
    } else {
        "false".to_string()
    };
    let mut guards: Vec<String> = infos.iter().map(|i| i.guard.clone()).collect();
    guards.retain(|g| g != "false");
    let enabled = if guards.is_empty() {
        "false".to_string()
    } else if guards.len() == 1 {
        guards[0].clone()
    } else {
        format!("(or {})", guards.join(" "))
    };
    let deadlock_goal = if terminal == "false" {
        enabled.clone()
    } else if enabled == "false" {
        terminal.clone()
    } else {
        format!("(or {terminal} {enabled})")
    };
    check_goal(
        vc,
        &ctx_inv,
        deadlock_goal,
        &format!("concurrent deadlock freedom {spec}"),
    );

    // Linearizability by a refinement (simulation) relation between the
    // concrete shared state and the abstract sequential specification.
    if let (Some(abs_ty), Some(abs_init), Some(rel_fn)) =
        (&decl.abstract_ty, &decl.abstract_init, &decl.relation)
    {
        let abs_sort = sort_of(abs_ty)?;
        let a_init_fun = conc_fun(vc, abs_init)?;
        let (a0_term, a0_def) = vc.encode_typed(
            &E(format!("@{}", a_init_fun.name), vec![]),
            &State::default(),
            None,
            &Map::new(),
            None,
            Some(abs_ty),
        )?;
        check_defined(vc, &[], a0_def, &format!("concurrent abstract init {spec}"));
        let mut init_base = Vec::new();
        let dom_a0 = vc.domain(abs_ty, &a0_term)?;
        if dom_a0 != "true" {
            init_base.push(dom_a0);
        }
        let rel = ConcRel {
            name: rel_fn,
            concrete_ty: &state_ty,
            abstract_ty: abs_ty,
        };
        let rel_init = rel.check(
            vc,
            &init_term,
            &a0_term,
            &[],
            &format!("concurrent linearizability init {spec}"),
        )?;
        check_goal(
            vc,
            &init_base,
            rel_init,
            &format!("concurrent linearizability init {spec}"),
        );
        let abs = vc.smt.fresh_const("conc_abs", &abs_sort);
        let dom_abs = vc.domain(abs_ty, &abs)?;
        let mut abs_base = base_dom.clone();
        if dom_abs != "true" {
            abs_base.push(dom_abs.clone());
        }
        let rel_pre = rel.check(
            vc,
            &s,
            &abs,
            &abs_base,
            &format!("concurrent linearizability relation {spec}"),
        )?;
        for info in &infos {
            let mut ctx = abs_base.clone();
            if inv_s != "true" {
                ctx.push(inv_s.clone());
            }
            if info.guard != "true" {
                ctx.push(info.guard.clone());
            }
            if rel_pre != "true" {
                ctx.push(rel_pre.clone());
            }
            let label = format!(
                "concurrent linearizability {spec} {}.{}",
                info.task_name, info.func
            );
            let abs_next = match info.maps.as_deref() {
                Some("stutter") => abs.clone(),
                Some(g) => {
                    let mut env = State::default();
                    env.vars.insert(
                        "ab".into(),
                        SVal {
                            term: abs.clone(),
                            ty: abs_ty.clone(),
                        },
                    );
                    let (term, def) = conc_call(vc, g, &["ab"], &env, abs_ty)?;
                    check_defined(vc, &ctx, def, &format!("{label} abstract action"));
                    term
                }
                None => {
                    return Err(
                        format!("{spec}: action {} has no abstract mapping", info.func).into(),
                    );
                }
            };
            let rel_post = rel.check(vc, &info.next, &abs_next, &ctx, &label)?;
            check_goal(vc, &ctx, rel_post, &label);
        }
    }

    // Liveness: ranked progress for a designated weakly-fair task.
    for live in &decl.liveness {
        let lname = &live.name;
        let from_t = conc_expr(
            vc,
            &live.from,
            &st_s,
            None,
            &base_dom,
            &format!("concurrent liveness {spec} {lname} from"),
        )?;
        let to_t = conc_expr(
            vc,
            &live.to,
            &st_s,
            None,
            &base_dom,
            &format!("concurrent liveness {spec} {lname} to"),
        )?;
        let measure_s = conc_expr(
            vc,
            &live.measure,
            &st_s,
            None,
            &base_dom,
            &format!("concurrent liveness {spec} {lname} measure"),
        )?;
        let mut ctx_live = ctx_inv.clone();
        if from_t != "true" {
            ctx_live.push(from_t.clone());
        }
        ctx_live.push(format!("(not {to_t})"));
        check_goal(
            vc,
            &ctx_live,
            format!("(>= {measure_s} 0)"),
            &format!("concurrent liveness {spec} {lname} measure nonnegative"),
        );
        let fair_idx = decl
            .tasks
            .iter()
            .position(|t| t.name == live.fairness)
            .ok_or_else(|| format!("{spec}: unknown fairness task {}", live.fairness))?;
        let mut fair_guards: Vec<String> = Vec::new();
        for info in &infos {
            let mut ctx_step = ctx_live.clone();
            if info.guard != "true" {
                ctx_step.push(info.guard.clone());
            }
            let st_next = conc_state_env(&info.next, &state_ty);
            let from_next = conc_expr(
                vc,
                &live.from,
                &st_next,
                None,
                &ctx_step,
                &format!(
                    "concurrent liveness {spec} {lname} stays {}.{}",
                    info.task_name, info.func
                ),
            )?;
            let to_next = conc_expr(
                vc,
                &live.to,
                &st_next,
                None,
                &ctx_step,
                &format!(
                    "concurrent liveness {spec} {lname} reaches {}.{}",
                    info.task_name, info.func
                ),
            )?;
            let stays_goal = if from_next == "true" || to_next == "true" {
                "true".to_string()
            } else {
                format!("(or {from_next} {to_next})")
            };
            let stays_label = format!(
                "concurrent liveness {spec} {lname} stays {}.{}",
                info.task_name, info.func
            );
            check_goal(vc, &ctx_step, stays_goal, &stays_label);
            if info.task_idx == fair_idx {
                fair_guards.push(info.guard.clone());
                let measure_next = conc_expr(
                    vc,
                    &live.measure,
                    &st_next,
                    None,
                    &ctx_step,
                    &format!("concurrent liveness {spec} {lname} measure {}", info.func),
                )?;
                let label = format!(
                    "concurrent liveness {spec} {lname} measure decreases {}.{}",
                    info.task_name, info.func
                );
                check_goal(
                    vc,
                    &ctx_step,
                    format!("(< {measure_next} {measure_s})"),
                    &label,
                );
            }
        }
        let fair_enabled = if fair_guards.is_empty() {
            "false".to_string()
        } else if fair_guards.len() == 1 {
            fair_guards[0].clone()
        } else {
            format!("(or {})", fair_guards.join(" "))
        };
        check_goal(
            vc,
            &ctx_live,
            fair_enabled,
            &format!("concurrent liveness {spec} {lname} fairness enabled"),
        );
    }
    Ok(())
}

pub(super) struct VerifiedModule {
    pub module: Module,
    pub lines: Vec<String>,
    pub proven: Vec<ProvenObligation>,
    pub reused: Vec<String>,
}

pub(super) fn verify_module(
    module: Module,
    z3: Option<&str>,
    all_errors: bool,
    strict_proofs: bool,
    cache: &mut axiom::cache::CacheSession,
    selection: Option<&BTreeSet<String>>,
) -> Result<VerifiedModule, Vec<Diagnostic>> {
    let z3 = if strict_proofs {
        z3.unwrap_or("")
    } else {
        match z3 {
            Some(z3) => z3,
            None => {
                return Err(vec![Diagnostic::new(
                    Kind::NotApplicable,
                    "SMT solver required for imperative modules; pass --z3 PATH",
                )]);
            }
        }
    };
    let proof_solver = if strict_proofs { "" } else { z3 };
    let (type_errors, compared) = typecheck_module_collect(&module, all_errors);
    if !type_errors.is_empty() {
        return Err(type_errors);
    }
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
    let records: Map<String, RecordDecl> = all_records_map(&module);
    let enums: Map<String, EnumDecl> = builtin_enums_map(&module);
    let datatypes = match datatype_declarations(&module, &records, &enums, &compared)
        .map_err(|d| d.coerce_kind(Kind::Type))
    {
        Ok(datatypes) => datatypes,
        Err(error) => return Err(vec![error]),
    };
    let mut lines = vec![];
    let mut proven = vec![];
    let mut reused = vec![];
    let mut diagnostics: Vec<Diagnostic> = Vec::new();
    let mut stopped = false;
    let selected = |name: &str| selection.is_none_or(|set| set.contains(name));
    for rec in &module.records {
        if stopped {
            break;
        }
        if !selected(&rec.name) {
            continue;
        }
        if let Err(error) = budget::phase(format!("{}: record invariant verification", rec.name)) {
            let located = locate_verify(error, &rec.loc, &rec.name).context(rec.name.clone());
            diagnostics.push(located);
            stopped = true;
            break;
        }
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
            current_symbol: rec.name.clone(),
            pending_sites: vec![],
            pending_proofs: vec![],
            proof_guards: vec![],
            proof_queries: vec![],
            rec_assumptions: vec![],
            invariant_stack: vec![],
        };
        let built: R<()> = (|| -> R<()> {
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
            let mut previous = "true".to_string();
            for inv in &rec.invariants {
                let (t, d) = vc.encode(inv, &state, None, &Map::new(), None)?;
                let guarded = if previous == "true" {
                    d
                } else {
                    format!("(=> {previous} {d})")
                };
                check_defined(
                    &mut vc,
                    &assumptions,
                    guarded,
                    "record invariant definedness",
                );
                previous = and_s(previous, t);
            }
            Ok(())
        })();
        if let Err(error) = built {
            let located = locate_verify(error, &rec.loc, &rec.name).context(rec.name.clone());
            stopped = try_push_verify_diag(located, all_errors, &mut diagnostics);
            continue;
        }
        let hits_before = cache.counters().hits;
        let misses_before = cache.counters().misses;
        let mut record_ok = true;
        for error in run_solver(&vc.smt, z3, all_errors, strict_proofs, cache, None) {
            let located = locate_verify(error, &rec.loc, &rec.name).context(rec.name.clone());
            if try_push_verify_diag(located, all_errors, &mut diagnostics) {
                stopped = true;
                record_ok = false;
                break;
            }
            record_ok = false;
        }
        if record_ok {
            collect_proven(&vc, proof_solver, cache, &mut proven);
            if symbol_reused(cache, hits_before, misses_before) {
                reused.push(rec.name.clone());
            }
            lines.push(format!("{}: verified record invariant", rec.name));
        }
    }
    // Verify pure functions first.
    for f in &module.funs {
        if stopped {
            break;
        }
        if !selected(&f.name) {
            continue;
        }
        if let Err(error) = budget::phase(format!("{}: SMT verification", f.name)) {
            let located = locate_verify(error, &f.loc, &f.name).context(f.name.clone());
            diagnostics.push(located);
            stopped = true;
            break;
        }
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
            current_symbol: f.name.clone(),
            pending_sites: vec![],
            pending_proofs: vec![],
            proof_guards: vec![],
            proof_queries: vec![],
            rec_assumptions: vec![],
            invariant_stack: vec![],
        };
        if let Err(error) = verify_pure_function(&mut vc, f) {
            let located = locate_verify(error, &f.loc, &f.name).context(f.name.clone());
            stopped = try_push_verify_diag(located, all_errors, &mut diagnostics);
            continue;
        }
        let hits_before = cache.counters().hits;
        let misses_before = cache.counters().misses;
        let semantic = SemanticContext {
            module: &module,
            function: &f.name,
        };
        let mut verified = true;
        for error in run_solver(
            &vc.smt,
            z3,
            all_errors,
            strict_proofs,
            cache,
            Some(&semantic),
        ) {
            let located = locate_verify(error, &f.loc, &f.name).context(f.name.clone());
            if try_push_verify_diag(located, all_errors, &mut diagnostics) {
                stopped = true;
                verified = false;
                break;
            }
            verified = false;
        }
        if verified && !stopped {
            collect_proven(&vc, proof_solver, cache, &mut proven);
            if symbol_reused(cache, hits_before, misses_before) {
                reused.push(f.name.clone());
            }
            if let Some(body) = f.body.as_ref() {
                lines.push(format!("{}: verified {body}", f.name));
            } else {
                diagnostics.push(locate_verify(
                    Diagnostic::new(Kind::Type, format!("{}: explicit body required", f.name)),
                    &f.loc,
                    &f.name,
                ));
                stopped = true;
                break;
            }
        }
    }
    for p in &module.procs {
        if stopped {
            break;
        }
        if !selected(&p.name) {
            continue;
        }
        if p.external {
            lines.push(format!("{}: external effect proc", p.name));
            continue;
        }
        if let Err(error) = budget::phase(format!("{}: SMT verification", p.name)) {
            let located = locate_verify(error, &p.loc, &p.name).context(p.name.clone());
            diagnostics.push(located);
            break;
        }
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
            current_symbol: p.name.clone(),
            pending_sites: vec![],
            pending_proofs: vec![],
            proof_guards: vec![],
            proof_queries: vec![],
            rec_assumptions: vec![],
            invariant_stack: vec![],
        };
        if let Err(error) = verify_proc(&mut vc, p) {
            let located = locate_verify(error, &p.loc, &p.name).context(p.name.clone());
            stopped = try_push_verify_diag(located, all_errors, &mut diagnostics);
            continue;
        }
        let hits_before = cache.counters().hits;
        let misses_before = cache.counters().misses;
        let mut verified = true;
        for error in run_solver(&vc.smt, z3, all_errors, strict_proofs, cache, None) {
            let located = locate_verify(error, &p.loc, &p.name).context(p.name.clone());
            if try_push_verify_diag(located, all_errors, &mut diagnostics) {
                stopped = true;
                verified = false;
                break;
            }
            verified = false;
        }
        if verified && !stopped {
            collect_proven(&vc, proof_solver, cache, &mut proven);
            if symbol_reused(cache, hits_before, misses_before) {
                reused.push(p.name.clone());
            }
            lines.push(format!("{}: verified proc", p.name));
        }
    }
    for c in &module.concurrents {
        if stopped {
            break;
        }
        if !selected(&c.name) {
            continue;
        }
        if let Err(error) = budget::phase(format!("{}: concurrent verification", c.name)) {
            let located = locate_verify(error, &c.loc, &c.name).context(c.name.clone());
            diagnostics.push(located);
            break;
        }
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
            current_symbol: c.name.clone(),
            pending_sites: vec![],
            pending_proofs: vec![],
            proof_guards: vec![],
            proof_queries: vec![],
            rec_assumptions: vec![],
            invariant_stack: vec![],
        };
        if let Err(error) = verify_concurrent(&mut vc, c) {
            let located = locate_verify(error, &c.loc, &c.name).context(c.name.clone());
            stopped = try_push_verify_diag(located, all_errors, &mut diagnostics);
            continue;
        }
        let hits_before = cache.counters().hits;
        let misses_before = cache.counters().misses;
        let mut verified = true;
        for error in run_solver(&vc.smt, z3, all_errors, strict_proofs, cache, None) {
            let located = locate_verify(error, &c.loc, &c.name).context(c.name.clone());
            if try_push_verify_diag(located, all_errors, &mut diagnostics) {
                stopped = true;
                verified = false;
                break;
            }
            verified = false;
        }
        if verified && !stopped {
            collect_proven(&vc, proof_solver, cache, &mut proven);
            if symbol_reused(cache, hits_before, misses_before) {
                reused.push(c.name.clone());
            }
            lines.push(format!("{}: verified concurrent contract", c.name));
        }
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok(VerifiedModule {
        module,
        lines,
        proven,
        reused,
    })
}

fn try_push_verify_diag(
    diagnosed: Diagnostic,
    all_errors: bool,
    diagnostics: &mut Vec<Diagnostic>,
) -> bool {
    let stop = !all_errors || is_fatal_verification_diag(&diagnosed);
    diagnostics.push(diagnosed);
    stop
}
