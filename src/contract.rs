//! Replace verified calls by their contracts. Callee bodies are never read.
use super::*;
fn defined(x: &E) -> E {
    if x.1.is_empty() {
        return leaf("true");
    }
    let a = &x.1[0];
    match x.0.as_str() {
        "if" => both(
            defined(a),
            e("if", vec![a.clone(), defined(&x.1[1]), defined(&x.1[2])]),
        ),
        "and" => both(
            defined(a),
            e("if", vec![a.clone(), defined(&x.1[1]), leaf("true")]),
        ),
        "or" => both(
            defined(a),
            e("if", vec![a.clone(), leaf("true"), defined(&x.1[1])]),
        ),
        "guard" => both(defined(a), both(a.clone(), defined(&x.1[1]))),
        "/" | "%" => both(
            both(defined(a), defined(&x.1[1])),
            bin("!=", x.1[1].clone(), leaf("0")),
        ),
        _ => {
            x.1.iter()
                .map(defined)
                .reduce(both)
                .unwrap_or_else(|| leaf("true"))
        }
    }
}
fn simplify(x: E) -> E {
    let args = x.1.into_iter().map(simplify).collect::<Vec<_>>();
    match (x.0.as_str(), args.as_slice()) {
        ("and", [a, b]) if *a == leaf("true") => b.clone(),
        ("and", [a, b]) if *b == leaf("true") => a.clone(),
        ("and", [a, _]) if *a == leaf("false") => a.clone(),
        ("if", [a, b, _]) if *a == leaf("true") => b.clone(),
        ("if", [a, _, c]) if *a == leaf("false") => c.clone(),
        ("guard", [a, b]) if *a == leaf("true") => b.clone(),
        ("==", [a, b]) if a == b && simplify(defined(a)) == leaf("true") => leaf("true"),
        _ => e(&x.0, args),
    }
}

fn subtype(actual: &Ty, expected: &Ty) -> bool {
    match (actual, expected) {
        (Ty::Bool, Ty::Bool) => true,
        (Ty::Int(al, ah), Ty::Int(el, eh)) => {
            el.as_ref()
                .is_none_or(|e| al.as_ref().is_some_and(|a| a >= e))
                && eh
                    .as_ref()
                    .is_none_or(|e| ah.as_ref().is_some_and(|a| a <= e))
        }
        _ => false,
    }
}

pub(super) fn abstract_calls(f: &Fun, x: &E, done: &Map<String, Fun>) -> R<(Fun, E)> {
    struct Builder<'a> {
        done: &'a Map<String, Fun>,
        f: Fun,
        env: Map<String, bool>,
        assumptions: E,
        serial: usize,
    }
    impl Builder<'_> {
        fn expr(&mut self, x: &E) -> R<E> {
            budget::tick()?;
            let args = x.1.iter().map(|a| self.expr(a)).collect::<R<Vec<_>>>()?;
            let Some(name) = x.0.strip_prefix('@') else {
                let rebuilt = e(&x.0, args);
                check(&rebuilt, &self.env)?;
                return Ok(rebuilt);
            };
            let callee = self
                .done
                .get(name)
                .ok_or(format!("unknown function or cycle: {name}"))?;
            budget::call()?;
            if args.len() != callee.args.len() {
                return Err(format!("wrong arity: {name}").into());
            }
            let mut substitutions = Map::new();
            let mut valid = leaf("true");
            for ((k, t), v) in callee.args.iter().zip(args) {
                if check(&v, &self.env)? != t.boolean() {
                    return Err(format!("type error: {name}").into());
                }
                // A direct caller parameter already obeys its declared type.
                // Skip redundant self-equality and range checks in that case.
                let from_param = v.1.is_empty()
                    && self
                        .f
                        .args
                        .iter()
                        .find(|(param, _)| param == &v.0)
                        .is_some_and(|(_, actual)| subtype(actual, t));
                if !from_param {
                    if !total_expr(&v, &self.f) {
                        valid = both(valid, bin("==", v.clone(), v.clone()));
                    }
                    let dom = domain(t, v.clone());
                    if dom != leaf("true") {
                        valid = both(valid, dom);
                    }
                }
                substitutions.insert(k.clone(), v);
            }
            valid = simplify(both(valid, subst(&callee.p, &substitutions)));
            budget::charge(&valid)?;
            // A small equality summary can avoid introducing extra variables.
            // It is derived solely from the proved contract.
            if let Some(summary) = equality(callee) {
                let value = subst(&summary, &substitutions);
                budget::charge(&value)?;
                return Ok(simplify(bin("guard", valid, value)));
            }
            let name = format!("$call{}", self.serial);
            self.serial += 1;
            let value = leaf(&name);
            self.f.args.push((name.clone(), callee.out.clone()));
            self.env.insert(name, callee.out.boolean());
            substitutions.insert("result".into(), value.clone());
            let relation = subst(&callee.q, &substitutions);
            let applicable = both(defined(&valid), valid.clone());
            let assumption = e("if", vec![applicable, relation, leaf("true")]);
            budget::charge(&assumption)?;
            self.assumptions = both(self.assumptions.clone(), assumption);
            Ok(bin("guard", valid, value))
        }
    }
    let mut builder = Builder {
        done,
        f: f.clone(),
        env: f
            .args
            .iter()
            .map(|(n, t)| (n.clone(), t.boolean()))
            .collect(),
        assumptions: leaf("true"),
        serial: 0,
    };
    let body = simplify(builder.expr(x)?);
    if builder.assumptions != leaf("true") {
        builder.f.p = both(f.p.clone(), builder.assumptions);
    }
    budget::charge(&body)?;
    Ok((builder.f, body))
}
