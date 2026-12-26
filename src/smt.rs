use super::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
pub(super) struct Z3<'a>(pub &'a str);
// A term carries both its value and the condition under which it is defined.
fn term(x: &E) -> (String, String) {
    let op = x.0.as_str();
    if x.1.is_empty() {
        let v = if let Ok(n) = op.parse::<N>() {
            if n < N::from(0) {
                format!("(- {})", -n)
            } else {
                n.to_string()
            }
        } else if matches!(op, "true" | "false") {
            op.into()
        } else {
            format!("v_{op}")
        };
        return (v, "true".into());
    }
    let (a, d) = term(&x.1[0]);
    if op == "neg" {
        return (format!("(- {a})"), d);
    }
    if op == "not" {
        return (format!("(not {a})"), d);
    }
    let (b, g) = term(&x.1[1]);
    let both = format!("(and {d} {g})");
    match op {
        "guard" => (b, format!("(and {both} {a})")),
        "if" => {
            let (c, h) = term(&x.1[2]);
            (
                format!("(ite {a} {b} {c})"),
                format!("(and {d} (ite {a} {g} {h}))"),
            )
        }
        "and" => (format!("(and {a} {b})"), format!("(and {d} (=> {a} {g}))")),
        "or" => (
            format!("(or {a} {b})"),
            format!("(and {d} (=> (not {a}) {g}))"),
        ),
        "/" | "%" => {
            let q = format!(
                "(let ((q (div (abs {a}) (abs {b})))) (ite (= (< {a} 0) (< {b} 0)) q (- q)))"
            );
            (
                if op == "/" {
                    q
                } else {
                    format!("(- {a} (* {b} {q}))")
                },
                format!("(and {both} (distinct {b} 0))"),
            )
        }
        _ => {
            let s = match op {
                "==" => "=",
                "!=" => "distinct",
                _ => op,
            };
            (format!("({s} {a} {b})"), both)
        }
    }
}
impl Solver for Z3<'_> {
    fn prove(&self, f: &Fun, b: &E) -> R<bool> {
        let mut script = String::from("(set-option :timeout 1000)\n");
        for (n, t) in f
            .args
            .iter()
            .map(|(k, t)| (k.as_str(), t))
            .chain([("result", &f.out)])
        {
            let sort = if t.boolean() { "Bool" } else { "Int" };
            script += &format!(
                "(declare-const v_{n} {sort})\n(assert {})\n",
                term(&domain(t, leaf(n))).0
            );
        }
        let (p, pd) = term(&f.p);
        let (q, qd) = term(&f.q);
        let (v, vd) = term(b);
        let inside = term(&domain(&f.out, b.clone())).0;
        // The candidate witnesses existence. Every satisfying output must equal it.
        for formula in [
            format!("(not {pd})"),
            p.clone(),
            format!(
                "(and {p} (not (and {qd} {vd} {inside} (=> (= v_result {v}) {q}) (=> {q} (= v_result {v})))))"
            ),
        ] {
            script += &format!("(push)\n(assert {formula})\n(check-sat)\n(pop)\n");
        }
        let mut child = Command::new(self.0)
            .args(["-in", "-smt2", "-T:5"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("solver unavailable: {e}"))?;
        child
            .stdin
            .take()
            .unwrap()
            .write_all(script.as_bytes())
            .map_err(|e| e.to_string())?;
        let out = child.wait_with_output().map_err(|e| e.to_string())?;
        let s = String::from_utf8_lossy(&out.stdout);
        if verdict(&s, out.status.success())? {
            return Ok(true);
        }
        match Builtin.prove(f, b) {
            Ok(true) => Err("solver disagreement".into()),
            Ok(false) => Err("unconfirmed counterexample".into()),
            Err(m) => Err(m),
        }
    }
}

fn verdict(s: &str, success: bool) -> R<bool> {
    let a = s.split_whitespace().collect::<Vec<_>>();
    if a.contains(&"timeout") {
        return Err("solver timeout".into());
    }
    if !success || a.len() != 3 || a.iter().any(|v| !matches!(*v, "sat" | "unsat")) {
        return Err(format!("solver inconclusive: {s}"));
    }
    Ok(a == ["unsat", "sat", "unsat"])
}
#[test]
fn incomplete_answers_block_verification() {
    for output in [
        "timeout",
        "unsat sat unknown",
        "unsat sat",
        "unsat sat unsat error",
    ] {
        assert!(verdict(output, true).is_err());
    }
    assert!(verdict("unsat sat unsat", false).is_err());
}
