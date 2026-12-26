use super::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
pub(super) struct Z3<'a>(pub &'a str);
// A term carries both its value and the condition under which it is defined.
fn term(x: &E) -> R<(String, String)> {
    budget::tick()?;
    let pair = term_inner(x)?;
    budget::text(pair.0.len().saturating_add(pair.1.len()))?;
    Ok(pair)
}
fn term_inner(x: &E) -> R<(String, String)> {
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
            format!("|v_{op}|")
        };
        return Ok((v, "true".into()));
    }
    let (a, d) = term(&x.1[0])?;
    if op == "neg" {
        return Ok((format!("(- {a})"), d));
    }
    if op == "not" {
        return Ok((format!("(not {a})"), d));
    }
    let (b, g) = term(&x.1[1])?;
    let both = format!("(and {d} {g})");
    Ok(match op {
        "guard" => (b, format!("(and {both} {a})")),
        "if" => {
            let (c, h) = term(&x.1[2])?;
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
    })
}
impl Solver for Z3<'_> {
    fn prove(&self, f: &Fun, b: &E) -> Verification {
        self.check(f, b).into()
    }
}
impl Z3<'_> {
    fn check(&self, f: &Fun, b: &E) -> R<Verification> {
        budget::phase(format!("{}: SMT contract obligations", f.name))?;
        let ms = budget::remaining_ms()?.min(1000);
        let mut script = format!(
            "(set-option :timeout {ms})\n(set-option :memory_max_size {})\n",
            budget::memory_mb()
        );
        for (n, t) in f
            .args
            .iter()
            .map(|(k, t)| (k.as_str(), t))
            .chain([("result", &f.out)])
        {
            let sort = if t.boolean() { "Bool" } else { "Int" };
            script += &format!(
                "(declare-const |v_{n}| {sort})\n(assert {})\n",
                term(&domain(t, leaf(n)))?.0
            );
        }
        let (p, pd) = term(&f.p)?;
        let (q, qd) = term(&f.q)?;
        let (v, vd) = term(b)?;
        let inside = term(&domain(&f.out, b.clone()))?.0;
        // The candidate witnesses existence. Every satisfying output must equal it.
        for formula in [
            format!("(not {pd})"),
            p.clone(),
            format!(
                "(and {p} (not (and {qd} {vd} {inside} (=> (= |v_result| {v}) {q}) (=> {q} (= |v_result| {v})))))"
            ),
        ] {
            script += &format!("(push)\n(assert {formula})\n(check-sat)\n(pop)\n");
        }
        budget::text(script.len())?;
        budget::tick()?;
        let mut child = Command::new(self.0)
            .args(["-in", "-smt2", "-T:5"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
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
        budget::tick()?;
        let s = String::from_utf8_lossy(&out.stdout);
        if matches!(verdict(&s, out.status.success())?, Reply::Proven) {
            return Ok(Verification::Proven);
        }
        Ok(match Builtin.prove(f, b) {
            Verification::Proven => {
                Verification::InternalError(Diagnostic::new(Kind::Internal, "solver disagreement"))
            }
            Verification::NotApplicable(_) | Verification::Unknown(_) => {
                Verification::Unknown(Diagnostic::new(Kind::Unknown, "unconfirmed counterexample"))
            }
            other => other,
        })
    }
}

#[derive(Debug)]
enum Reply {
    Proven,
    Refuted,
}
fn verdict(s: &str, success: bool) -> R<Reply> {
    let a = s.split_whitespace().collect::<Vec<_>>();
    if a.contains(&"timeout") {
        return Err(Diagnostic::budget("solver time"));
    }
    if !success || a.len() != 3 || a.iter().any(|v| !matches!(*v, "sat" | "unsat" | "unknown")) {
        return Err(Diagnostic::new(
            Kind::Internal,
            format!("invalid solver response: {s}"),
        ));
    }
    if a.contains(&"unknown") {
        return Err(Diagnostic::new(Kind::Unknown, "solver returned unknown"));
    }
    Ok(if a == ["unsat", "sat", "unsat"] {
        Reply::Proven
    } else {
        Reply::Refuted
    })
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
