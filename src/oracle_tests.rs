//! Independent, deliberately small semantics for differential tests.
//! No production evaluator, type checker, interval analysis or substitution is
//! used to decide the reference answer. i128 is ample for this bounded corpus.
use super::{Kind, Solver, run};
#[derive(Clone, Debug)]
enum X {
    I(i128),
    B(bool),
    A(usize),
    Result,
    Op(Op, Box<X>, Box<X>),
    If(Box<X>, Box<X>, Box<X>),
    Call(usize, Vec<X>),
}
#[derive(Clone, Copy, Debug)]
enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    And,
    Or,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum V {
    I(i128),
    B(bool),
}
#[derive(Clone)]
enum D {
    Range(i128, i128),
    Bool,
}
impl D {
    fn values(&self) -> Vec<V> {
        match self {
            Self::Range(a, b) => (*a..=*b).map(V::I).collect(),
            Self::Bool => vec![V::B(false), V::B(true)],
        }
    }
    fn contains(&self, v: V) -> bool {
        match (self, v) {
            (Self::Range(a, b), V::I(n)) => *a <= n && n <= *b,
            (Self::Bool, V::B(_)) => true,
            _ => false,
        }
    }
    fn text(&self) -> String {
        match self {
            Self::Range(a, b) => format!("Integer[{a}..{b}]"),
            Self::Bool => "Bool".into(),
        }
    }
}
#[derive(Clone)]
struct F {
    args: Vec<D>,
    out: D,
    p: X,
    q: X,
    body: X,
}
fn op(o: Op, a: X, b: X) -> X {
    X::Op(o, Box::new(a), Box::new(b))
}
fn eq(a: X, b: X) -> X {
    op(Op::Eq, a, b)
}
fn choose(c: X, a: X, b: X) -> X {
    X::If(Box::new(c), Box::new(a), Box::new(b))
}
fn quotient(a: i128, b: i128) -> Option<i128> {
    if b == 0 {
        return None;
    }
    let q = a.checked_abs()?.checked_div(b.checked_abs()?)?;
    Some(if (a < 0) == (b < 0) { q } else { -q })
}
fn value(x: &X, inputs: &[V], result: Option<V>, fs: &[F]) -> Option<V> {
    use V::{B, I};
    match x {
        X::I(n) => Some(I(*n)),
        X::B(b) => Some(B(*b)),
        X::A(i) => inputs.get(*i).copied(),
        X::Result => result,
        X::If(c, a, b) => match value(c, inputs, result, fs)? {
            B(true) => value(a, inputs, result, fs),
            B(false) => value(b, inputs, result, fs),
            _ => None,
        },
        X::Call(i, args) => {
            let f = fs.get(*i)?;
            let args = args
                .iter()
                .map(|x| value(x, inputs, result, fs))
                .collect::<Option<Vec<_>>>()?;
            if args.len() != f.args.len() || args.iter().zip(&f.args).any(|(v, t)| !t.contains(*v))
            {
                return None;
            }
            if value(&f.p, &args, None, fs) != Some(B(true)) {
                return None;
            }
            value(&f.body, &args, None, fs)
        }
        X::Op(o, a, b) => {
            let a = value(a, inputs, result, fs)?;
            if matches!((o, a), (Op::And, B(false))) {
                return Some(B(false));
            }
            if matches!((o, a), (Op::Or, B(true))) {
                return Some(B(true));
            }
            let b = value(b, inputs, result, fs)?;
            match (o, a, b) {
                (Op::Add, I(a), I(b)) => a.checked_add(b).map(I),
                (Op::Sub, I(a), I(b)) => a.checked_sub(b).map(I),
                (Op::Mul, I(a), I(b)) => a.checked_mul(b).map(I),
                (Op::Div, I(a), I(b)) => quotient(a, b).map(I),
                (Op::Rem, I(a), I(b)) => a.checked_sub(quotient(a, b)?.checked_mul(b)?).map(I),
                (Op::Eq, a, b) => Some(B(a == b)),
                (Op::Ne, a, b) => Some(B(a != b)),
                (Op::Lt, I(a), I(b)) => Some(B(a < b)),
                (Op::Le, I(a), I(b)) => Some(B(a <= b)),
                (Op::And, B(a), B(b)) => Some(B(a && b)),
                (Op::Or, B(a), B(b)) => Some(B(a || b)),
                _ => None,
            }
        }
    }
}
fn inputs(domains: &[D]) -> Vec<Vec<V>> {
    let mut rows = vec![vec![]];
    for d in domains {
        rows = rows
            .iter()
            .flat_map(|row| {
                d.values().into_iter().map(move |v| {
                    let mut next = row.clone();
                    next.push(v);
                    next
                })
            })
            .collect()
    }
    rows
}
fn oracle(fs: &[F]) -> bool {
    for f in fs {
        let mut nonempty = false;
        for args in inputs(&f.args) {
            match value(&f.p, &args, None, fs) {
                Some(V::B(false)) => continue,
                Some(V::B(true)) => nonempty = true,
                _ => return false,
            }
            let mut solutions = vec![];
            for y in f.out.values() {
                match value(&f.q, &args, Some(y), fs) {
                    Some(V::B(true)) => solutions.push(y),
                    Some(V::B(false)) => {}
                    _ => return false,
                }
            }
            if solutions.len() != 1 {
                return false;
            }
            let Some(actual) = value(&f.body, &args, None, fs) else {
                return false;
            };
            if !f.out.contains(actual) || actual != solutions[0] {
                return false;
            }
        }
        if !nonempty {
            return false;
        }
    }
    true
}
fn text(x: &X) -> String {
    match x {
        X::I(n) => n.to_string(),
        X::B(b) => b.to_string(),
        X::A(i) => format!("a{i}"),
        X::Result => "result".into(),
        X::If(c, a, b) => format!("(if {} then {} else {})", text(c), text(a), text(b)),
        X::Call(i, args) => format!(
            "f{i}({})",
            args.iter().map(text).collect::<Vec<_>>().join(",")
        ),
        X::Op(o, a, b) => {
            let name = match o {
                Op::Add => "+",
                Op::Sub => "-",
                Op::Mul => "*",
                Op::Div => "/",
                Op::Rem => "%",
                Op::Eq => "==",
                Op::Ne => "!=",
                Op::Lt => "<",
                Op::Le => "<=",
                Op::And => "and",
                Op::Or => "or",
            };
            format!("({} {name} {})", text(a), text(b))
        }
    }
}
fn source(fs: &[F]) -> String {
    fs.iter()
        .enumerate()
        .map(|(i, f)| {
            format!(
                "fn f{i}({})->{} require {} ensure {} body {}",
                f.args
                    .iter()
                    .enumerate()
                    .map(|(j, d)| format!("a{j}:{}", d.text()))
                    .collect::<Vec<_>>()
                    .join(","),
                f.out.text(),
                text(&f.p),
                text(&f.q),
                text(&f.body)
            )
        })
        .collect::<Vec<_>>()
        .join(
            "
",
        )
}
fn numeric() -> Vec<X> {
    let mut expressions = vec![X::A(0), X::A(1), X::I(-2), X::I(0), X::I(2)];
    for o in [Op::Add, Op::Sub, Op::Mul, Op::Div, Op::Rem] {
        for a in [X::A(0), X::I(-2), X::I(2)] {
            for b in [X::A(1), X::I(-1), X::I(0), X::I(1)] {
                expressions.push(op(o, a.clone(), b));
            }
        }
    }
    expressions.push(choose(
        eq(X::A(1), X::I(0)),
        X::I(0),
        op(Op::Div, X::A(0), X::A(1)),
    ));
    expressions
}
fn corpus() -> Vec<Vec<F>> {
    let mut cases = vec![];
    let domains = vec![D::Range(-2, 2), D::Range(-2, 2)];
    let preconditions = [
        X::B(true),
        op(Op::Ne, X::A(1), X::I(0)),
        op(Op::Lt, X::A(0), X::A(1)),
        op(
            Op::And,
            op(Op::Ne, X::A(1), X::I(0)),
            op(Op::Le, op(Op::Div, X::A(0), X::A(1)), X::I(1)),
        ),
        op(
            Op::And,
            op(Op::Lt, X::A(0), X::I(0)),
            op(Op::Lt, X::I(0), X::A(0)),
        ),
    ];
    for expression in numeric() {
        for p in &preconditions {
            for q in [
                eq(X::Result, expression.clone()),
                op(Op::Le, expression.clone(), X::Result),
                op(
                    Op::And,
                    eq(X::Result, expression.clone()),
                    op(Op::Ne, X::Result, expression.clone()),
                ),
            ] {
                for body in [expression.clone(), X::A(0)] {
                    cases.push(vec![F {
                        args: domains.clone(),
                        out: D::Range(-2, 2),
                        p: p.clone(),
                        q: q.clone(),
                        body,
                    }]);
                }
            }
        }
    }
    for o in [Op::And, Op::Or] {
        for left in [X::B(false), X::B(true), eq(X::A(0), X::I(0))] {
            for right in [
                eq(op(Op::Div, X::I(1), X::A(0)), X::I(1)),
                op(Op::Lt, X::A(1), X::I(0)),
            ] {
                let expr = op(o, left.clone(), right);
                for body in [expr.clone(), X::B(true), X::B(false)] {
                    cases.push(vec![F {
                        args: domains.clone(),
                        out: D::Bool,
                        p: X::B(true),
                        q: eq(X::Result, expr.clone()),
                        body,
                    }])
                }
            }
        }
    }
    // General call contracts avoid an equality summary; guarded calls and unused
    // arguments exercise modular assumptions independently of body substitution.
    for simple in [false, true] {
        for constant in [false, true] {
            let rhs = if constant { X::I(1) } else { X::A(0) };
            let q = if simple {
                eq(X::Result, rhs.clone())
            } else {
                op(
                    Op::And,
                    op(Op::Le, rhs.clone(), X::Result),
                    op(Op::Le, X::Result, rhs.clone()),
                )
            };
            let callee = F {
                args: vec![D::Range(-1, 1)],
                out: D::Range(-1, 1),
                p: op(Op::Ne, X::A(0), X::I(0)),
                q,
                body: rhs,
            };
            for arg in [X::A(0), op(Op::Div, X::I(1), X::A(0)), X::I(0), X::I(1)] {
                let call = X::Call(0, vec![arg]);
                for body in [call.clone(), choose(eq(X::A(0), X::I(0)), X::I(0), call)] {
                    for p in [X::B(true), eq(X::A(0), X::I(1))] {
                        let caller = F {
                            args: vec![D::Range(-1, 1)],
                            out: D::Range(-1, 1),
                            p,
                            q: eq(X::Result, X::A(0)),
                            body: body.clone(),
                        };
                        cases.push(vec![callee.clone(), caller]);
                    }
                }
            }
        }
    }
    cases
}
#[test]
fn generated_contracts_match_independent_exhaustion() {
    let cases = corpus();
    assert!(cases.len() > 2000);
    let mut valid = 0;
    for (i, fs) in cases.iter().enumerate() {
        let src = source(fs);
        let expected = oracle(fs);
        valid += usize::from(expected);
        let actual = run(&src, true, None);
        assert_eq!(
            actual.is_ok(),
            expected,
            "case {i}
{src}
{actual:?}"
        );
        if let Err(d) = actual {
            assert!(
                matches!(d.kind, Kind::Refuted(_)),
                "unexpected incomplete case {i}: {d}"
            )
        }
    }
    assert!(valid > 100);
    println!("independent corpus: {} modules, {valid} valid", cases.len());
}
#[test]
#[ignore = "set AXIOM_Z3 to the solver executable"]
fn generated_contracts_match_z3() {
    let path = std::env::var("AXIOM_Z3").unwrap();
    let cases = corpus();
    // Deterministic stratified selection plus every modular-call case.
    let indices = (0..cases.len()).filter(|i| i % 31 == 0 || cases[*i].len() > 1);
    let mut count = 0;
    for i in indices {
        let src = source(&cases[i]);
        let result = run(&src, true, Some(&path));
        let expected = oracle(&cases[i]);
        assert_eq!(
            result.is_ok(),
            expected,
            "SMT case {i}
{src}
{result:?}"
        );
        count += 1;
    }
    println!("SMT cross-check: {count} modules");
}

#[test]
fn symbolic_methods_checked_against_reference() {
    let mut proofs = 0;
    for fs in corpus() {
        if fs.len() != 1 || !matches!(fs[0].p, X::B(true)) {
            continue;
        }
        let mut f = super::parse(&source(&fs)).unwrap().remove(0);
        // Omitting "require true" preserves the independent model's semantics.
        f.p = super::leaf("true");
        let body = f.body.as_ref().unwrap();
        if super::symbolic(&f, body) {
            assert!(oracle(&fs), "invalid symbolic proof: {}", source(&fs));
            proofs += 1;
        }
    }
    assert!(proofs > 10);
    println!("symbolic proofs independently checked: {proofs}");
}

#[test]
fn order_reduction_checked_on_complete_finite_domains() {
    let mut count = 0;
    for comparison in [Op::Lt, Op::Le, Op::Eq] {
        for cut in [-5, 0, 5] {
            for result in [X::A(0), X::A(1), X::I(cut)] {
                let predicate = op(comparison, X::A(0), X::I(cut));
                let expression = choose(predicate, result, X::A(1));
                for body in [expression.clone(), X::A(0), X::A(1)] {
                    let model = F {
                        args: vec![D::Range(-8, 8), D::Range(-8, 8)],
                        out: D::Range(-8, 8),
                        p: X::B(true),
                        q: eq(X::Result, expression.clone()),
                        body,
                    };
                    let mut f = super::parse(&source(std::slice::from_ref(&model)))
                        .unwrap()
                        .remove(0);
                    let src = source(std::slice::from_ref(&model));
                    let original = oracle(&[model]);
                    f.args
                        .iter_mut()
                        .for_each(|(_, t)| *t = super::Ty::Int(None, None));
                    let bounds = super::both(
                        super::domain(
                            &super::Ty::Int(Some((-8).into()), Some(8.into())),
                            super::leaf("a0"),
                        ),
                        super::domain(
                            &super::Ty::Int(Some((-8).into()), Some(8.into())),
                            super::leaf("a1"),
                        ),
                    );
                    f.p = super::both(f.p, bounds);
                    let outcome = super::Builtin.prove(&f, f.body.as_ref().unwrap());
                    assert_eq!(
                        matches!(outcome, super::Verification::Proven),
                        original,
                        "{src}
{outcome:?}"
                    );
                    count += 1;
                }
            }
        }
    }
    println!("order proofs independently checked: {count}");
}
