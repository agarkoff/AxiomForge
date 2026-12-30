use axiom::certificate::{
    Atom, Certificate, CertificateError, ClauseLiteral, Problem, Rational, VarSort, prove,
    prove_and_verify, verify,
};
use num_bigint::BigInt;
use std::process::Command;

fn problem(assumptions: &[&str], goal: &str) -> Problem {
    Problem::new(
        vec![("x".into(), VarSort::Int), ("flag".into(), VarSort::Bool)],
        assumptions.iter().map(|s| s.to_string()).collect(),
        goal.to_string(),
    )
}

#[test]
fn linear_arithmetic_certificate_roundtrip() {
    let p = problem(&["(<= x 0)"], "(<= x 1)");
    let certificate = prove_and_verify(&p).expect("certificate");
    assert!(!certificate.lemmas.is_empty());
    assert!(verify(&p, &certificate).is_ok());
}

#[test]
fn boolean_ite_and_linear_arithmetic_certificate_roundtrip() {
    let p = problem(&["(ite flag (>= x 5) (<= x -5))", "(<= x 0)"], "(not flag)");
    let certificate = prove_and_verify(&p).expect("certificate");
    assert!(verify(&p, &certificate).is_ok());
}

#[test]
fn case_split_certificate_roundtrip() {
    let p = problem(&["(or (<= x 0) (>= x 1))"], "(or (<= x 0) (>= x 1))");
    let certificate = prove_and_verify(&p).expect("certificate");
    assert!(verify(&p, &certificate).is_ok());
}

#[test]
fn unsupported_fragment_is_rejected() {
    let p = problem(&["(forall ((x Int)) (>= x 0))"], "true");
    assert!(matches!(prove(&p), Err(CertificateError::Unsupported(_))));
    assert!(matches!(
        verify(&p, &Certificate::default()),
        Err(CertificateError::Unsupported(_))
    ));
}

#[test]
fn corrupted_certificates_are_rejected() {
    let p = problem(&["(<= x 0)"], "(<= x 1)");
    let valid = prove_and_verify(&p).expect("valid certificate");
    assert!(!valid.lemmas.is_empty());

    let mut missing = valid.clone();
    missing.lemmas.pop();
    assert!(
        verify(&p, &missing).is_err(),
        "missing lemma must be rejected"
    );

    let mut flipped = valid.clone();
    flipped.lemmas[0].clause[0].positive = !flipped.lemmas[0].clause[0].positive;
    assert!(
        verify(&p, &flipped).is_err(),
        "flipped literal must be rejected"
    );

    let mut changed_atom = valid.clone();
    changed_atom.lemmas[0].clause[0]
        .atom
        .coeffs
        .insert("x".into(), BigInt::from(7));
    assert!(
        verify(&p, &changed_atom).is_err(),
        "changed atom must be rejected"
    );

    let mut changed_constant = valid.clone();
    changed_constant.lemmas[0].clause[0].atom.constant += BigInt::from(1);
    assert!(
        verify(&p, &changed_constant).is_err(),
        "changed constant must be rejected"
    );

    let mut zero_farkas = valid.clone();
    for coeff in &mut zero_farkas.lemmas[0].farkas {
        *coeff = Rational::zero();
    }
    assert!(
        verify(&p, &zero_farkas).is_err(),
        "non-contradictory Farkas combination must be rejected"
    );

    let mut negative_farkas = valid.clone();
    negative_farkas.lemmas[0].farkas[0] = Rational::from_int(BigInt::from(-1));
    assert!(
        verify(&p, &negative_farkas).is_err(),
        "negative Farkas coefficient must be rejected"
    );

    let mut extra = valid.clone();
    extra.lemmas.push(argument_lemma());
    assert!(
        verify(&p, &extra).is_err(),
        "arbitrary extra lemma must be rejected"
    );
}

fn argument_lemma() -> axiom::certificate::TheoryLemma {
    // A syntactically well-formed lemma about an atom absent from the problem.
    axiom::certificate::TheoryLemma {
        clause: vec![ClauseLiteral {
            atom: Atom {
                coeffs: [("x".to_string(), BigInt::from(1))].into_iter().collect(),
                constant: BigInt::from(0),
                strict: false,
            },
            positive: true,
        }],
        farkas: vec![Rational::one()],
    }
}

#[test]
fn strict_proofs_verify_linear_examples_without_z3() {
    for example in [
        "examples/max.ax",
        "examples/delivery.ax",
        "examples/order.ax",
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_axiom"))
            .args(["check", example, "--strict-proofs", "--no-cache"])
            .output()
            .expect("run axiom");
        assert!(
            out.status.success(),
            "{example}: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            String::from_utf8_lossy(&out.stdout).contains("verified"),
            "{example}: no verified line"
        );
    }
}

#[test]
fn strict_proofs_leave_unsupported_obligations_open() {
    let out = Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args([
            "check",
            "examples/accounts.ax",
            "--strict-proofs",
            "--no-cache",
        ])
        .output()
        .expect("run axiom");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("strict proofs:"), "stderr={stderr}");
    assert!(
        !String::from_utf8_lossy(&out.stdout).contains("verified"),
        "unproved module must not publish success"
    );
}

#[test]
fn strict_proofs_reject_false_obligation() {
    let dir = std::env::temp_dir().join(format!(
        "axiom-cert-test-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let source = dir.join("bad.ax");
    std::fs::write(
        &source,
        "entry fn bad(x: Integer) -> Integer\n    ensure result > x\n    body x\n",
    )
    .expect("write source");
    let out = Command::new(env!("CARGO_BIN_EXE_axiom"))
        .args([
            "check",
            &source.to_string_lossy(),
            "--strict-proofs",
            "--no-cache",
        ])
        .output()
        .expect("run axiom");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!out.status.success(), "false obligation must stay open");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("strict proofs:"),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
}
