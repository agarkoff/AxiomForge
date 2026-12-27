use super::*;
const MAX: &str = include_str!("../examples/max.ax");
const DOMAIN: &str = include_str!("../examples/domain.ax");
pub(super) fn reject(s: &str, part: &str) {
    let m = run(s, false, None).unwrap_err();
    assert!(m.contains(part), "{m}");
}
#[test]
fn synth_max() {
    assert!(run(MAX, false, None).unwrap()[0].contains("if (a >= b)"));
    assert!(run(MAX, true, None).is_err())
}
#[test]
fn finite_max() {
    run(&MAX.replace("Integer", "Integer[1..12]"), false, None).unwrap();
}
#[test]
fn explicit_max() {
    run(&format!("{MAX} body if a >= b then a else b"), true, None).unwrap();
}
#[test]
fn min_is_wrong() {
    reject(
        &format!("{MAX} body if a < b then a else b"),
        "contract violated",
    )
}
#[test]
fn ambiguous() {
    reject(MAX.split("ensure result in").next().unwrap(), "ambiguous")
}
#[test]
fn december() {
    reject(
        "type Month = Integer[1..12] fn next(m:Month)->Month ensure result == m+1",
        "12",
    )
}
#[test]
fn exact_arithmetic() {
    run(DOMAIN, false, None).unwrap();
    run("fn large()->Integer ensure result == 100000000000000000000000000000000000001 body 10 * 10000000000000000000000000000000000000 + 1",true,None).unwrap();
}
#[test]
fn division() {
    run(
        "fn f()->Bool ensure result == true body -7 / 3 == -2 and -7 % 3 == -1 and 7 % -3 == 1",
        true,
        None,
    )
    .unwrap();
}
#[test]
fn guards() {
    run(
        "fn f(x:Integer[-1..1])->Bool ensure result == (x == 0 or 10 / x > 1)",
        false,
        None,
    )
    .unwrap();
    reject(
        "fn f()->Integer ensure result == 1 body 1/0",
        "division by zero",
    )
}
#[test]
fn empty() {
    reject(
        "fn f(x:Integer[1..2])->Integer require x<1 ensure result==x",
        "empty precondition",
    )
}
#[test]
fn static_errors() {
    for (s, m) in [
        (
            "fn f()->Integer ensure result==1 body if true then 1 else false",
            "type error",
        ),
        ("fn f()->I8 ensure result==1", "unknown type"),
        ("fn f()->Integer[2..1] ensure result==1", "invalid range"),
        ("fn f()->Integer ensure result==1 body f()", "cycle"),
        (
            "fn f()->Bool ensure result==true body result",
            "unknown name",
        ),
    ] {
        reject(s, m)
    }
}
#[test]
fn calls() {
    let s = "fn f(x:Integer[0..2])->Integer ensure result==x body if x==0 then 0 else g(x) fn g(x:Integer[1..2])->Integer ensure result==x body x";
    run(s, true, None).unwrap();
    reject(&s.replace("if x==0 then 0 else ", ""), "invalid call");
}
#[test]
fn unbounded_samples_are_not_proofs() {
    reject(
        "fn f(x:Integer)->Integer ensure result==x body if x*x==998001 then 0 else x",
        "unproved",
    )
}
#[test]
fn partial_contract() {
    reject(
        "fn f()->Integer[-2..2] ensure 10/result == 5 body 2",
        "division by zero",
    )
}
#[test]
fn no_solver() {
    assert!(run(MAX, false, Some("axiom-solver-missing")).is_err())
}
#[test]
#[ignore = "set AXIOM_Z3 to the solver executable"]
fn differential() {
    let path = std::env::var("AXIOM_Z3").unwrap();
    for s in [
        MAX,
        DOMAIN,
        "fn f(x:Integer[-4..4])->Integer ensure result == (if x==0 then 0 else -7%x)",
        "fn f(x:Integer)->Integer ensure result==x body x+1",
        "fn f()->Integer ensure result==1 body 1/0",
        "fn f(x:Integer[0..1])->Bool ensure result==(x==0 or 1/x==1)",
    ] {
        let a = run(s, false, None);
        let b = run(s, false, Some(&path));
        assert_eq!(a.is_ok(), b.is_ok(), "{s}: {a:?} {b:?}");
    }
}
const ORDER: &str = include_str!("../examples/order.ax");
#[test]
fn order_contracts() {
    let lines = run(ORDER, false, None).unwrap();
    assert_eq!(lines.len(), 3);
    assert!(lines[0].contains("<="));
    assert!(lines[1].contains(">="));
}
#[test]
fn distant_exception() {
    reject(
        "fn f(x:Integer)->Integer ensure result==x body if x==999 then 0 else x",
        "999",
    );
    reject(
        "fn f(x:Integer)->Integer require x>999 and x<1000 ensure result==x",
        "empty precondition",
    );
}
#[test]
fn ties_and_large_gaps() {
    run("fn f(x:Integer,y:Integer)->Integer require x>999999999999999999999999 require x<y ensure result==y body if x<y then y else x",true,None).unwrap();
    reject(
        "fn f()->Integer require true ensure result>1000000000000000000000 body 1000000000000000000001",
        "ambiguous",
    );
}
#[test]
fn negative_cuts_and_bool() {
    run(
        "fn f(x:Integer)->Bool ensure result==(x < -200) body not (x >= -200)",
        true,
        None,
    )
    .unwrap();
    reject(
        "fn f(x:Integer)->Integer[..10] ensure result==x body x",
        "no result",
    );
    reject(
        "fn f(x:Integer)->Integer[..10] ensure result==10 body 11",
        "outside domain",
    );
}
#[test]
fn arithmetic_is_not_order_invariant() {
    for term in ["x+1", "-x", "x/2", "x%3", "x*x"] {
        let f = parse(&format!("fn f(x:Integer)->Integer ensure result=={term}"))
            .unwrap()
            .remove(0);
        assert!(order::representatives(&f, &leaf("x")).is_none());
    }
}
#[test]
#[ignore = "set AXIOM_Z3 to the solver executable"]
fn differential_order() {
    let path = std::env::var("AXIOM_Z3").unwrap();
    for s in [
        ORDER,
        "fn change(price:Integer,paid:Integer)->Integer ensure result + price == paid",
        "fn f(x:Integer)->Integer ensure result==x body if x==999 then 0 else x",
        "fn f(x:Integer)->Bool ensure result==(x < -200) body not (x >= -200)",
    ] {
        let a = run(s, false, None);
        let b = run(s, false, Some(&path));
        assert_eq!(a.is_ok(), b.is_ok(), "{a:?} {b:?}");
    }
}
#[test]
fn linear_equations() {
    let s = "fn change(price:Integer,paid:Integer)->Integer ensure result + price == paid";
    let out = run(s, false, None).unwrap();
    assert!(out[0].contains("paid"));
    run(&format!("{s} body paid-price"), true, None).unwrap();
    run(
        "fn double(x:Integer)->Integer ensure result==2*x body x+x",
        true,
        None,
    )
    .unwrap();
    reject(
        "fn f(x:Integer)->Integer ensure result==x body x+0*(1/0)",
        "division by zero",
    );
    reject(
        "fn f(x:Integer)->Integer ensure result==x body x+1",
        "contract violated",
    );
}
#[test]
fn verified_artifact_roundtrip_and_tamper_detection() {
    let source = "entry fn f() -> Integer\n    ensure result == 1\n    body 1\n";
    let bodies = "f\t1\n";
    let artifact = build_verified_artifact(source, bodies);
    let (parsed_source, parsed_bodies) = parse_verified_artifact(&artifact).unwrap();
    assert_eq!(parsed_source, source);
    assert_eq!(parsed_bodies, bodies);
    let digest = sha256_hex(&artifact);
    let mut changed = artifact.clone();
    changed.push(b' ');
    assert_ne!(sha256_hex(&changed), digest);
    let mut bad_source = artifact.clone();
    let source_pos = artifact
        .windows(source.len())
        .position(|w| w == source.as_bytes())
        .unwrap();
    bad_source[source_pos] = b'x';
    assert!(parse_verified_artifact(&bad_source).is_err());
    let truncated = &artifact[..ARTIFACT_MAGIC.len() + 2];
    assert!(parse_verified_artifact(truncated).is_err());
}

#[test]
fn entry_is_declared_in_source() {
    run("entry fn f()->Integer ensure result==1 body 1", true, None).unwrap();
    reject(
        "entry fn f()->Integer ensure result==1 body 1 entry fn g()->Integer ensure result==2 body 2",
        "multiple entry functions",
    );
    reject(
        "entry type A = Integer[0..1]",
        "entry must be followed by fn",
    );
    reject(
        "entry fn entry()->Integer ensure result==1 body 1",
        "invalid name entry",
    );
}

#[test]
fn round_trip_synthesized_body() {
    for s in [
        include_str!("../examples/linear.ax"),
        "fn f(a:Integer)->Integer ensure result+2*a==5",
        MAX,
    ] {
        let output = run(s, false, None).unwrap();
        let (_, body) = output[0].split_once(": verified ").unwrap();
        run(&format!("{s} body {body}"), true, None).unwrap();
    }
}
