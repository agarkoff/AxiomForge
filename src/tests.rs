use super::*;
const MAX: &str = include_str!("../examples/max.ax");
const DOMAIN: &str = include_str!("../examples/domain.ax");
fn reject(s: &str, part: &str) {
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
        "fn f(x:Integer)->Integer ensure result==x body if x==999 then 0 else x",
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
