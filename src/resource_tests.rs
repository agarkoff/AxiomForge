use super::tests::reject;
use super::*;
fn bounded(src: &str, limits: budget::Limits) -> (R<Vec<String>>, budget::Stats) {
    let _scope = budget::Scope::new(limits);
    let result = run_module(src, false, None);
    (result, budget::stats())
}
#[test]
fn shared_candidate_budget() {
    let src = "fn f(x:Integer)->Integer ensure result==x fn g(x:Integer)->Integer ensure result==x";
    let limits = budget::Limits {
        candidates: 1,
        ..Default::default()
    };
    let (result, s) = bounded(src, limits);
    assert!(result.unwrap_err().contains("BUDGET_EXHAUSTED: candidates"));
    assert_eq!(s.candidates, 2);
}
#[test]
fn budgets_fail_closed() {
    for limits in [
        budget::Limits {
            millis: 0,
            ..Default::default()
        },
        budget::Limits {
            steps: 2,
            ..Default::default()
        },
        budget::Limits {
            nodes: 2,
            ..Default::default()
        },
        budget::Limits {
            source_bytes: 2,
            ..Default::default()
        },
        budget::Limits {
            integer_bits: 8,
            ..Default::default()
        },
    ] {
        let (r, _) = bounded("fn f()->Integer ensure result==10000 body 100*100", limits);
        assert!(r.unwrap_err().contains("BUDGET_EXHAUSTED"));
    }
}
#[test]
fn deep_input_stops_before_stack_exhaustion() {
    let source = format!(
        "fn f()->Integer ensure result=={}1{}",
        "(".repeat(200),
        ")".repeat(200)
    );
    assert!(
        bounded(&source, budget::Limits::default())
            .0
            .unwrap_err()
            .contains("expression depth")
    );
}
fn chain(n: usize) -> String {
    let mut s = String::from("fn f0(x:Integer)->Integer ensure result==x body x ");
    for i in 1..=n {
        s += &format!(
            "fn f{i}(x:Integer)->Integer ensure result==x body f{}(f{}(x)) ",
            i - 1,
            i - 1
        );
    }
    s
}
#[test]
fn call_chain_growth_is_linear() {
    let mut previous = 0;
    for n in [8, 16, 32, 64] {
        let (r, s) = bounded(&chain(n), budget::Limits::default());
        assert!(r.is_ok(), "{r:?}");
        assert_eq!(s.calls, 2 * n);
        assert!(s.nodes < 100 * (n + 1), "{s:?}");
        if previous != 0 {
            assert!(s.nodes < previous * 3)
        }
        previous = s.nodes;
    }
}
#[test]
fn summaries_never_access_bodies() {
    let mut f = parse("fn id(x:Integer)->Integer ensure result==x body 1/0")
        .unwrap()
        .remove(0);
    // Simulate the interface of a previously verified function. Its stored body
    // deliberately disagrees, showing that substitution consults only the contract.
    let caller = parse("fn useId(x:Integer)->Integer ensure result==x body id(x)")
        .unwrap()
        .remove(0);
    let body = caller.body.clone().unwrap();
    let mut done = Map::new();
    done.insert("id".into(), f.clone());
    let (_, a) = contract::abstract_calls(&caller, &body, &done).unwrap();
    f.body = None;
    done.insert("id".into(), f);
    let (_, b) = contract::abstract_calls(&caller, &body, &done).unwrap();
    assert_eq!(a, b);
    // A real module must reject this invalid callee before verifying its caller.
    reject(
        "fn id(x:Integer)->Integer ensure result==x body 1/0 fn f(x:Integer)->Integer ensure result==x body id(x)",
        "division by zero",
    );
}
#[test]
fn arbitrary_contract_calls() {
    let s = "fn max(a:Integer,b:Integer)->Integer ensure result>=a ensure result>=b ensure result in {a,b} fn f(a:Integer,b:Integer)->Integer ensure result>=a ensure result>=b ensure result in {a,b} body max(a,b)";
    run(s, false, None).unwrap();
    // Short circuiting permits an invalid call only in an unexecuted branch.
    run("fn positive(x:Integer[1..])->Integer ensure result>=x ensure result<=x fn f(x:Integer)->Integer ensure result==x body if x>0 then positive(x) else x",false,None).unwrap();
}
#[test]
fn unused_arguments_still_require_evaluation() {
    reject(
        "fn constant(x:Integer)->Integer ensure result==1 fn f()->Integer ensure result==1 body constant(1/0)",
        "division by zero",
    );
}
#[test]
fn argument_types_checked_even_when_unused() {
    reject(
        "fn constant(x:Integer)->Integer ensure result==1 fn f()->Integer ensure result==1 body constant(true)",
        "type error",
    );
}
#[test]
fn argument_growth_respects_total_steps() {
    for n in [4, 8, 12] {
        let args = (0..n)
            .map(|i| format!("x{i}:Integer[0..10]"))
            .collect::<Vec<_>>()
            .join(",");

        let source = format!(
            "fn f({args})->Integer ensure result == (if x0*x0 >= 0 then x0 else x1) body if x0*x0 >= 0 then x0 else x1"
        );
        let limits = budget::Limits {
            steps: 4000,
            ..Default::default()
        };
        let (r, s) = bounded(&source, limits);
        assert!(r.unwrap_err().contains("BUDGET_EXHAUSTED: steps"));
        assert!(s.steps <= 4001, "{s:?}");
    }
}
#[test]
#[ignore = "set AXIOM_Z3 to the solver executable"]
fn modular_smt_agrees() {
    let path = std::env::var("AXIOM_Z3").unwrap();
    for source in [chain(16),"fn positive(x:Integer[1..])->Integer ensure result>=x ensure result<=x fn f(x:Integer)->Integer ensure result==x body if x>0 then positive(x) else x".into()]{
 assert!(run(&source,false,None).is_ok());
 assert!(run(&source,false,Some(&path)).is_ok());
 }
}

#[test]
fn delivery_preserves_all_clauses() {
    let source = include_str!("../examples/delivery.ax");
    let out = run(source, false, None).unwrap();
    let (_, body) = out[0].split_once(": verified ").unwrap();
    run(&format!("{source} body {body}"), true, None).unwrap();
    reject(
        &source.replace("ensure result >= 0", "ensure result >= 1"),
        "no result",
    );
}
#[test]
#[ignore = "explicit scaling report"]
fn scaling_report() {
    println!("case,size,accepted,candidates,steps,nodes,calls,elapsed_ms");
    for n in [8, 16, 32, 64] {
        let (r, s) = bounded(&chain(n), budget::Limits::default());
        println!(
            "calls,{n},{},{},{},{},{},{}",
            r.is_ok(),
            s.candidates,
            s.steps,
            s.nodes,
            s.calls,
            s.elapsed_ms
        );
        assert!(r.is_ok());
    }
    for n in [4, 8, 12] {
        let args = (0..n)
            .map(|i| format!("x{i}:Integer[0..10]"))
            .collect::<Vec<_>>()
            .join(",");

        let (r, s) = bounded(
            &format!(
                "fn f({args})->Integer ensure result == (if x0*x0 >= 0 then x0 else x1) body if x0*x0 >= 0 then x0 else x1"
            ),
            budget::Limits {
                steps: 4000,
                ..Default::default()
            },
        );
        println!(
            "arguments,{n},{},{},{},{},{},{}",
            r.is_ok(),
            s.candidates,
            s.steps,
            s.nodes,
            s.calls,
            s.elapsed_ms
        );
        assert!(r.unwrap_err().contains("BUDGET_EXHAUSTED: steps"));
        assert!(s.steps <= 4001);
    }
    for n in [8, 16, 32, 64] {
        let mut value = "x".to_string();
        for i in 0..n {
            value = format!("if x == {i} then {i} else ({value})")
        }
        let (r, s) = bounded(
            &format!("fn f(x:Integer[0..1])->Integer[0..1] ensure result==x body {value}"),
            budget::Limits::default(),
        );
        println!(
            "conditions,{n},{},{},{},{},{},{}",
            r.is_ok(),
            s.candidates,
            s.steps,
            s.nodes,
            s.calls,
            s.elapsed_ms
        );
        if n == 64 {
            assert!(r.unwrap_err().contains("expression depth"))
        } else {
            assert!(r.is_ok(), "{r:?}");
        }
    }
}
