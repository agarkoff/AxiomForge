#![cfg(windows)]
//! Differential check of the imperative VC generator against an independent
//! reference interpreter. The reference model below does not use src/imp.rs,
//! the production parser, or SMT; it executes generated programs exhaustively
//! on small finite domains. Z3 answers are trusted as agreed.
use std::collections::BTreeMap as Map;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "axiom-diff-imp-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn z3() -> Option<String> {
    if let Ok(path) = std::env::var("AXIOM_Z3")
        && Path::new(&path).exists()
    {
        return Some(path);
    }
    let local = Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/bin/z3.exe");
    if local.exists() {
        return Some(local.to_string_lossy().into_owned());
    }
    None
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
enum Expr {
    Int(i64),
    Var(String),
    Index(String, Box<Expr>),
    Len(String),
    Bin(String, Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Forall {
        var: String,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
    Old(Box<Expr>),
}

fn int(n: i64) -> Expr {
    Expr::Int(n)
}
fn var(name: &str) -> Expr {
    Expr::Var(name.into())
}
fn bin(op: &str, a: Expr, b: Expr) -> Expr {
    Expr::Bin(op.into(), Box::new(a), Box::new(b))
}
fn idx(array: &str, index: Expr) -> Expr {
    Expr::Index(array.into(), Box::new(index))
}
fn len(array: &str) -> Expr {
    Expr::Len(array.into())
}
fn old(e: Expr) -> Expr {
    Expr::Old(Box::new(e))
}
fn forall(var_name: &str, lo: Expr, hi: Expr, body: Expr) -> Expr {
    Expr::Forall {
        var: var_name.into(),
        lo: Box::new(lo),
        hi: Box::new(hi),
        body: Box::new(body),
    }
}

fn expr_src(e: &Expr) -> String {
    match e {
        Expr::Int(n) => n.to_string(),
        Expr::Var(name) => name.clone(),
        Expr::Index(array, index) => format!("({array}[{}])", expr_src(index)),
        Expr::Len(array) => format!("length({array})"),
        Expr::Bin(op, a, b) => format!("({} {op} {})", expr_src(a), expr_src(b)),
        Expr::Neg(a) => format!("(-{})", expr_src(a)),
        Expr::If(c, a, b) => format!(
            "(if {} then {} else {})",
            expr_src(c),
            expr_src(a),
            expr_src(b)
        ),
        Expr::Forall { var, lo, hi, body } => format!(
            "(forall {var} in {}..{} :: {})",
            expr_src(lo),
            expr_src(hi),
            expr_src(body)
        ),
        Expr::Old(x) => format!("old({})", expr_src(x)),
    }
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
enum CallMode {
    Discard,
    Bind(String),
    Assign(String),
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
enum Stmt {
    Let {
        name: String,
        init: Expr,
        mutable: bool,
    },
    Assign {
        name: String,
        value: Expr,
    },
    IndexAssign {
        array: String,
        index: Expr,
        value: Expr,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    While {
        cond: Expr,
        invariants: Vec<Expr>,
        decreases: Vec<Expr>,
        body: Vec<Stmt>,
    },
    Assert(Expr),
    Return(Option<Expr>),
    Call {
        proc: String,
        args: Vec<Expr>,
        mode: CallMode,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParamTy {
    Int,
    ArrayInt,
}

#[derive(Clone, Debug)]
struct Proc {
    name: String,
    params: Vec<(String, ParamTy)>,
    out: Option<ParamTy>,
    requires: Vec<Expr>,
    ensures: Vec<Expr>,
    reads: Vec<String>,
    modifies: Vec<String>,
    body: Vec<Stmt>,
    entry: bool,
}

#[derive(Clone, Debug, Default)]
struct Program {
    procs: Vec<Proc>,
}

fn stmt_src(stmt: &Stmt, indent: &str, out: &mut String) {
    match stmt {
        Stmt::Let {
            name,
            init,
            mutable,
        } => {
            if *mutable {
                out.push_str(&format!(
                    "{indent}var {name}: Integer := {};\n",
                    expr_src(init)
                ));
            } else {
                out.push_str(&format!(
                    "{indent}let {name}: Integer = {};\n",
                    expr_src(init)
                ));
            }
        }
        Stmt::Assign { name, value } => {
            out.push_str(&format!("{indent}{name} := {};\n", expr_src(value)));
        }
        Stmt::IndexAssign {
            array,
            index,
            value,
        } => {
            out.push_str(&format!(
                "{indent}{array}[{}] := {};\n",
                expr_src(index),
                expr_src(value)
            ));
        }
        Stmt::If {
            cond,
            then_body,
            else_body,
        } => {
            out.push_str(&format!("{indent}if {} {{\n", expr_src(cond)));
            for s in then_body {
                stmt_src(s, &format!("{indent}    "), out);
            }
            out.push_str(&format!("{indent}}} else {{\n"));
            for s in else_body {
                stmt_src(s, &format!("{indent}    "), out);
            }
            out.push_str(&format!("{indent}}}\n"));
        }
        Stmt::While {
            cond,
            invariants,
            decreases,
            body,
        } => {
            out.push_str(&format!("{indent}while {}\n", expr_src(cond)));
            for inv in invariants {
                out.push_str(&format!("{indent}    invariant {}\n", expr_src(inv)));
            }
            for dec in decreases {
                out.push_str(&format!("{indent}    decreases {}\n", expr_src(dec)));
            }
            out.push_str(&format!("{indent}{{\n"));
            for s in body {
                stmt_src(s, &format!("{indent}    "), out);
            }
            out.push_str(&format!("{indent}}}\n"));
        }
        Stmt::Assert(cond) => {
            out.push_str(&format!("{indent}assert {};\n", expr_src(cond)));
        }
        Stmt::Return(value) => match value {
            Some(v) => out.push_str(&format!("{indent}return {};\n", expr_src(v))),
            None => out.push_str(&format!("{indent}return;\n")),
        },
        Stmt::Call { proc, args, mode } => {
            let args = args.iter().map(expr_src).collect::<Vec<_>>().join(", ");
            match mode {
                CallMode::Discard => {
                    out.push_str(&format!("{indent}call {proc}({args});\n"));
                }
                CallMode::Bind(name) => {
                    out.push_str(&format!(
                        "{indent}let {name}: Integer = call {proc}({args});\n"
                    ));
                }
                CallMode::Assign(name) => {
                    out.push_str(&format!("{indent}{name} := call {proc}({args});\n"));
                }
            }
        }
    }
}

fn program_src(program: &Program) -> String {
    let mut out = String::new();
    for p in &program.procs {
        if p.entry {
            out.push_str("entry ");
        }
        out.push_str(&format!("proc {}(", p.name));
        out.push_str(
            &p.params
                .iter()
                .map(|(name, ty)| match ty {
                    ParamTy::Int => format!("{name}: Integer"),
                    ParamTy::ArrayInt => format!("{name}: Array<Integer>"),
                })
                .collect::<Vec<_>>()
                .join(", "),
        );
        out.push(')');
        if p.out.is_some() {
            out.push_str(" -> Integer");
        }
        out.push('\n');
        for req in &p.requires {
            out.push_str(&format!("    require {}\n", expr_src(req)));
        }
        for ens in &p.ensures {
            out.push_str(&format!("    ensure {}\n", expr_src(ens)));
        }
        if !p.reads.is_empty() {
            out.push_str(&format!("    reads {}\n", p.reads.join(", ")));
        }
        if !p.modifies.is_empty() {
            out.push_str(&format!("    modifies {}\n", p.modifies.join(", ")));
        }
        out.push_str("{\n");
        for s in &p.body {
            stmt_src(s, "    ", &mut out);
        }
        out.push_str("}\n\n");
    }
    out
}

#[derive(Clone, Debug, Default)]
struct State {
    vars: Map<String, i64>,
    arrays: Map<String, Vec<i64>>,
}

#[derive(Clone, Debug)]
enum ArgVal {
    Int(i64),
    Array(Vec<i64>),
}

fn eval(
    e: &Expr,
    state: &State,
    old_state: Option<&State>,
    env: &Map<String, i64>,
) -> Result<i64, String> {
    match e {
        Expr::Int(n) => Ok(*n),
        Expr::Var(name) => env
            .get(name)
            .or_else(|| state.vars.get(name))
            .copied()
            .ok_or_else(|| format!("unknown variable {name}")),
        Expr::Index(array, index) => {
            let i = eval(index, state, old_state, env)?;
            let a = state
                .arrays
                .get(array)
                .ok_or_else(|| format!("unknown array {array}"))?;
            if i < 0 || i as usize >= a.len() {
                return Err(format!("index out of bounds: {i} for length {}", a.len()));
            }
            Ok(a[i as usize])
        }
        Expr::Len(array) => Ok(state
            .arrays
            .get(array)
            .ok_or_else(|| format!("unknown array {array}"))?
            .len() as i64),
        Expr::Bin(op, a, b) => {
            if op == "and" {
                let x = eval(a, state, old_state, env)?;
                if x == 0 {
                    return Ok(0);
                }
                return Ok(i64::from(eval(b, state, old_state, env)? != 0));
            }
            if op == "or" {
                let x = eval(a, state, old_state, env)?;
                if x != 0 {
                    return Ok(1);
                }
                return Ok(i64::from(eval(b, state, old_state, env)? != 0));
            }
            if op == "==>" {
                let x = eval(a, state, old_state, env)?;
                if x == 0 {
                    return Ok(1);
                }
                return Ok(i64::from(eval(b, state, old_state, env)? != 0));
            }
            let x = eval(a, state, old_state, env)?;
            let y = eval(b, state, old_state, env)?;
            Ok(match op.as_str() {
                "+" => x + y,
                "-" => x - y,
                "*" => x * y,
                "/" => {
                    if y == 0 {
                        return Err("division by zero".into());
                    }
                    x / y
                }
                "%" => {
                    if y == 0 {
                        return Err("division by zero".into());
                    }
                    x % y
                }
                "==" => i64::from(x == y),
                "!=" => i64::from(x != y),
                "<" => i64::from(x < y),
                "<=" => i64::from(x <= y),
                ">" => i64::from(x > y),
                ">=" => i64::from(x >= y),
                _ => return Err(format!("unknown operator {op}")),
            })
        }
        Expr::Neg(a) => Ok(-eval(a, state, old_state, env)?),
        Expr::If(c, a, b) => {
            if eval(c, state, old_state, env)? != 0 {
                eval(a, state, old_state, env)
            } else {
                eval(b, state, old_state, env)
            }
        }
        Expr::Forall { var, lo, hi, body } => {
            let l = eval(lo, state, old_state, env)?;
            let h = eval(hi, state, old_state, env)?;
            if l > h {
                return Ok(1);
            }
            for i in l..=h {
                let mut inner = env.clone();
                inner.insert(var.clone(), i);
                if eval(body, state, old_state, &inner)? == 0 {
                    return Ok(0);
                }
            }
            Ok(1)
        }
        Expr::Old(x) => {
            let old_state = old_state.ok_or("old is not available")?;
            eval(x, old_state, None, env)
        }
    }
}

fn eval_bool(
    e: &Expr,
    state: &State,
    old_state: Option<&State>,
    env: &Map<String, i64>,
) -> Result<bool, String> {
    Ok(eval(e, state, old_state, env)? != 0)
}

enum Flow {
    Continue,
    Return(Option<i64>),
}

enum ExecOutcome {
    Skipped,
    Done {
        result: Option<i64>,
        args: Vec<ArgVal>,
    },
}

fn exec_stmts(
    program: &Program,
    caller: &Proc,
    state: &mut State,
    stmts: &[Stmt],
    depth: usize,
) -> Result<Flow, String> {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, init, .. } => {
                let value = eval(init, state, None, &Map::new())?;
                state.vars.insert(name.clone(), value);
            }
            Stmt::Assign { name, value } => {
                let v = eval(value, state, None, &Map::new())?;
                if !state.vars.contains_key(name) {
                    return Err(format!("unknown variable {name}"));
                }
                state.vars.insert(name.clone(), v);
            }
            Stmt::IndexAssign {
                array,
                index,
                value,
            } => {
                let i = eval(index, state, None, &Map::new())?;
                let v = eval(value, state, None, &Map::new())?;
                let a = state
                    .arrays
                    .get_mut(array)
                    .ok_or_else(|| format!("unknown array {array}"))?;
                if i < 0 || i as usize >= a.len() {
                    return Err(format!("index out of bounds: {i} for length {}", a.len()));
                }
                a[i as usize] = v;
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let c = eval_bool(cond, state, None, &Map::new())?;
                let branch = if c { then_body } else { else_body };
                if let Flow::Return(v) = exec_stmts(program, caller, state, branch, depth)? {
                    return Ok(Flow::Return(v));
                }
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                for inv in invariants {
                    if !eval_bool(inv, state, None, &Map::new())? {
                        return Err("loop invariant does not hold on entry".into());
                    }
                }
                let mut iterations = 0usize;
                loop {
                    iterations += 1;
                    if iterations > 1000 {
                        return Err("loop iteration limit exceeded".into());
                    }
                    if !eval_bool(cond, state, None, &Map::new())? {
                        break;
                    }
                    let mut old_dec = vec![];
                    for dec in decreases {
                        let v = eval(dec, state, None, &Map::new())?;
                        if v < 0 {
                            return Err("negative loop decreases".into());
                        }
                        old_dec.push(v);
                    }
                    if let Flow::Return(v) = exec_stmts(program, caller, state, body, depth)? {
                        return Ok(Flow::Return(v));
                    }
                    for inv in invariants {
                        if !eval_bool(inv, state, None, &Map::new())? {
                            return Err("loop invariant is not preserved".into());
                        }
                    }
                    for (dec, old_v) in decreases.iter().zip(old_dec) {
                        let new_v = eval(dec, state, None, &Map::new())?;
                        if new_v >= old_v {
                            return Err("loop decreases did not strictly decrease".into());
                        }
                    }
                }
            }
            Stmt::Assert(cond) => {
                if !eval_bool(cond, state, None, &Map::new())? {
                    return Err("assertion failed".into());
                }
            }
            Stmt::Return(value) => {
                let v = match value {
                    Some(e) => Some(eval(e, state, None, &Map::new())?),
                    None => None,
                };
                return Ok(Flow::Return(v));
            }
            Stmt::Call { proc, args, mode } => {
                let callee = program
                    .procs
                    .iter()
                    .find(|p| &p.name == proc)
                    .ok_or_else(|| format!("unknown procedure {proc}"))?;
                if args.len() != callee.params.len() {
                    return Err(format!("wrong arity in call to {proc}"));
                }
                let mut arg_vals = vec![];
                let mut array_args: Map<String, String> = Map::new();
                for ((formal, ty), arg) in callee.params.iter().zip(args) {
                    match ty {
                        ParamTy::Int => {
                            arg_vals.push(ArgVal::Int(eval(arg, state, None, &Map::new())?));
                        }
                        ParamTy::ArrayInt => {
                            let Expr::Var(name) = arg else {
                                return Err("array argument must be a variable".into());
                            };
                            if array_args.values().any(|v| v == name) {
                                return Err("array passed to multiple parameters".into());
                            }
                            if callee.modifies.contains(formal) && !caller.modifies.contains(name) {
                                return Err("caller modifies does not cover callee".into());
                            }
                            if (callee.reads.contains(formal) || callee.modifies.contains(formal))
                                && !caller.reads.contains(name)
                                && !caller.modifies.contains(name)
                            {
                                return Err("caller reads/modifies does not cover callee".into());
                            }
                            array_args.insert(formal.clone(), name.clone());
                            let arr = state
                                .arrays
                                .get(name)
                                .ok_or_else(|| format!("unknown array {name}"))?
                                .clone();
                            arg_vals.push(ArgVal::Array(arr));
                        }
                    }
                }
                let outcome = exec_proc(program, callee, arg_vals, depth + 1)?;
                let ExecOutcome::Done { result, args } = outcome else {
                    return Err("callee precondition is false".into());
                };
                for (i, (formal, ty)) in callee.params.iter().enumerate() {
                    if *ty == ParamTy::ArrayInt
                        && callee.modifies.contains(formal)
                        && let Some(caller_name) = array_args.get(formal)
                        && let ArgVal::Array(arr) = &args[i]
                    {
                        state.arrays.insert(caller_name.clone(), arr.clone());
                    }
                }
                match mode {
                    CallMode::Discard => {
                        if result.is_some() {
                            return Err("call result discarded".into());
                        }
                    }
                    CallMode::Bind(name) => {
                        let r = result.ok_or("procedure has no result")?;
                        state.vars.insert(name.clone(), r);
                    }
                    CallMode::Assign(name) => {
                        let r = result.ok_or("procedure has no result")?;
                        if !state.vars.contains_key(name) {
                            return Err(format!("unknown variable {name}"));
                        }
                        state.vars.insert(name.clone(), r);
                    }
                }
            }
        }
    }
    Ok(Flow::Continue)
}

fn exec_proc(
    program: &Program,
    proc: &Proc,
    args: Vec<ArgVal>,
    depth: usize,
) -> Result<ExecOutcome, String> {
    if depth > 16 {
        return Err("call depth exceeded".into());
    }
    if args.len() != proc.params.len() {
        return Err("wrong argument count".into());
    }
    let mut state = State::default();
    for ((name, ty), value) in proc.params.iter().zip(&args) {
        match (ty, value) {
            (ParamTy::Int, ArgVal::Int(v)) => {
                state.vars.insert(name.clone(), *v);
            }
            (ParamTy::ArrayInt, ArgVal::Array(a)) => {
                state.arrays.insert(name.clone(), a.clone());
            }
            _ => return Err("argument type mismatch".into()),
        }
    }
    let old_state = state.clone();
    for req in &proc.requires {
        if !eval_bool(req, &state, None, &Map::new())? {
            return Ok(ExecOutcome::Skipped);
        }
    }
    let flow = exec_stmts(program, proc, &mut state, &proc.body, depth)?;
    let result = match flow {
        Flow::Continue => {
            if proc.out.is_some() {
                return Err("procedure finished without return".into());
            }
            None
        }
        Flow::Return(v) => v,
    };
    if proc.out.is_some() && result.is_none() {
        return Err("missing result".into());
    }
    let mut env = Map::new();
    if let Some(r) = result {
        env.insert("result".into(), r);
    }
    for ens in &proc.ensures {
        if !eval_bool(ens, &state, Some(&old_state), &env)? {
            return Err("postcondition violated".into());
        }
    }
    let mut out_args = vec![];
    for (name, ty) in &proc.params {
        match ty {
            ParamTy::Int => out_args.push(ArgVal::Int(state.vars[name])),
            ParamTy::ArrayInt => out_args.push(ArgVal::Array(state.arrays[name].clone())),
        }
    }
    Ok(ExecOutcome::Done {
        result,
        args: out_args,
    })
}

fn reference_verdict(program: &Program) -> Result<(), String> {
    let entry = program
        .procs
        .iter()
        .find(|p| p.entry)
        .ok_or("no entry procedure")?;
    let mut domains: Vec<Vec<ArgVal>> = vec![];
    for (_, ty) in &entry.params {
        match ty {
            ParamTy::Int => {
                domains.push((-1..=4).map(ArgVal::Int).collect());
            }
            ParamTy::ArrayInt => {
                let mut arrays = vec![];
                for len in 0..=2usize {
                    let mut current = vec![];
                    fn build(len: usize, current: &mut Vec<i64>, out: &mut Vec<Vec<i64>>) {
                        if current.len() == len {
                            out.push(current.clone());
                            return;
                        }
                        for v in [-1i64, 0, 1] {
                            current.push(v);
                            build(len, current, out);
                            current.pop();
                        }
                    }
                    build(len, &mut current, &mut arrays);
                }
                domains.push(arrays.into_iter().map(ArgVal::Array).collect());
            }
        }
    }
    let mut any = false;
    fn enumerate(
        program: &Program,
        entry: &Proc,
        domains: &[Vec<ArgVal>],
        idx: usize,
        current: &mut Vec<ArgVal>,
        any: &mut bool,
    ) -> Result<(), String> {
        if idx == domains.len() {
            match exec_proc(program, entry, current.clone(), 0)? {
                ExecOutcome::Skipped => {}
                ExecOutcome::Done { .. } => *any = true,
            }
            return Ok(());
        }
        for value in &domains[idx] {
            current.push(value.clone());
            enumerate(program, entry, domains, idx + 1, current, any)?;
            current.pop();
        }
        Ok(())
    }
    enumerate(program, entry, &domains, 0, &mut vec![], &mut any)?;
    if !any {
        return Err("empty precondition".into());
    }
    Ok(())
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn pick(&mut self, n: usize) -> usize {
        (self.next() as usize) % n
    }
}

fn write_program(mutation: usize, k: i64, off: i64) -> Program {
    let bounds = bin(
        "and",
        bin("<=", int(0), var("i")),
        bin("<", var("i"), len("a")),
    );
    let requires = if mutation == 4 { vec![] } else { vec![bounds] };
    let second_ensure = if mutation == 2 {
        bin("==", idx("a", var("i")), bin("+", var("v"), int(k)))
    } else {
        bin("==", idx("a", var("i")), var("v"))
    };
    let result = if mutation == 1 {
        bin("+", var("v"), int(k))
    } else {
        var("v")
    };
    let index = if mutation == 3 {
        bin("+", var("i"), int(off))
    } else {
        var("i")
    };
    Program {
        procs: vec![Proc {
            name: "p".into(),
            params: vec![
                ("a".into(), ParamTy::ArrayInt),
                ("i".into(), ParamTy::Int),
                ("v".into(), ParamTy::Int),
            ],
            out: Some(ParamTy::Int),
            requires,
            ensures: vec![bin("==", var("result"), result), second_ensure],
            reads: vec![],
            modifies: vec!["a".into()],
            body: vec![
                Stmt::IndexAssign {
                    array: "a".into(),
                    index,
                    value: var("v"),
                },
                Stmt::Return(Some(var("v"))),
            ],
            entry: true,
        }],
    }
}

fn branch_program(mutation: usize, k: i64) -> Program {
    let bounds = bin(
        "and",
        bin("<=", int(0), var("i")),
        bin("<", var("i"), len("a")),
    );
    let cond = if mutation == 1 {
        bin(">", var("v"), int(0))
    } else {
        bin(">=", var("v"), int(0))
    };
    let expected = Expr::If(
        Box::new(bin(">=", var("v"), int(0))),
        Box::new(var("v")),
        Box::new(old(idx("a", var("i")))),
    );
    let frame_rhs = if mutation == 2 {
        bin("+", old(idx("a", var("j"))), int(k))
    } else {
        old(idx("a", var("j")))
    };
    let frame = forall(
        "j",
        int(0),
        bin("-", len("a"), int(1)),
        bin(
            "==>",
            bin("!=", var("j"), var("i")),
            bin("==", idx("a", var("j")), frame_rhs),
        ),
    );
    let result = if mutation == 3 {
        bin("+", var("v"), int(k))
    } else {
        var("v")
    };
    let stored = if mutation == 4 {
        bin("+", var("v"), int(k))
    } else {
        var("v")
    };
    Program {
        procs: vec![Proc {
            name: "p".into(),
            params: vec![
                ("a".into(), ParamTy::ArrayInt),
                ("i".into(), ParamTy::Int),
                ("v".into(), ParamTy::Int),
            ],
            out: Some(ParamTy::Int),
            requires: vec![bounds],
            ensures: vec![
                bin("==", var("result"), result),
                bin("==", idx("a", var("i")), expected),
                frame,
            ],
            reads: vec![],
            modifies: vec!["a".into()],
            body: vec![
                Stmt::If {
                    cond,
                    then_body: vec![Stmt::IndexAssign {
                        array: "a".into(),
                        index: var("i"),
                        value: stored,
                    }],
                    else_body: vec![],
                },
                Stmt::Return(Some(var("v"))),
            ],
            entry: true,
        }],
    }
}

fn loop_program(mutation: usize, k: i64) -> Program {
    let requires = vec![bin(
        "and",
        bin("<=", int(0), var("n")),
        bin("<=", var("n"), int(4)),
    )];
    let inv1 = bin(
        "and",
        bin("<=", int(0), var("i")),
        bin("<=", var("i"), var("n")),
    );
    let inv2 = if mutation == 1 {
        bin(
            "==",
            bin("+", var("acc"), var("i")),
            bin("+", var("n"), int(k)),
        )
    } else {
        bin("==", bin("+", var("acc"), var("i")), var("n"))
    };
    let body = if mutation == 2 {
        vec![
            Stmt::Assign {
                name: "acc".into(),
                value: bin("+", var("acc"), int(k.max(2))),
            },
            Stmt::Assign {
                name: "i".into(),
                value: bin("-", var("i"), int(1)),
            },
        ]
    } else if mutation == 3 {
        vec![Stmt::Assign {
            name: "i".into(),
            value: var("i"),
        }]
    } else {
        vec![
            Stmt::Assign {
                name: "acc".into(),
                value: bin("+", var("acc"), int(1)),
            },
            Stmt::Assign {
                name: "i".into(),
                value: bin("-", var("i"), int(1)),
            },
        ]
    };
    let result = if mutation == 4 {
        bin("+", var("acc"), int(k))
    } else {
        var("acc")
    };
    Program {
        procs: vec![Proc {
            name: "p".into(),
            params: vec![("n".into(), ParamTy::Int)],
            out: Some(ParamTy::Int),
            requires,
            ensures: vec![bin("==", var("result"), var("n"))],
            reads: vec![],
            modifies: vec![],
            body: vec![
                Stmt::Let {
                    name: "i".into(),
                    init: var("n"),
                    mutable: true,
                },
                Stmt::Let {
                    name: "acc".into(),
                    init: int(0),
                    mutable: true,
                },
                Stmt::While {
                    cond: bin(">", var("i"), int(0)),
                    invariants: vec![inv1, inv2],
                    decreases: vec![var("i")],
                    body,
                },
                Stmt::Return(Some(result)),
            ],
            entry: true,
        }],
    }
}

fn call_program(mutation: usize, k: i64) -> Program {
    let bounds = bin(
        "and",
        bin("<=", int(0), var("i")),
        bin("<", var("i"), len("a")),
    );
    let callee_ensure = if mutation == 2 {
        bin("==", idx("a", var("i")), bin("+", var("v"), int(k)))
    } else {
        bin("==", idx("a", var("i")), var("v"))
    };
    let callee = Proc {
        name: "set_at".into(),
        params: vec![
            ("a".into(), ParamTy::ArrayInt),
            ("i".into(), ParamTy::Int),
            ("v".into(), ParamTy::Int),
        ],
        out: None,
        requires: vec![bounds.clone()],
        ensures: vec![
            callee_ensure,
            forall(
                "j",
                int(0),
                bin("-", len("a"), int(1)),
                bin(
                    "==>",
                    bin("!=", var("j"), var("i")),
                    bin("==", idx("a", var("j")), old(idx("a", var("j")))),
                ),
            ),
        ],
        reads: vec![],
        modifies: vec!["a".into()],
        body: vec![Stmt::IndexAssign {
            array: "a".into(),
            index: var("i"),
            value: var("v"),
        }],
        entry: false,
    };
    let caller_requires = if mutation == 3 {
        vec![bin(
            "and",
            bin("<=", int(0), var("i")),
            bin("<", int(0), len("b")),
        )]
    } else {
        vec![bin("and", bounds, bin("<", int(0), len("b")))]
    };
    let frame_b = if mutation == 1 {
        bin(
            "==",
            idx("b", int(0)),
            bin("+", old(idx("b", int(0))), int(k)),
        )
    } else {
        bin("==", idx("b", int(0)), old(idx("b", int(0))))
    };
    let call_value = if mutation == 4 {
        bin("+", var("v"), int(k))
    } else {
        var("v")
    };
    let result = if mutation == 5 {
        bin("+", var("v"), int(k))
    } else {
        var("v")
    };
    let entry = Proc {
        name: "p".into(),
        params: vec![
            ("a".into(), ParamTy::ArrayInt),
            ("b".into(), ParamTy::ArrayInt),
            ("i".into(), ParamTy::Int),
            ("v".into(), ParamTy::Int),
        ],
        out: Some(ParamTy::Int),
        requires: caller_requires,
        ensures: vec![
            bin("==", var("result"), result),
            bin("==", idx("a", var("i")), var("v")),
            frame_b,
        ],
        reads: vec!["b".into()],
        modifies: vec!["a".into()],
        body: vec![
            Stmt::Call {
                proc: "set_at".into(),
                args: vec![var("a"), var("i"), call_value],
                mode: CallMode::Discard,
            },
            Stmt::Return(Some(var("v"))),
        ],
        entry: true,
    };
    Program {
        procs: vec![callee, entry],
    }
}

#[test]
fn differential_imperative_vc_matches_reference() {
    let Some(z3) = z3() else {
        return;
    };
    let temp = Temp::new();
    let mut rng = Rng(0x5eed_1234_abcd_9876);
    let mut valid_count = 0;
    let mut invalid_count = 0;
    for case in 0..12 {
        let template = case % 4;
        let mutation = if case < 4 { 0 } else { 1 + rng.pick(4) };
        let k = 1 + rng.pick(2) as i64;
        let off = if rng.pick(2) == 0 { 1 } else { -1 };
        let program = match template {
            0 => write_program(mutation, k, off),
            1 => branch_program(mutation, k),
            2 => loop_program(mutation, k),
            _ => call_program(mutation, k),
        };
        let expected = reference_verdict(&program);
        let source = program_src(&program);
        let src = temp.file(&format!("case_{case}.ax"));
        fs::write(&src, &source).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_axiom"))
            .args([
                "check",
                src.to_str().unwrap(),
                "--z3",
                &z3,
                "--time-ms",
                "20000",
            ])
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        match expected {
            Ok(()) => {
                valid_count += 1;
                assert!(
                    out.status.success(),
                    "case {case} expected valid but rejected:\n{source}\n{stderr}"
                );
            }
            Err(reason) => {
                invalid_count += 1;
                assert!(
                    !out.status.success(),
                    "case {case} expected invalid ({reason}) but accepted:\n{source}"
                );
                assert!(
                    stderr.contains("counterexample"),
                    "case {case} rejected without counterexample ({reason}):\n{source}\n{stderr}"
                );
            }
        }
    }
    assert!(valid_count >= 4 && invalid_count >= 4);
}
