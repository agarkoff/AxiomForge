//! Independent proof-certificate kernel and a proof-producing linear arithmetic
//! solver for the strict-proofs mode.
//!
//! The checker in this module is intentionally self-contained: it parses the
//! obligation's quantifier-free integer/boolean fragment, lowers it to CNF with
//! a deterministic Tseitin translation, verifies every Farkas lemma using exact
//! rational arithmetic, and then checks propositional unsatisfiability of the
//! CNF plus the verified lemmas with its own DPLL procedure.  Z3 is not used
//! here, neither in the checker nor in the producer.
//!
//! The format covers quantifier-free linear integer/rational arithmetic with
//! booleans, comparisons, implication, and `ite`.  Quantifiers, arrays,
//! datatypes, strings and uninterpreted functions are rejected and remain open
//! in strict mode.  Correctness is relative to the ordinary mathematical
//! semantics of that fragment; the parser/lowering are part of the trusted
//! computing base of this slice.

use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Sort of an integer/boolean variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum VarSort {
    Int,
    Bool,
}

/// Input to the certificate checker: names/sorts of constants used by the
/// assumptions and the goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Problem {
    pub variables: Vec<(String, VarSort)>,
    pub assumptions: Vec<String>,
    pub goal: String,
}

impl Problem {
    pub fn new(variables: Vec<(String, VarSort)>, assumptions: Vec<String>, goal: String) -> Self {
        Self {
            variables,
            assumptions,
            goal,
        }
    }
}

/// Errors returned by parsing, proving and checking certificates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertificateError {
    Unsupported(String),
    Invalid(String),
    NotProved(String),
}

impl fmt::Display for CertificateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported(s) => write!(f, "unsupported by certificate fragment: {s}"),
            Self::Invalid(s) => write!(f, "invalid certificate: {s}"),
            Self::NotProved(s) => write!(f, "no certificate: {s}"),
        }
    }
}

impl std::error::Error for CertificateError {}

/// Exact rational number with a positive canonical denominator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rational {
    pub num: BigInt,
    pub den: BigInt,
}

fn big_abs(value: &BigInt) -> BigInt {
    if *value < BigInt::from(0) {
        -value.clone()
    } else {
        value.clone()
    }
}

fn big_gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    a = big_abs(&a);
    b = big_abs(&b);
    while b != BigInt::from(0) {
        let r = a % &b;
        a = b;
        b = r;
    }
    if a == BigInt::from(0) {
        BigInt::from(1)
    } else {
        a
    }
}

impl Rational {
    pub fn new(num: BigInt, den: BigInt) -> Result<Self, CertificateError> {
        if den == BigInt::from(0) {
            return Err(CertificateError::Invalid(
                "rational with zero denominator".into(),
            ));
        }
        let (num, den) = if den < BigInt::from(0) {
            (-num, -den)
        } else {
            (num, den)
        };
        let g = big_gcd(num.clone(), den.clone());
        Ok(Self {
            num: num / &g,
            den: den / &g,
        })
    }
    pub fn from_int(value: BigInt) -> Self {
        Self {
            num: value,
            den: BigInt::from(1),
        }
    }
    pub fn zero() -> Self {
        Self::from_int(BigInt::from(0))
    }
    pub fn one() -> Self {
        Self::from_int(BigInt::from(1))
    }
    fn is_zero(&self) -> bool {
        self.num == BigInt::from(0)
    }
    fn is_negative(&self) -> bool {
        self.num < BigInt::from(0)
    }
    fn is_positive(&self) -> bool {
        self.num > BigInt::from(0)
    }
    fn sign_ok(&self) -> bool {
        self.den > BigInt::from(0) && big_gcd(self.num.clone(), self.den.clone()) == BigInt::from(1)
    }
    fn add(&self, other: &Self) -> Self {
        Self::new(
            &self.num * &other.den + &other.num * &self.den,
            &self.den * &other.den,
        )
        .expect("nonzero denominators")
    }
    fn mul(&self, other: &Self) -> Self {
        Self::new(&self.num * &other.num, &self.den * &other.den).expect("nonzero denominators")
    }
    fn neg(&self) -> Self {
        Self {
            num: -self.num.clone(),
            den: self.den.clone(),
        }
    }
    fn cmp_zero(&self) -> std::cmp::Ordering {
        self.num.cmp(&BigInt::from(0))
    }
}

/// Linear atom `sum(coeffs[i] * variables[i]) + constant <= 0`, or `< 0`
/// when `strict` is set.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Atom {
    pub coeffs: BTreeMap<String, BigInt>,
    pub constant: BigInt,
    pub strict: bool,
}

impl Atom {
    fn from_lin(lin: Lin, strict: bool) -> Self {
        let mut coeffs = BTreeMap::new();
        for (name, coeff) in lin.coeffs {
            if coeff != BigInt::from(0) {
                coeffs.insert(name, coeff);
            }
        }
        Self {
            coeffs,
            constant: lin.constant,
            strict,
        }
    }
    fn negate(&self) -> Self {
        let mut coeffs = BTreeMap::new();
        for (name, coeff) in &self.coeffs {
            coeffs.insert(name.clone(), -coeff.clone());
        }
        Self {
            coeffs,
            constant: -self.constant.clone(),
            strict: !self.strict,
        }
    }
    fn to_rational_constraint(&self) -> Constraint {
        let mut coeffs = BTreeMap::new();
        for (name, coeff) in &self.coeffs {
            coeffs.insert(name.clone(), Rational::from_int(coeff.clone()));
        }
        Constraint {
            coeffs,
            constant: Rational::from_int(self.constant.clone()),
            strict: self.strict,
        }
    }
}

fn negate_constraint(atom: &Atom) -> Constraint {
    atom.negate().to_rational_constraint()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClauseLiteral {
    pub atom: Atom,
    pub positive: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryLemma {
    pub clause: Vec<ClauseLiteral>,
    pub farkas: Vec<Rational>,
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Certificate {
    pub lemmas: Vec<TheoryLemma>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Lin {
    coeffs: BTreeMap<String, BigInt>,
    constant: BigInt,
}

impl Lin {
    fn zero() -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: BigInt::from(0),
        }
    }
    fn constant(value: BigInt) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: value,
        }
    }
    fn variable(name: String) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(name, BigInt::from(1));
        Self {
            coeffs,
            constant: BigInt::from(0),
        }
    }
    fn add(&self, other: &Self) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (name, coeff) in &other.coeffs {
            let entry = coeffs
                .entry(name.clone())
                .or_insert_with(|| BigInt::from(0));
            *entry += coeff;
            if *entry == BigInt::from(0) {
                coeffs.remove(name);
            }
        }
        Self {
            coeffs,
            constant: &self.constant + &other.constant,
        }
    }
    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }
    fn neg(&self) -> Self {
        let mut coeffs = BTreeMap::new();
        for (name, coeff) in &self.coeffs {
            coeffs.insert(name.clone(), -coeff.clone());
        }
        Self {
            coeffs,
            constant: -self.constant.clone(),
        }
    }
    fn scale(&self, factor: &BigInt) -> Self {
        let mut coeffs = BTreeMap::new();
        for (name, coeff) in &self.coeffs {
            let value = coeff * factor;
            if value != BigInt::from(0) {
                coeffs.insert(name.clone(), value);
            }
        }
        Self {
            coeffs,
            constant: &self.constant * factor,
        }
    }
    fn is_constant(&self) -> bool {
        self.coeffs.is_empty()
    }
}

// ---------------------------------------------------------------------------
// S-expression parsing and typed term parsing

#[derive(Clone, Debug)]
enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

fn tokenize(text: &str) -> Result<Vec<String>, CertificateError> {
    let bytes = text.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < bytes.len() {
        let c = bytes[i] as char;
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '(' || c == ')' {
            out.push(c.to_string());
            i += 1;
            continue;
        }
        if c == '"' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push(text[start..i].to_string());
            continue;
        }
        let start = i;
        while i < bytes.len() {
            let ch = bytes[i] as char;
            if ch.is_whitespace() || ch == '(' || ch == ')' || ch == '"' {
                break;
            }
            i += 1;
        }
        out.push(text[start..i].to_string());
    }
    Ok(out)
}

fn parse_sexp_tokens(tokens: &[String], pos: &mut usize) -> Result<Sexp, CertificateError> {
    if *pos >= tokens.len() {
        return Err(CertificateError::Unsupported(
            "unexpected end of term".into(),
        ));
    }
    let token = &tokens[*pos];
    *pos += 1;
    if token == "(" {
        let mut items = Vec::new();
        loop {
            if *pos >= tokens.len() {
                return Err(CertificateError::Unsupported("unclosed '('".into()));
            }
            if tokens[*pos] == ")" {
                *pos += 1;
                return Ok(Sexp::List(items));
            }
            items.push(parse_sexp_tokens(tokens, pos)?);
        }
    }
    if token == ")" {
        return Err(CertificateError::Unsupported("unexpected ')'".into()));
    }
    Ok(Sexp::Atom(token.clone()))
}

fn parse_sexp(text: &str) -> Result<Sexp, CertificateError> {
    let tokens = tokenize(text)?;
    let mut pos = 0;
    let sexp = parse_sexp_tokens(&tokens, &mut pos)?;
    if pos != tokens.len() {
        return Err(CertificateError::Unsupported("trailing tokens".into()));
    }
    Ok(sexp)
}

#[derive(Clone, Debug)]
enum Expr {
    Bool(bool),
    Int(BigInt),
    Var(String, VarSort),
    Not(Box<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    Implies(Box<Expr>, Box<Expr>),
    Ite(Box<Expr>, Box<Expr>, Box<Expr>),
    Cmp(CmpOp, Box<Expr>, Box<Expr>),
    Eq(Box<Expr>, Box<Expr>),
    Distinct(Box<Expr>, Box<Expr>),
    Add(Vec<Expr>),
    Sub(Vec<Expr>),
    Mul(Vec<Expr>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CmpOp {
    Le,
    Lt,
    Ge,
    Gt,
}

fn expr_sort(expr: &Expr) -> VarSort {
    match expr {
        Expr::Bool(_) | Expr::Not(_) | Expr::And(_) | Expr::Or(_) | Expr::Implies(_, _) => {
            VarSort::Bool
        }
        Expr::Cmp(_, _, _) | Expr::Eq(_, _) | Expr::Distinct(_, _) => VarSort::Bool,
        Expr::Var(_, sort) => *sort,
        Expr::Ite(_, then, _) => expr_sort(then),
        Expr::Int(_) | Expr::Add(_) | Expr::Sub(_) | Expr::Mul(_) => VarSort::Int,
    }
}

fn parse_expr(sexp: &Sexp, env: &BTreeMap<String, VarSort>) -> Result<Expr, CertificateError> {
    match sexp {
        Sexp::Atom(token) => {
            if token == "true" {
                return Ok(Expr::Bool(true));
            }
            if token == "false" {
                return Ok(Expr::Bool(false));
            }
            if token.starts_with('"') {
                return Err(CertificateError::Unsupported("string literal".into()));
            }
            if let Some(value) = BigInt::parse_bytes(token.as_bytes(), 10) {
                return Ok(Expr::Int(value));
            }
            if let Some(sort) = env.get(token) {
                return Ok(Expr::Var(token.clone(), *sort));
            }
            Err(CertificateError::Unsupported(format!(
                "unknown or unsupported symbol '{token}'"
            )))
        }
        Sexp::List(items) => {
            let Some(Sexp::Atom(head)) = items.first() else {
                return Err(CertificateError::Unsupported("empty application".into()));
            };
            let args = &items[1..];
            let parse = |i: usize| -> Result<Expr, CertificateError> {
                args.get(i)
                    .ok_or_else(|| {
                        CertificateError::Unsupported(format!("{head}: missing argument"))
                    })
                    .and_then(|arg| parse_expr(arg, env))
            };
            let ensure_bool = |e: Expr, what: &str| -> Result<Expr, CertificateError> {
                if expr_sort(&e) == VarSort::Bool {
                    Ok(e)
                } else {
                    Err(CertificateError::Unsupported(format!(
                        "{head}: {what} must be Bool"
                    )))
                }
            };
            let ensure_int = |e: Expr, what: &str| -> Result<Expr, CertificateError> {
                if expr_sort(&e) == VarSort::Int {
                    Ok(e)
                } else {
                    Err(CertificateError::Unsupported(format!(
                        "{head}: {what} must be Int"
                    )))
                }
            };
            match head.as_str() {
                "not" => {
                    if args.len() != 1 {
                        return Err(CertificateError::Unsupported("not: arity".into()));
                    }
                    Ok(Expr::Not(Box::new(ensure_bool(parse(0)?, "argument")?)))
                }
                "and" | "or" => {
                    let mut out = Vec::new();
                    for index in 0..args.len() {
                        out.push(ensure_bool(parse(index)?, "argument")?);
                    }
                    Ok(if head == "and" {
                        Expr::And(out)
                    } else {
                        Expr::Or(out)
                    })
                }
                "=>" => {
                    if args.len() < 2 {
                        return Err(CertificateError::Unsupported("=>: arity".into()));
                    }
                    let mut exprs = Vec::new();
                    for index in 0..args.len() {
                        exprs.push(ensure_bool(parse(index)?, "argument")?);
                    }
                    let mut result = exprs.pop().expect("at least two");
                    while let Some(left) = exprs.pop() {
                        result = Expr::Implies(Box::new(left), Box::new(result));
                    }
                    Ok(result)
                }
                "ite" => {
                    if args.len() != 3 {
                        return Err(CertificateError::Unsupported("ite: arity".into()));
                    }
                    let cond = ensure_bool(parse(0)?, "condition")?;
                    let then = parse(1)?;
                    let otherwise = parse(2)?;
                    if expr_sort(&then) != expr_sort(&otherwise) {
                        return Err(CertificateError::Unsupported("ite: branch sorts".into()));
                    }
                    Ok(Expr::Ite(
                        Box::new(cond),
                        Box::new(then),
                        Box::new(otherwise),
                    ))
                }
                "<=" | "<" | ">=" | ">" => {
                    if args.len() != 2 {
                        return Err(CertificateError::Unsupported("comparison arity".into()));
                    }
                    let op = match head.as_str() {
                        "<=" => CmpOp::Le,
                        "<" => CmpOp::Lt,
                        ">=" => CmpOp::Ge,
                        _ => CmpOp::Gt,
                    };
                    Ok(Expr::Cmp(
                        op,
                        Box::new(ensure_int(parse(0)?, "left")?),
                        Box::new(ensure_int(parse(1)?, "right")?),
                    ))
                }
                "=" => {
                    if args.len() != 2 {
                        return Err(CertificateError::Unsupported("=: arity".into()));
                    }
                    let left = parse(0)?;
                    let right = parse(1)?;
                    if expr_sort(&left) != expr_sort(&right) {
                        return Err(CertificateError::Unsupported("=: operand sorts".into()));
                    }
                    Ok(Expr::Eq(Box::new(left), Box::new(right)))
                }
                "distinct" => {
                    if args.len() != 2 {
                        return Err(CertificateError::Unsupported("distinct: arity".into()));
                    }
                    let left = parse(0)?;
                    let right = parse(1)?;
                    if expr_sort(&left) != expr_sort(&right) {
                        return Err(CertificateError::Unsupported(
                            "distinct: operand sorts".into(),
                        ));
                    }
                    Ok(Expr::Distinct(Box::new(left), Box::new(right)))
                }
                "+" | "-" | "*" => {
                    if args.is_empty() {
                        return Err(CertificateError::Unsupported("arithmetic arity".into()));
                    }
                    let mut exprs = Vec::new();
                    for index in 0..args.len() {
                        exprs.push(ensure_int(parse(index)?, "argument")?);
                    }
                    if head == "+" {
                        Ok(Expr::Add(exprs))
                    } else if head == "*" {
                        Ok(Expr::Mul(exprs))
                    } else {
                        Ok(Expr::Sub(exprs))
                    }
                }
                other => Err(CertificateError::Unsupported(format!("operator '{other}'"))),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Lowering to formulas with linear atoms

#[derive(Clone, Debug)]
enum Formula {
    Const(bool),
    BoolVar(String),
    Atom(Atom),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
}

struct Lowerer {
    definitions: Vec<Formula>,
    fresh: usize,
    used: BTreeSet<String>,
    ite_cache: BTreeMap<String, Lin>,
}

impl Lowerer {
    fn new(env: &BTreeMap<String, VarSort>) -> Self {
        Self {
            definitions: Vec::new(),
            fresh: 0,
            used: env.keys().cloned().collect(),
            ite_cache: BTreeMap::new(),
        }
    }
    fn fresh_var(&mut self) -> String {
        loop {
            self.fresh += 1;
            let name = format!("__cert_ite_{}", self.fresh);
            if self.used.insert(name.clone()) {
                return name;
            }
        }
    }
    fn eq_formula(left: Lin, right: Lin) -> Formula {
        let diff = left.sub(&right);
        let neg = diff.neg();
        Formula::And(vec![
            Formula::Atom(Atom::from_lin(diff, false)),
            Formula::Atom(Atom::from_lin(neg, false)),
        ])
    }
    fn linearize(&mut self, expr: &Expr) -> Result<Lin, CertificateError> {
        match expr {
            Expr::Int(value) => Ok(Lin::constant(value.clone())),
            Expr::Var(name, VarSort::Int) => Ok(Lin::variable(name.clone())),
            Expr::Add(items) => {
                let mut out = Lin::zero();
                for item in items {
                    out = out.add(&self.linearize(item)?);
                }
                Ok(out)
            }
            Expr::Sub(items) => {
                let mut iter = items.iter();
                let first = iter
                    .next()
                    .ok_or_else(|| CertificateError::Unsupported("-: empty".into()))?;
                let mut out = self.linearize(first)?;
                if items.len() == 1 {
                    return Ok(out.neg());
                }
                for item in iter {
                    out = out.sub(&self.linearize(item)?);
                }
                Ok(out)
            }
            Expr::Mul(items) => {
                let mut out = Lin::constant(BigInt::from(1));
                for item in items {
                    let factor = self.linearize(item)?;
                    if factor.is_constant() {
                        out = out.scale(&factor.constant);
                    } else if out.is_constant() {
                        out = factor.scale(&out.constant);
                    } else {
                        return Err(CertificateError::Unsupported(
                            "nonlinear multiplication".into(),
                        ));
                    }
                }
                Ok(out)
            }
            Expr::Ite(cond, then, otherwise) => {
                let key = format!("{expr:?}");
                if let Some(cached) = self.ite_cache.get(&key) {
                    return Ok(cached.clone());
                }
                let cond_formula = self.formula(cond)?;
                let then_lin = self.linearize(then)?;
                let otherwise_lin = self.linearize(otherwise)?;
                let name = self.fresh_var();
                let var = Lin::variable(name);
                let definition = Formula::Or(vec![
                    Formula::And(vec![
                        cond_formula.clone(),
                        Self::eq_formula(var.clone(), then_lin),
                    ]),
                    Formula::And(vec![
                        Formula::Not(Box::new(cond_formula)),
                        Self::eq_formula(var.clone(), otherwise_lin),
                    ]),
                ]);
                self.definitions.push(definition);
                self.ite_cache.insert(key, var.clone());
                Ok(var)
            }
            other => Err(CertificateError::Unsupported(format!(
                "nonlinear or non-Int term: {:?}",
                expr_sort(other)
            ))),
        }
    }
    fn formula(&mut self, expr: &Expr) -> Result<Formula, CertificateError> {
        match expr {
            Expr::Bool(value) => Ok(Formula::Const(*value)),
            Expr::Var(name, VarSort::Bool) => Ok(Formula::BoolVar(name.clone())),
            Expr::Not(inner) => Ok(Formula::Not(Box::new(self.formula(inner)?))),
            Expr::And(items) => {
                let mut out = Vec::new();
                for item in items {
                    out.push(self.formula(item)?);
                }
                Ok(Formula::And(out))
            }
            Expr::Or(items) => {
                let mut out = Vec::new();
                for item in items {
                    out.push(self.formula(item)?);
                }
                Ok(Formula::Or(out))
            }
            Expr::Implies(left, right) => {
                let left = self.formula(left)?;
                let right = self.formula(right)?;
                Ok(Formula::Or(vec![Formula::Not(Box::new(left)), right]))
            }
            Expr::Ite(cond, then, otherwise) => {
                let cond_formula = self.formula(cond)?;
                let then_formula = self.formula(then)?;
                let otherwise_formula = self.formula(otherwise)?;
                Ok(Formula::Or(vec![
                    Formula::And(vec![cond_formula.clone(), then_formula]),
                    Formula::And(vec![
                        Formula::Not(Box::new(cond_formula)),
                        otherwise_formula,
                    ]),
                ]))
            }
            Expr::Cmp(op, left, right) => {
                let left = self.linearize(left)?;
                let right = self.linearize(right)?;
                let diff = left.sub(&right);
                let atom = match op {
                    CmpOp::Le => Atom::from_lin(diff, false),
                    CmpOp::Lt => Atom::from_lin(diff, true),
                    CmpOp::Ge => Atom::from_lin(diff.neg(), false),
                    CmpOp::Gt => Atom::from_lin(diff.neg(), true),
                };
                Ok(Formula::Atom(atom))
            }
            Expr::Eq(left, right) => {
                if expr_sort(left) == VarSort::Int {
                    let l = self.linearize(left)?;
                    let r = self.linearize(right)?;
                    Ok(Self::eq_formula(l, r))
                } else {
                    let l = self.formula(left)?;
                    let r = self.formula(right)?;
                    Ok(Formula::And(vec![
                        Formula::Or(vec![Formula::Not(Box::new(l.clone())), r.clone()]),
                        Formula::Or(vec![Formula::Not(Box::new(r)), l]),
                    ]))
                }
            }
            Expr::Distinct(left, right) => {
                if expr_sort(left) == VarSort::Int {
                    let l = self.linearize(left)?;
                    let r = self.linearize(right)?;
                    let diff = l.sub(&r);
                    let neg = diff.neg();
                    Ok(Formula::Or(vec![
                        Formula::Atom(Atom::from_lin(diff, true)),
                        Formula::Atom(Atom::from_lin(neg, true)),
                    ]))
                } else {
                    let l = self.formula(left)?;
                    let r = self.formula(right)?;
                    Ok(Formula::Or(vec![
                        Formula::And(vec![l.clone(), Formula::Not(Box::new(r.clone()))]),
                        Formula::And(vec![Formula::Not(Box::new(l)), r]),
                    ]))
                }
            }
            Expr::Add(_)
            | Expr::Sub(_)
            | Expr::Mul(_)
            | Expr::Int(_)
            | Expr::Var(_, VarSort::Int) => Err(CertificateError::Unsupported(
                "arithmetic term in boolean position".into(),
            )),
        }
    }
}

fn lower_problem(problem: &Problem) -> Result<Formula, CertificateError> {
    let mut env = BTreeMap::new();
    for (name, sort) in &problem.variables {
        if env.insert(name.clone(), *sort).is_some() {
            return Err(CertificateError::Unsupported(format!(
                "duplicate variable '{name}'"
            )));
        }
    }
    let parse_bool = |text: &str| -> Result<Expr, CertificateError> {
        let sexp = parse_sexp(text)?;
        let expr = parse_expr(&sexp, &env)?;
        if expr_sort(&expr) != VarSort::Bool {
            return Err(CertificateError::Unsupported(
                "expected a Bool formula".into(),
            ));
        }
        Ok(expr)
    };
    let parsing = || -> Result<Formula, CertificateError> {
        let assumptions: Vec<Expr> = problem
            .assumptions
            .iter()
            .map(|text| parse_bool(text))
            .collect::<Result<_, _>>()?;
        let goal = parse_bool(&problem.goal)?;
        let mut lowerer = Lowerer::new(&env);
        let mut conjuncts = Vec::new();
        for assumption in &assumptions {
            let formula = lowerer.formula(assumption)?;
            conjuncts.push(formula);
        }
        let goal_formula = lowerer.formula(&goal)?;
        conjuncts.push(Formula::Not(Box::new(goal_formula)));
        let all = if conjuncts.len() == 1 {
            conjuncts.pop().unwrap()
        } else {
            Formula::And(conjuncts)
        };
        if lowerer.definitions.is_empty() {
            Ok(all)
        } else {
            let mut items = lowerer.definitions;
            items.push(all);
            Ok(Formula::And(items))
        }
    };
    let formula = parsing()?;
    // Ensure boolean variables are not silently rejected later: Lowerer only
    // treats Var(Bool) in boolean position, which is handled during lowering.
    Ok(formula)
}

// ---------------------------------------------------------------------------
// Tseitin CNF

enum Enc {
    Const(bool),
    Lit(i32),
}

struct Cnf {
    clauses: Vec<Vec<i32>>,
    bool_vars: BTreeMap<String, i32>,
    atom_vars: BTreeMap<Atom, i32>,
    atoms: BTreeMap<i32, Atom>,
    next_var: i32,
}

impl Cnf {
    fn new() -> Self {
        Self {
            clauses: Vec::new(),
            bool_vars: BTreeMap::new(),
            atom_vars: BTreeMap::new(),
            atoms: BTreeMap::new(),
            next_var: 0,
        }
    }
    fn fresh(&mut self) -> i32 {
        self.next_var += 1;
        self.next_var
    }
    fn bool_lit(&mut self, name: &str) -> i32 {
        if let Some(var) = self.bool_vars.get(name) {
            return *var;
        }
        let var = self.fresh();
        self.bool_vars.insert(name.to_string(), var);
        var
    }
    fn atom_lit(&mut self, atom: &Atom) -> i32 {
        if let Some(var) = self.atom_vars.get(atom) {
            return *var;
        }
        let var = self.fresh();
        self.atom_vars.insert(atom.clone(), var);
        self.atoms.insert(var, atom.clone());
        var
    }
    fn encode(&mut self, formula: &Formula) -> Result<Enc, CertificateError> {
        match formula {
            Formula::Const(value) => Ok(Enc::Const(*value)),
            Formula::BoolVar(name) => Ok(Enc::Lit(self.bool_lit(name))),
            Formula::Atom(atom) => Ok(Enc::Lit(self.atom_lit(atom))),
            Formula::Not(inner) => Ok(match self.encode(inner)? {
                Enc::Const(value) => Enc::Const(!value),
                Enc::Lit(lit) => Enc::Lit(-lit),
            }),
            Formula::And(items) => self.encode_nary(items, true),
            Formula::Or(items) => self.encode_nary(items, false),
        }
    }
    fn encode_nary(&mut self, items: &[Formula], is_and: bool) -> Result<Enc, CertificateError> {
        let mut lits = Vec::new();
        for item in items {
            match self.encode(item)? {
                Enc::Const(value) => {
                    if is_and {
                        if !value {
                            return Ok(Enc::Const(false));
                        }
                    } else if value {
                        return Ok(Enc::Const(true));
                    }
                }
                Enc::Lit(lit) => lits.push(lit),
            }
        }
        if lits.is_empty() {
            return Ok(Enc::Const(is_and));
        }
        if lits.len() == 1 {
            return Ok(Enc::Lit(lits[0]));
        }
        let var = self.fresh();
        if is_and {
            for lit in &lits {
                self.clauses.push(vec![-var, *lit]);
            }
            let mut clause = vec![var];
            for lit in &lits {
                clause.push(-lit);
            }
            self.clauses.push(clause);
        } else {
            for lit in &lits {
                self.clauses.push(vec![var, -lit]);
            }
            let mut clause = vec![-var];
            clause.extend(lits.iter().copied());
            self.clauses.push(clause);
        }
        Ok(Enc::Lit(var))
    }
    fn build(formula: &Formula) -> Result<Self, CertificateError> {
        let mut cnf = Self::new();
        match cnf.encode(formula)? {
            Enc::Const(false) => cnf.clauses.push(Vec::new()),
            Enc::Const(true) => {}
            Enc::Lit(lit) => cnf.clauses.push(vec![lit]),
        }
        Ok(cnf)
    }
}

fn build_cnf(problem: &Problem) -> Result<Cnf, CertificateError> {
    let formula = lower_problem(problem)?;
    Cnf::build(&formula)
}

// ---------------------------------------------------------------------------
// Exact rational linear constraints and Farkas verification

#[derive(Clone, Debug)]
struct Constraint {
    coeffs: BTreeMap<String, Rational>,
    constant: Rational,
    strict: bool,
}

impl Constraint {
    fn negated(atom: &Atom) -> Self {
        negate_constraint(atom)
    }
}

fn verify_farkas(clause: &[ClauseLiteral], farkas: &[Rational]) -> Result<(), CertificateError> {
    if clause.is_empty() {
        return Err(CertificateError::Invalid("empty theory lemma".into()));
    }
    if clause.len() != farkas.len() {
        return Err(CertificateError::Invalid(
            "Farkas coefficient count does not match clause".into(),
        ));
    }
    for coeff in farkas {
        if !coeff.sign_ok() || coeff.is_negative() {
            return Err(CertificateError::Invalid(
                "Farkas coefficient is negative or not canonical".into(),
            ));
        }
    }
    let mut combined: BTreeMap<String, Rational> = BTreeMap::new();
    let mut constant = Rational::zero();
    let mut used_strict = false;
    for (literal, coeff) in clause.iter().zip(farkas.iter()) {
        // A lemma contains literals L_i; its negation assumes ¬L_i.  Each
        // negated literal is an arithmetic constraint.
        let constraint = if literal.positive {
            Constraint::negated(&literal.atom)
        } else {
            literal.atom.to_rational_constraint()
        };
        if coeff.is_zero() {
            continue;
        }
        if constraint.strict {
            used_strict = true;
        }
        for (name, value) in &constraint.coeffs {
            let entry = combined.entry(name.clone()).or_insert_with(Rational::zero);
            *entry = entry.add(&value.mul(coeff));
            if entry.is_zero() {
                combined.remove(name);
            }
        }
        constant = constant.add(&constraint.constant.mul(coeff));
    }
    if combined.values().any(|value| !value.is_zero()) {
        return Err(CertificateError::Invalid(
            "Farkas combination does not cancel variables".into(),
        ));
    }
    let contradiction = constant.cmp_zero() == std::cmp::Ordering::Greater
        || (used_strict && constant.cmp_zero() == std::cmp::Ordering::Equal);
    if !contradiction {
        return Err(CertificateError::Invalid(
            "Farkas combination is not contradictory".into(),
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Independent propositional checker

struct PropBudget {
    remaining: usize,
}

fn lit_value(lit: i32, assignment: &[Option<bool>]) -> Option<bool> {
    let var = lit.unsigned_abs() as usize;
    let value = assignment.get(var).copied().flatten()?;
    Some(if lit > 0 { value } else { !value })
}

fn dpll_search(
    clauses: &[Vec<i32>],
    assignment: &mut Vec<Option<bool>>,
    budget: &mut PropBudget,
) -> Result<bool, CertificateError> {
    if budget.remaining == 0 {
        return Err(CertificateError::Invalid(
            "propositional check budget exhausted".into(),
        ));
    }
    budget.remaining -= 1;
    let mut progress = true;
    while progress {
        progress = false;
        for clause in clauses {
            let mut satisfied = false;
            let mut unassigned: Option<i32> = None;
            let mut unassigned_count = 0usize;
            for &lit in clause {
                match lit_value(lit, assignment) {
                    Some(true) => {
                        satisfied = true;
                        break;
                    }
                    Some(false) => {}
                    None => {
                        unassigned = Some(lit);
                        unassigned_count += 1;
                    }
                }
            }
            if satisfied {
                continue;
            }
            if unassigned_count == 0 {
                return Ok(false);
            }
            if unassigned_count == 1 {
                let lit = unassigned.expect("one unassigned literal");
                let var = lit.unsigned_abs() as usize;
                if var >= assignment.len() {
                    assignment.resize(var + 1, None);
                }
                assignment[var] = Some(lit > 0);
                progress = true;
                break;
            }
        }
    }
    let mut open_clause: Option<&Vec<i32>> = None;
    for clause in clauses {
        let mut satisfied = false;
        for &lit in clause {
            if lit_value(lit, assignment) == Some(true) {
                satisfied = true;
                break;
            }
        }
        if !satisfied {
            open_clause = Some(clause);
            break;
        }
    }
    let Some(clause) = open_clause else {
        for slot in assignment.iter_mut() {
            if slot.is_none() {
                *slot = Some(false);
            }
        }
        return Ok(true);
    };
    let Some(&lit) = clause
        .iter()
        .find(|&&lit| lit_value(lit, assignment).is_none())
    else {
        return Ok(false);
    };
    let var = lit.unsigned_abs() as usize;
    if var >= assignment.len() {
        assignment.resize(var + 1, None);
    }
    for value in [true, false] {
        let mut next = assignment.clone();
        next[var] = Some(value);
        if dpll_search(clauses, &mut next, budget)? {
            *assignment = next;
            return Ok(true);
        }
    }
    Ok(false)
}

fn propositional_unsat(clauses: &[Vec<i32>], vars: i32) -> Result<bool, CertificateError> {
    if clauses.iter().any(|clause| clause.is_empty()) {
        return Ok(true);
    }
    let mut assignment = vec![None; (vars.max(0) as usize) + 1];
    let mut budget = PropBudget { remaining: 400_000 };
    Ok(!dpll_search(clauses, &mut assignment, &mut budget)?)
}

// ---------------------------------------------------------------------------
// Public checker

pub fn verify(problem: &Problem, certificate: &Certificate) -> Result<(), CertificateError> {
    let cnf = build_cnf(problem)?;
    let mut clauses = cnf.clauses.clone();
    for lemma in &certificate.lemmas {
        verify_farkas(&lemma.clause, &lemma.farkas)?;
        let mut clause = Vec::with_capacity(lemma.clause.len());
        for literal in &lemma.clause {
            let Some(&var) = cnf.atom_vars.get(&literal.atom) else {
                return Err(CertificateError::Invalid(
                    "theory lemma mentions an atom absent from the obligation".into(),
                ));
            };
            clause.push(if literal.positive { var } else { -var });
        }
        clauses.push(clause);
    }
    if !propositional_unsat(&clauses, cnf.next_var)? {
        return Err(CertificateError::Invalid(
            "lemmas do not make the obligation propositionally unsatisfiable".into(),
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Proof-producing DPLL(T) for quantifier-free linear arithmetic

#[derive(Clone, Debug)]
struct RatLin {
    coeffs: BTreeMap<String, Rational>,
    constant: Rational,
    strict: bool,
    origins: Vec<Rational>,
}

fn rat_lin_from_constraint(
    constraint: Constraint,
    origin_index: usize,
    origin_len: usize,
) -> RatLin {
    let mut origins = vec![Rational::zero(); origin_len];
    origins[origin_index] = Rational::one();
    RatLin {
        coeffs: constraint.coeffs,
        constant: constraint.constant,
        strict: constraint.strict,
        origins,
    }
}

fn rat_lin_combine(left: &RatLin, lm: &Rational, right: &RatLin, rm: &Rational) -> RatLin {
    let mut coeffs = BTreeMap::new();
    for (name, value) in &left.coeffs {
        let entry = coeffs.entry(name.clone()).or_insert_with(Rational::zero);
        *entry = entry.add(&value.mul(lm));
    }
    for (name, value) in &right.coeffs {
        let entry = coeffs.entry(name.clone()).or_insert_with(Rational::zero);
        *entry = entry.add(&value.mul(rm));
    }
    coeffs.retain(|_, value| !value.is_zero());
    let mut origins = Vec::with_capacity(origin_len(&left.origins, &right.origins));
    for (a, b) in left.origins.iter().zip(right.origins.iter()) {
        origins.push(a.mul(lm).add(&b.mul(rm)));
    }
    RatLin {
        coeffs,
        constant: left.constant.mul(lm).add(&right.constant.mul(rm)),
        strict: left.strict || right.strict,
        origins,
    }
}

fn origin_len(a: &[Rational], b: &[Rational]) -> usize {
    a.len().max(b.len())
}

const FM_LIMIT: usize = 4000;

/// Fourier-Motzkin elimination over the rationals.  Returns Farkas
/// coefficients for the original constraints when the conjunction is
/// inconsistent.
fn fourier_motzkin(mut constraints: Vec<RatLin>) -> Option<Vec<Rational>> {
    let mut variables = BTreeSet::new();
    for c in &constraints {
        for name in c.coeffs.keys() {
            variables.insert(name.clone());
        }
    }
    for var in variables {
        if constraints.len() > FM_LIMIT {
            return None;
        }
        let mut positive = Vec::new();
        let mut negative = Vec::new();
        let mut zero = Vec::new();
        for c in constraints.drain(..) {
            match c.coeffs.get(&var) {
                Some(v) if v.is_positive() => positive.push(c),
                Some(_) => negative.push(c),
                None => zero.push(c),
            }
        }
        let mut next = zero;
        for p in &positive {
            let p_coeff = p
                .coeffs
                .get(&var)
                .cloned()
                .expect("positive bound has variable");
            for n in &negative {
                let n_coeff = n
                    .coeffs
                    .get(&var)
                    .cloned()
                    .expect("negative bound has variable");
                let pm = n_coeff.neg();
                let nm = p_coeff.clone();
                next.push(rat_lin_combine(p, &pm, n, &nm));
                if next.len() > FM_LIMIT {
                    return None;
                }
            }
        }
        constraints = next;
        if constraints.is_empty() {
            return None;
        }
    }
    for c in constraints {
        if !c.coeffs.is_empty() {
            return None;
        }
        let contradiction = c.constant.cmp_zero() == std::cmp::Ordering::Greater
            || (c.strict && c.constant.cmp_zero() == std::cmp::Ordering::Equal);
        if contradiction {
            return Some(c.origins);
        }
    }
    None
}

fn model_unsat_lemma(
    cnf: &Cnf,
    model: &[Option<bool>],
) -> Result<Option<TheoryLemma>, CertificateError> {
    let mut atom_list: Vec<(i32, &Atom, bool)> = Vec::new();
    for (&var, atom) in &cnf.atoms {
        let value = model.get(var as usize).copied().flatten().unwrap_or(false);
        atom_list.push((var, atom, value));
    }
    let origin_len = atom_list.len();
    let mut constraints = Vec::with_capacity(origin_len);
    for (index, (_, atom, value)) in atom_list.iter().enumerate() {
        let constraint = if *value {
            atom.to_rational_constraint()
        } else {
            negate_constraint(atom)
        };
        constraints.push(rat_lin_from_constraint(constraint, index, origin_len));
    }
    let Some(origins) = fourier_motzkin(constraints) else {
        return Ok(None);
    };
    let mut clause = Vec::new();
    let mut farkas = Vec::new();
    for (index, coeff) in origins.into_iter().enumerate() {
        if coeff.is_zero() {
            continue;
        }
        let (_, atom, value) = &atom_list[index];
        clause.push(ClauseLiteral {
            atom: (*atom).clone(),
            positive: !*value,
        });
        farkas.push(coeff);
    }
    Ok(Some(TheoryLemma { clause, farkas }))
}

fn dpll_model(
    clauses: &[Vec<i32>],
    vars: i32,
) -> Result<Option<Vec<Option<bool>>>, CertificateError> {
    if clauses.iter().any(|clause| clause.is_empty()) {
        return Ok(None);
    }
    let mut assignment = vec![None; (vars.max(0) as usize) + 1];
    let mut budget = PropBudget { remaining: 400_000 };
    if dpll_search(clauses, &mut assignment, &mut budget)? {
        Ok(Some(assignment))
    } else {
        Ok(None)
    }
}

/// Produce a certificate for the obligation, or explain why the fragment
/// cannot be certified.
pub fn prove(problem: &Problem) -> Result<Certificate, CertificateError> {
    let cnf = build_cnf(problem)?;
    let mut clauses = cnf.clauses.clone();
    let mut certificate = Certificate::default();
    for _round in 0..256 {
        let Some(model) = dpll_model(&clauses, cnf.next_var)? else {
            verify(problem, &certificate)?;
            return Ok(certificate);
        };
        let Some(lemma) = model_unsat_lemma(&cnf, &model)? else {
            return Err(CertificateError::NotProved(
                "obligation is satisfiable in linear rational arithmetic".into(),
            ));
        };
        verify_farkas(&lemma.clause, &lemma.farkas)?;
        let mut clause = Vec::with_capacity(lemma.clause.len());
        for literal in &lemma.clause {
            let var = cnf
                .atom_vars
                .get(&literal.atom)
                .ok_or_else(|| CertificateError::Invalid("internal atom missing".into()))?;
            clause.push(if literal.positive { *var } else { -*var });
        }
        if certificate.lemmas.len() >= 512 {
            return Err(CertificateError::NotProved(
                "certificate lemma budget exhausted".into(),
            ));
        }
        certificate.lemmas.push(lemma);
        clauses.push(clause);
    }
    Err(CertificateError::NotProved(
        "certificate search did not converge".into(),
    ))
}

/// Produce and independently verify a certificate.
pub fn prove_and_verify(problem: &Problem) -> Result<Certificate, CertificateError> {
    let certificate = prove(problem)?;
    verify(problem, &certificate)?;
    Ok(certificate)
}
