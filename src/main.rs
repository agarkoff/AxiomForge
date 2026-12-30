use num_bigint::BigInt as N;
use std::collections::{BTreeMap as Map, BTreeSet};
mod outcome;
use outcome::{Diagnostic, Kind};
type R<T> = Result<T, Diagnostic>;
type Env = Map<String, N>;
mod budget;
mod modules;
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ty {
    Bool,
    Int(Option<N>, Option<N>),
    Text,
    Array(Box<Ty>),
    Slice(Box<Ty>),
    Record(String),
    Enum(String),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    List(Box<Ty>),
    Map(Box<Ty>, Box<Ty>),
}
impl Ty {
    fn boolean(&self) -> bool {
        matches!(self, Self::Bool)
    }
    fn array(&self) -> bool {
        matches!(self, Self::Array(_))
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct E(String, Vec<E>);
fn e(s: &str, v: Vec<E>) -> E {
    E(s.into(), v)
}
fn leaf(s: &str) -> E {
    e(s, vec![])
}
fn bin(s: &str, a: E, b: E) -> E {
    e(s, vec![a, b])
}
fn both(a: E, b: E) -> E {
    bin("and", a, b)
}
impl std::fmt::Display for E {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let a = &self.1;
        match self.0.as_str() {
            s if a.is_empty()
                && !s.starts_with('@')
                && !s.starts_with("record_new:")
                && !s.starts_with("enum_new:") =>
            {
                write!(f, "{s}")
            }
            "if" => write!(f, "(if {} then {} else {})", a[0], a[1], a[2]),
            "index" => write!(f, "({}[{}])", a[0], a[1]),
            "forall_b" => write!(f, "(forall {} in {}..{} :: {})", a[0], a[1], a[2], a[3]),
            "exists_b" => write!(f, "(exists {} in {}..{} :: {})", a[0], a[1], a[2], a[3]),
            "forall_u" => write!(f, "(forall {}: Integer :: {})", a[0], a[1]),
            "exists_u" => write!(f, "(exists {}: Integer :: {})", a[0], a[1]),
            "field" => write!(f, "({}.{})", a[0], a[1]),
            "text_lit" => write!(f, "{:?}", a[0].0),
            "option_none" => write!(f, "None"),
            "some" => write!(f, "Some({})", a[0]),
            "ok" => write!(f, "Ok({})", a[0]),
            "err" => write!(f, "Err({})", a[0]),
            "record_update" => {
                let base = &a[0];
                let fields = a[1..]
                    .chunks(2)
                    .map(|pair| format!("{}: {}", pair[0], pair[1]))
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(f, "({base} {{ {fields} }})")
            }
            s if s.starts_with("record_new:") => {
                let name = &s["record_new:".len()..];
                let fields = a
                    .chunks(2)
                    .map(|pair| format!("{}: {}", pair[0], pair[1]))
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(f, "{name} {{ {fields} }}")
            }
            s if s.starts_with("enum_new:") => {
                let mut parts = s["enum_new:".len()..].splitn(2, ':');
                let name = parts.next().unwrap_or("");
                let variant = parts.next().unwrap_or("");
                if a.is_empty() {
                    write!(f, "{name}::{variant}")
                } else {
                    write!(
                        f,
                        "{name}::{variant}({})",
                        a.iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
            }
            s if s.starts_with("@typed:") => write!(f, "{}", a[0]),
            "match" => {
                write!(f, "(match {} {{", a[0])?;
                for arm in &a[1..] {
                    let rest = arm.0.strip_prefix("arm:").unwrap_or("");
                    let mut parts = rest.splitn(2, ':');
                    let variant = parts.next().unwrap_or("");
                    let pats = parts.next().unwrap_or("");
                    let pats = if pats.is_empty() {
                        String::new()
                    } else {
                        format!("({pats})")
                    };
                    write!(f, " {variant}{pats} => {},", arm.1[0])?;
                }
                write!(f, " }})")
            }
            "arm:__never__" => unreachable!(),
            s if s.starts_with('@') => write!(
                f,
                "{}({})",
                &s[1..],
                a.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            "neg" => write!(f, "(-{})", a[0]),
            "not" => write!(f, "(not {})", a[0]),
            s if a.is_empty() => write!(f, "{s}"),
            s => write!(f, "({} {s} {})", a[0], a[1]),
        }
    }
}
#[derive(Clone, Debug)]
struct Fun {
    name: String,
    args: Vec<(String, Ty)>,
    out: Ty,
    p: E,
    q: E,
    decreases: Option<E>,
    body: Option<E>,
    entry: bool,
}
#[derive(Clone, Debug)]
enum Stmt {
    Let {
        name: String,
        ty: Ty,
        init: E,
        mutable: bool,
    },
    Assign {
        name: String,
        value: E,
    },
    IndexAssign {
        array: String,
        index: E,
        value: E,
    },
    If {
        cond: E,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    While {
        cond: E,
        invariants: Vec<E>,
        decreases: Vec<E>,
        body: Vec<Stmt>,
    },
    Assert(E),
    Return(Option<E>),
    Block(Vec<Stmt>),
    Break,
    Continue,
    Call {
        proc: String,
        args: Vec<E>,
        mode: CallMode,
    },
}
#[derive(Clone, Debug)]
enum CallMode {
    Discard,
    Bind { name: String, ty: Ty, mutable: bool },
    Assign { name: String },
}
#[derive(Clone, Debug)]
struct Proc {
    name: String,
    args: Vec<(String, Ty)>,
    out: Option<Ty>,
    p: E,
    q: E,
    decreases: Option<E>,
    reads: Vec<String>,
    modifies: Vec<String>,
    effects: Vec<String>,
    body: Vec<Stmt>,
    entry: bool,
    external: bool,
}
#[derive(Clone, Debug, Default)]
struct Module {
    funs: Vec<Fun>,
    procs: Vec<Proc>,
    records: Vec<RecordDecl>,
    enums: Vec<EnumDecl>,
    imports: Vec<ImportDecl>,
    consts: Vec<ConstDecl>,
    aliases: Vec<(String, Ty)>,
}
#[derive(Clone, Debug)]
struct ImportDecl {
    name: String,
    alias: String,
}
#[derive(Clone, Debug)]
struct ConstDecl {
    name: String,
    ty: Ty,
    expr: E,
}
#[derive(Clone, Debug)]
struct RecordDecl {
    name: String,
    fields: Vec<(String, Ty)>,
    invariants: Vec<E>,
}
#[derive(Clone, Debug)]
struct EnumDecl {
    name: String,
    variants: Vec<(String, Vec<Ty>)>,
}

fn builtin_json_enum() -> EnumDecl {
    let json = Ty::Enum("Json".into());
    EnumDecl {
        name: "Json".into(),
        variants: vec![
            ("Null".into(), vec![]),
            ("Bool".into(), vec![Ty::Bool]),
            ("Int".into(), vec![Ty::Int(None, None)]),
            ("Text".into(), vec![Ty::Text]),
            ("Array".into(), vec![Ty::List(Box::new(json.clone()))]),
            (
                "Object".into(),
                vec![Ty::Map(Box::new(Ty::Text), Box::new(json))],
            ),
        ],
    }
}

fn builtin_records() -> Vec<RecordDecl> {
    vec![
        RecordDecl {
            name: "HttpRequest".into(),
            fields: vec![
                ("method".into(), Ty::Text),
                ("path".into(), Ty::Text),
                ("query".into(), Ty::Text),
                (
                    "headers".into(),
                    Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text)),
                ),
                ("body".into(), Ty::Text),
            ],
            invariants: vec![e(
                "and",
                vec![
                    bin(">", e("@length", vec![leaf("method")]), leaf("0")),
                    bin(">", e("@length", vec![leaf("path")]), leaf("0")),
                ],
            )],
        },
        RecordDecl {
            name: "HttpResponse".into(),
            fields: vec![
                ("status".into(), Ty::Int(None, None)),
                (
                    "headers".into(),
                    Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text)),
                ),
                ("body".into(), Ty::Text),
            ],
            invariants: vec![e(
                "and",
                vec![
                    bin(">=", leaf("status"), leaf("100")),
                    bin("<=", leaf("status"), leaf("599")),
                ],
            )],
        },
    ]
}

fn builtin_records_map() -> Map<String, RecordDecl> {
    builtin_records()
        .into_iter()
        .map(|r| (r.name.clone(), r))
        .collect()
}

fn builtin_enums_map(module: &Module) -> Map<String, EnumDecl> {
    let mut map: Map<String, EnumDecl> = module
        .enums
        .iter()
        .map(|e| (e.name.clone(), e.clone()))
        .collect();
    map.entry("Json".into()).or_insert_with(builtin_json_enum);
    map
}

fn all_records_map(module: &Module) -> Map<String, RecordDecl> {
    let mut map = builtin_records_map();
    for rec in &module.records {
        map.insert(rec.name.clone(), rec.clone());
    }
    map
}

fn find_enum_decl(module: &Module, name: &str) -> Option<EnumDecl> {
    module
        .enums
        .iter()
        .find(|e| e.name == name)
        .cloned()
        .or_else(|| (name == "Json").then(builtin_json_enum))
}

fn find_record_decl(module: &Module, name: &str) -> Option<RecordDecl> {
    module
        .records
        .iter()
        .find(|r| r.name == name)
        .cloned()
        .or_else(|| builtin_records().into_iter().find(|r| r.name == name))
}
struct Parser {
    t: Vec<String>,
    i: usize,
    types: Map<String, Ty>,
    aliases: BTreeSet<String>,
    nesting: usize,
}
impl Parser {
    fn peek(&self) -> &str {
        self.t.get(self.i).map(String::as_str).unwrap_or("")
    }
    fn pop(&mut self) -> R<String> {
        let s = self.peek().to_owned();
        if s.is_empty() {
            return Err("unexpected EOF".into());
        }
        self.i += 1;
        Ok(s)
    }
    fn take(&mut self, s: &str) -> bool {
        if self.peek() == s {
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn need(&mut self, s: &str) -> R<()> {
        if self.take(s) {
            Ok(())
        } else {
            Err(format!("expected {s}, got {}", self.peek()).into())
        }
    }
    fn name(&mut self) -> R<String> {
        let s = self.pop()?;
        if !ident(&s)
            || "fn proc type entry extern Array Integer Bool Text String Slice Option Result true false if then else not and or in result require requires ensure ensures var let while invariant decreases assert return reads modifies effects forall exists old length call break continue record enum match import as const"
                .split_whitespace()
                .any(|w| w == s)
        {
            return Err(format!("invalid name {s}").into());
        }
        Ok(s)
    }
    fn variant_name(&mut self) -> R<String> {
        let s = self.pop()?;
        if !ident(&s)
            || matches!(
                s.as_str(),
                "true"
                    | "false"
                    | "if"
                    | "then"
                    | "else"
                    | "match"
                    | "let"
                    | "var"
                    | "while"
                    | "return"
                    | "call"
                    | "in"
                    | "and"
                    | "or"
                    | "not"
                    | "fn"
                    | "proc"
                    | "record"
                    | "enum"
                    | "type"
            )
        {
            return Err(format!("invalid variant name {s}").into());
        }
        Ok(s)
    }
    fn qualified_name(&mut self) -> R<String> {
        let first = self.name()?;
        if self.aliases.contains(&first) && self.take(".") {
            let second = self.name()?;
            Ok(format!("{first}.{second}"))
        } else {
            Ok(first)
        }
    }
    fn bound(&mut self) -> R<N> {
        let neg = self.take("-");
        let n: N = self.pop()?.parse().map_err(|_| "integer expected")?;
        budget::integer(&n)?;
        Ok(if neg { -n } else { n })
    }
    fn ty(&mut self) -> R<Ty> {
        let s = self.pop()?;
        if ident(&s) && self.take(".") {
            let name = self.name()?;
            return Ok(Ty::Record(format!("{s}.{name}")));
        }
        match s.as_str() {
            "Bool" => Ok(Ty::Bool),
            "Integer" if self.take("[") => {
                let l = if self.peek() == ".." {
                    None
                } else {
                    Some(self.bound()?)
                };
                self.need("..")?;
                let h = if self.peek() == "]" {
                    None
                } else {
                    Some(self.bound()?)
                };
                self.need("]")?;
                if l.is_none() && h.is_none() || matches!((&l,&h),(Some(a),Some(b)) if a>b) {
                    return Err("invalid range".into());
                }
                Ok(Ty::Int(l, h))
            }
            "Integer" => Ok(Ty::Int(None, None)),
            "Text" | "String" => Ok(Ty::Text),
            "Array" => {
                self.need("<")?;
                let inner = self.ty()?;
                self.need(">")?;
                if matches!(inner, Ty::Slice(_)) {
                    return Err("array element cannot be a Slice".into());
                }
                Ok(Ty::Array(Box::new(inner)))
            }
            "Slice" => {
                self.need("<")?;
                let inner = self.ty()?;
                self.need(">")?;
                if matches!(inner, Ty::Slice(_)) {
                    return Err("slice element cannot be a Slice".into());
                }
                Ok(Ty::Slice(Box::new(inner)))
            }
            "Option" => {
                self.need("<")?;
                let inner = self.ty()?;
                self.need(">")?;
                Ok(Ty::Option(Box::new(inner)))
            }
            "Result" => {
                self.need("<")?;
                let ok = self.ty()?;
                self.need(",")?;
                let err = self.ty()?;
                self.need(">")?;
                Ok(Ty::Result(Box::new(ok), Box::new(err)))
            }
            "List" => {
                self.need("<")?;
                let inner = self.ty()?;
                self.need(">")?;
                Ok(Ty::List(Box::new(inner)))
            }
            "Map" => {
                self.need("<")?;
                let key = self.ty()?;
                self.need(",")?;
                let value = self.ty()?;
                self.need(">")?;
                if !matches!(key, Ty::Bool | Ty::Int(..) | Ty::Text) {
                    return Err("Map key must be Bool, Integer or Text".into());
                }
                Ok(Ty::Map(Box::new(key), Box::new(value)))
            }
            _ => self
                .types
                .get(&s)
                .cloned()
                .ok_or_else(|| Diagnostic::from(format!("unknown type {s}"))),
        }
    }
    fn expr(&mut self, min: u8) -> R<E> {
        self.nesting += 1;
        budget::depth(self.nesting)?;
        budget::tick()?;
        let result = self.expr_inner(min);
        self.nesting -= 1;
        if let Ok(x) = &result {
            budget::charge(x)?
        }
        result
    }
    fn parse_quantifier(&mut self, s: &str) -> R<E> {
        let var = self.name()?;
        if self.take("in") {
            let lo = self.expr(0)?;
            self.need("..")?;
            let hi = self.expr(0)?;
            self.need("::")?;
            let body = self.expr(0)?;
            Ok(e(
                if s == "forall" {
                    "forall_b"
                } else {
                    "exists_b"
                },
                vec![leaf(&var), lo, hi, body],
            ))
        } else {
            self.need(":")?;
            let ty = self.ty()?;
            if !matches!(ty, Ty::Int(None, None)) {
                return Err("unbounded quantifier variable must be Integer".into());
            }
            self.need("::")?;
            let body = self.expr(0)?;
            Ok(e(
                if s == "forall" {
                    "forall_u"
                } else {
                    "exists_u"
                },
                vec![leaf(&var), body],
            ))
        }
    }
    fn record_literal_ahead(&self) -> bool {
        if self.peek() != "{" {
            return false;
        }
        let next = self.t.get(self.i + 1).map(String::as_str).unwrap_or("");
        self.t.get(self.i + 2).map(String::as_str) == Some(":") || next == "}"
    }
    fn record_update_ahead(&self) -> bool {
        if self.peek() != "{" {
            return false;
        }
        let next = self.t.get(self.i + 1).map(String::as_str).unwrap_or("");
        ident(next) && self.t.get(self.i + 2).map(String::as_str) == Some(":")
    }
    fn is_record_type(&self, name: &str) -> bool {
        matches!(self.types.get(name), Some(Ty::Record(_)))
    }
    fn parse_record_update(&mut self, base: E) -> R<E> {
        self.need("{")?;
        let mut args = vec![base];
        if !self.take("}") {
            loop {
                let field = self.name()?;
                self.need(":")?;
                let value = self.expr(0)?;
                args.push(leaf(&field));
                args.push(value);
                if self.take("}") {
                    break;
                }
                self.need(",")?;
                if self.take("}") {
                    break;
                }
            }
        }
        Ok(e("record_update", args))
    }
    fn parse_expr_list(&mut self) -> R<Vec<E>> {
        self.need("(")?;
        let mut args = vec![];
        if !self.take(")") {
            loop {
                args.push(self.expr(0)?);
                if self.take(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok(args)
    }
    fn parse_match_expr(&mut self) -> R<E> {
        let scrutinee = self.expr(0)?;
        self.need("{")?;
        let mut arms = vec![scrutinee];
        loop {
            if self.take("}") {
                break;
            }
            let variant = self.variant_name()?;
            let mut pats = vec![];
            if self.take("(") && !self.take(")") {
                loop {
                    pats.push(self.name()?);
                    if self.take(")") {
                        break;
                    }
                    self.need(",")?;
                }
            }
            self.need("=>")?;
            let body = self.expr(0)?;
            arms.push(e(&format!("arm:{variant}:{}", pats.join(",")), vec![body]));
            if self.take("}") {
                break;
            }
            self.need(",")?;
        }
        Ok(e("match", arms))
    }
    fn parse_enum_new(&mut self, name: &str) -> R<E> {
        self.pop()?;
        let variant = self.variant_name()?;
        let args = if self.peek() == "(" {
            self.parse_expr_list()?
        } else {
            vec![]
        };
        Ok(e(&format!("enum_new:{name}:{variant}"), args))
    }
    fn parse_record_new(&mut self, name: &str) -> R<E> {
        self.need("{")?;
        let mut args = vec![];
        if !self.take("}") {
            loop {
                let field = self.name()?;
                self.need(":")?;
                let value = self.expr(0)?;
                args.push(leaf(&field));
                args.push(value);
                if self.take("}") {
                    break;
                }
                self.need(",")?;
                if self.take("}") {
                    break;
                }
            }
        }
        Ok(e(&format!("record_new:{name}"), args))
    }
    fn parse_call_expr(&mut self, name: &str) -> R<E> {
        let mut a = vec![];
        if !self.take(")") {
            loop {
                a.push(self.expr(0)?);
                if self.take(")") {
                    break;
                }
                self.need(",")?
            }
        }
        Ok(e(&format!("@{name}"), a))
    }
    fn parse_if_expr(&mut self) -> R<E> {
        let c = self.expr(0)?;
        self.need("then")?;
        let a = self.expr(0)?;
        self.need("else")?;
        Ok(e("if", vec![c, a, self.expr(0)?]))
    }
    fn parse_builtin_constructor(&mut self, s: &str) -> R<E> {
        let mut args = vec![];
        if !self.take(")") {
            loop {
                args.push(self.expr(0)?);
                if self.take(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        if args.len() != 1 {
            return Err(format!("{s} expects one argument").into());
        }
        Ok(e(
            match s {
                "Some" => "some",
                "Ok" => "ok",
                _ => "err",
            },
            args,
        ))
    }
    fn parse_primary(&mut self, s: &str) -> R<E> {
        if let Some(text) = s.strip_prefix('\u{1}') {
            return Ok(e("text_lit", vec![leaf(text)]));
        }
        match s {
            "(" => {
                let v = self.expr(0)?;
                self.need(")")?;
                Ok(v)
            }
            "if" => self.parse_if_expr(),
            "forall" | "exists" => self.parse_quantifier(s),
            "match" => self.parse_match_expr(),
            "None" => Ok(e("option_none", vec![])),
            "Some" | "Ok" | "Err" if self.take("(") => self.parse_builtin_constructor(s),
            "-" | "not" => Ok(e(if s == "-" { "neg" } else { "not" }, vec![self.expr(6)?])),
            _ if s == "Some" || s == "Ok" || s == "Err" => {
                Err(format!("{s} expects one argument").into())
            }
            _ if ident(s) && self.aliases.contains(s) && self.peek() == "." => {
                self.pop()?;
                let member = self.name()?;
                let qual = format!("{s}.{member}");
                if self.peek() == "::" {
                    return self.parse_enum_new(&qual);
                }
                if self.peek() == "{" && self.record_literal_ahead() {
                    return self.parse_record_new(&qual);
                }
                if self.peek() == "(" {
                    self.pop()?;
                    return self.parse_call_expr(&qual);
                }
                Ok(leaf(&qual))
            }
            _ if ident(s) && self.peek() == "::" => self.parse_enum_new(s),
            _ if ident(s) && self.is_record_type(s) && self.record_literal_ahead() => {
                self.parse_record_new(s)
            }
            _ if ident(s) && self.take("(") => self.parse_call_expr(s),
            _ if ident(s) => Ok(leaf(s)),
            _ if s.parse::<N>().is_ok() => {
                budget::integer(&s.parse::<N>().unwrap())?;
                Ok(leaf(s))
            }
            _ => Err(format!("bad expression {s}").into()),
        }
    }
    fn parse_postfix(&mut self, mut x: E) -> R<E> {
        loop {
            if self.take("[") {
                let idx = self.expr(0)?;
                self.need("]")?;
                budget::charge(&x)?;
                x = e("index", vec![x, idx]);
            } else if self.take(".") {
                let field = self.name()?;
                budget::charge(&x)?;
                x = e("field", vec![x, leaf(&field)]);
            } else if self.record_update_ahead() {
                budget::charge(&x)?;
                x = self.parse_record_update(x)?;
            } else {
                break;
            }
        }
        Ok(x)
    }
    fn parse_binary(&mut self, mut x: E, min: u8) -> R<E> {
        loop {
            let prec = match self.peek() {
                "==>" => 0,
                "or" => 1,
                "and" => 2,
                "==" | "!=" | "<" | ">" | "<=" | ">=" | "in" => 3,
                "+" | "-" => 4,
                "*" | "/" | "%" => 5,
                _ => break,
            };
            if prec < min {
                break;
            }
            budget::charge(&x)?;
            let op = self.pop()?;
            if op == "in" {
                self.need("{")?;
                let mut v = bin("==", x.clone(), self.expr(0)?);
                while self.take(",") {
                    budget::charge(&v)?;
                    v = bin("or", v, bin("==", x.clone(), self.expr(0)?))
                }
                self.need("}")?;
                x = v
            } else if op == "==>" {
                let rhs = self.expr(prec + 1)?;
                x = e("or", vec![e("not", vec![x]), rhs]);
            } else {
                x = bin(&op, x, self.expr(prec + 1)?)
            }
        }
        Ok(x)
    }
    fn expr_inner(&mut self, min: u8) -> R<E> {
        let s = self.pop()?;
        let x = self.parse_primary(&s)?;
        let x = self.parse_postfix(x)?;
        self.parse_binary(x, min)
    }
    fn parse_names(&mut self, out: &mut Vec<String>) -> R<()> {
        loop {
            let name = self.name()?;
            if out.iter().any(|n| n == &name) {
                return Err(format!("duplicate name {name}").into());
            }
            out.push(name);
            if !self.take(",") {
                return Ok(());
            }
        }
    }
    fn parse_block(&mut self) -> R<Vec<Stmt>> {
        self.need("{")?;
        let mut body = vec![];
        while !self.take("}") {
            if self.peek().is_empty() {
                return Err("unterminated block".into());
            }
            budget::tick()?;
            body.push(self.parse_stmt()?);
        }
        Ok(body)
    }
    fn parse_call_args(&mut self) -> R<(String, Vec<E>)> {
        let name = self.qualified_name()?;
        self.need("(")?;
        let mut args = vec![];
        if !self.take(")") {
            loop {
                args.push(self.expr(0)?);
                if self.take(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok((name, args))
    }
    fn parse_binding(&mut self, mutable: bool) -> R<Stmt> {
        let name = self.name()?;
        self.need(":")?;
        let ty = self.ty()?;
        if mutable {
            self.need(":=")?;
        } else {
            self.need("=")?;
        }
        if self.take("call") {
            let (proc, args) = self.parse_call_args()?;
            self.need(";")?;
            return Ok(Stmt::Call {
                proc,
                args,
                mode: CallMode::Bind { name, ty, mutable },
            });
        }
        let init = self.expr(0)?;
        self.need(";")?;
        Ok(Stmt::Let {
            name,
            ty,
            init,
            mutable,
        })
    }
    fn parse_if(&mut self) -> R<Stmt> {
        let cond = self.expr(0)?;
        let then_body = self.parse_block()?;
        let else_body = if self.take("else") {
            if self.take("if") {
                vec![self.parse_if()?]
            } else {
                self.parse_block()?
            }
        } else {
            vec![]
        };
        Ok(Stmt::If {
            cond,
            then_body,
            else_body,
        })
    }
    fn parse_stmt(&mut self) -> R<Stmt> {
        if self.take("var") {
            return self.parse_binding(true);
        }
        if self.take("let") {
            return self.parse_binding(false);
        }
        if self.take("if") {
            return self.parse_if();
        }
        if self.take("while") {
            let cond = self.expr(0)?;
            let mut invariants = vec![];
            let mut decreases = vec![];
            loop {
                if self.take("invariant") {
                    invariants.push(self.expr(0)?);
                } else if self.take("decreases") {
                    decreases.push(self.expr(0)?);
                } else {
                    break;
                }
            }
            let body = self.parse_block()?;
            return Ok(Stmt::While {
                cond,
                invariants,
                decreases,
                body,
            });
        }
        if self.take("assert") {
            let cond = self.expr(0)?;
            self.need(";")?;
            return Ok(Stmt::Assert(cond));
        }
        if self.take("return") {
            if self.take(";") {
                return Ok(Stmt::Return(None));
            }
            let value = self.expr(0)?;
            self.need(";")?;
            return Ok(Stmt::Return(Some(value)));
        }
        if self.take("break") {
            self.need(";")?;
            return Ok(Stmt::Break);
        }
        if self.take("continue") {
            self.need(";")?;
            return Ok(Stmt::Continue);
        }
        if self.peek() == "{" {
            return Ok(Stmt::Block(self.parse_block()?));
        }
        if self.take("call") {
            let (proc, args) = self.parse_call_args()?;
            self.need(";")?;
            return Ok(Stmt::Call {
                proc,
                args,
                mode: CallMode::Discard,
            });
        }
        let name = self.name()?;
        if self.take(":=") {
            if self.take("call") {
                let (proc, args) = self.parse_call_args()?;
                self.need(";")?;
                return Ok(Stmt::Call {
                    proc,
                    args,
                    mode: CallMode::Assign { name },
                });
            }
            let value = self.expr(0)?;
            self.need(";")?;
            return Ok(Stmt::Assign { name, value });
        }
        if self.take("[") {
            let index = self.expr(0)?;
            self.need("]")?;
            self.need(":=")?;
            let value = self.expr(0)?;
            self.need(";")?;
            return Ok(Stmt::IndexAssign {
                array: name,
                index,
                value,
            });
        }
        Err(format!("expected assignment to {name}").into())
    }
    fn module(&mut self) -> R<Module> {
        let mut module = Module::default();
        let mut entry_seen = false;
        while !self.peek().is_empty() {
            budget::tick()?;
            if self.take("import") {
                let name = self.name()?;
                let alias = if self.take("as") {
                    self.name()?
                } else {
                    name.clone()
                };
                if module.imports.iter().any(|i| i.name == name) {
                    return Err(format!("duplicate import of {name}").into());
                }
                if module.imports.iter().any(|i| i.alias == alias)
                    || self.types.contains_key(&alias)
                    || module.funs.iter().any(|f| f.name == alias)
                    || module.procs.iter().any(|p| p.name == alias)
                    || module.consts.iter().any(|c| c.name == alias)
                {
                    return Err(format!(
                        "name conflict: import alias {alias} conflicts with another declaration"
                    )
                    .into());
                }
                module.imports.push(ImportDecl { name, alias });
                continue;
            }
            if self.take("const") {
                let name = self.name()?;
                if module.imports.iter().any(|i| i.alias == name) {
                    return Err(format!("name conflict with import alias {name}").into());
                }
                if self.types.contains_key(&name)
                    || module.funs.iter().any(|f| f.name == name)
                    || module.procs.iter().any(|p| p.name == name)
                    || module.consts.iter().any(|c| c.name == name)
                {
                    return Err(format!("duplicate {name}").into());
                }
                self.need(":")?;
                let ty = self.ty()?;
                self.need("=")?;
                let expr = self.expr(0)?;
                self.take(";");
                module.consts.push(ConstDecl { name, ty, expr });
                continue;
            }
            let is_entry = self.take("entry");
            let is_extern = self.take("extern");
            if is_entry && is_extern {
                return Err("entry cannot be extern".into());
            }
            if is_extern
                && (self.peek() == "record"
                    || self.peek() == "enum"
                    || self.peek() == "type"
                    || self.peek() == "fn")
            {
                return Err("extern must be followed by proc".into());
            }
            if self.take("record") {
                if is_entry {
                    return Err("entry must be followed by fn or proc".into());
                }
                let name = self.name()?;
                if module.imports.iter().any(|i| i.alias == name) {
                    return Err(format!("name conflict with import alias {name}").into());
                }
                if module.funs.iter().any(|f| f.name == name)
                    || module.procs.iter().any(|p| p.name == name)
                    || module.records.iter().any(|r| r.name == name)
                    || module.enums.iter().any(|e| e.name == name)
                    || module.consts.iter().any(|c| c.name == name)
                    || self.types.contains_key(&name)
                {
                    return Err(format!("duplicate {name}").into());
                }
                self.types.insert(name.clone(), Ty::Record(name.clone()));
                self.need("{")?;
                let mut fields: Vec<(String, Ty)> = vec![];
                let mut invariants = vec![];
                loop {
                    if self.take("}") {
                        break;
                    }
                    if self.take("invariant") {
                        invariants.push(self.expr(0)?);
                        let _ = self.take(",");
                        continue;
                    }
                    let field = self.name()?;
                    if fields.iter().any(|(n, _)| n == &field) {
                        return Err(format!("duplicate field {field}").into());
                    }
                    self.need(":")?;
                    let ty = self.ty()?;
                    fields.push((field, ty));
                    let _ = self.take(",");
                }
                module.records.push(RecordDecl {
                    name: name.clone(),
                    fields,
                    invariants,
                });
                self.types.insert(name.clone(), Ty::Record(name));
                continue;
            }
            if self.take("enum") {
                if is_entry {
                    return Err("entry must be followed by fn or proc".into());
                }
                let name = self.name()?;
                if module.imports.iter().any(|i| i.alias == name) {
                    return Err(format!("name conflict with import alias {name}").into());
                }
                if module.funs.iter().any(|f| f.name == name)
                    || module.procs.iter().any(|p| p.name == name)
                    || module.records.iter().any(|r| r.name == name)
                    || module.enums.iter().any(|e| e.name == name)
                    || module.consts.iter().any(|c| c.name == name)
                    || self.types.contains_key(&name)
                {
                    return Err(format!("duplicate {name}").into());
                }
                self.need("{")?;
                let mut variants: Vec<(String, Vec<Ty>)> = vec![];
                loop {
                    if self.take("}") {
                        break;
                    }
                    let variant = self.variant_name()?;
                    if variants.iter().any(|(n, _)| n == &variant) {
                        return Err(format!("duplicate variant {variant}").into());
                    }
                    let mut payload = vec![];
                    if self.take("(") && !self.take(")") {
                        loop {
                            payload.push(self.ty()?);
                            if self.take(")") {
                                break;
                            }
                            self.need(",")?;
                        }
                    }
                    variants.push((variant, payload));
                    let _ = self.take(",");
                }
                module.enums.push(EnumDecl {
                    name: name.clone(),
                    variants,
                });
                self.types.insert(name.clone(), Ty::Enum(name));
                continue;
            }
            if self.take("type") {
                if is_entry {
                    return Err("entry must be followed by fn or proc".into());
                }
                let name = self.name()?;
                if module.imports.iter().any(|i| i.alias == name) {
                    return Err(format!("name conflict with import alias {name}").into());
                }
                if module.funs.iter().any(|f| f.name == name)
                    || module.procs.iter().any(|p| p.name == name)
                    || module.consts.iter().any(|c| c.name == name)
                    || self.types.contains_key(&name)
                {
                    return Err(format!("duplicate {name}").into());
                }
                self.need("=")?;
                let t = self.ty()?;
                if matches!(t, Ty::Bool | Ty::Int(None, None) | Ty::Array(_)) {
                    return Err("expected range".into());
                }
                module.aliases.push((name.clone(), t.clone()));
                self.types.insert(name, t);
                continue;
            }
            let is_proc = self.take("proc");
            if !is_proc {
                self.need("fn")?;
            }
            let name = self.name()?;
            if module.imports.iter().any(|i| i.alias == name) {
                return Err(format!("name conflict with import alias {name}").into());
            }
            if module.funs.iter().any(|f| f.name == name)
                || module.procs.iter().any(|p| p.name == name)
                || module.consts.iter().any(|c| c.name == name)
                || self.types.contains_key(&name)
            {
                return Err(format!("duplicate {name}").into());
            }
            if is_entry && entry_seen {
                return Err("multiple entry functions".into());
            }
            entry_seen |= is_entry;
            self.need("(")?;
            let mut args: Vec<(String, Ty)> = vec![];
            if !self.take(")") {
                loop {
                    let k = self.name()?;
                    if args.iter().any(|(n, _)| n == &k) {
                        return Err("duplicate parameter".into());
                    }
                    self.need(":")?;
                    args.push((k, self.ty()?));
                    if self.take(")") {
                        break;
                    }
                    self.need(",")?
                }
            }
            if is_proc {
                let out = if self.take("->") {
                    Some(self.ty()?)
                } else {
                    None
                };
                let mut p = leaf("true");
                let mut q = leaf("true");
                let mut q_seen = false;
                let mut decreases = None;
                let mut reads = vec![];
                let mut modifies = vec![];
                let mut effects = vec![];
                loop {
                    if self.take("require") || self.take("requires") {
                        p = both(p, self.expr(0)?);
                    } else if self.take("ensure") || self.take("ensures") {
                        let e = self.expr(0)?;
                        q = if q_seen { both(q, e) } else { e };
                        q_seen = true;
                    } else if self.take("decreases") {
                        decreases = Some(self.expr(0)?);
                    } else if self.take("reads") {
                        self.parse_names(&mut reads)?;
                    } else if self.take("modifies") {
                        self.parse_names(&mut modifies)?;
                    } else if self.take("effects") {
                        self.parse_names(&mut effects)?;
                    } else {
                        break;
                    }
                }
                if is_extern {
                    if is_entry {
                        return Err("entry cannot be extern".into());
                    }
                    if decreases.is_some() || !reads.is_empty() || !modifies.is_empty() {
                        return Err(
                            "extern proc cannot declare decreases, reads or modifies".into()
                        );
                    }
                    if effects.is_empty() {
                        return Err("extern proc must declare effects".into());
                    }
                } else if !q_seen {
                    return Err("ensure required".into());
                }
                budget::charge(&p)?;
                budget::charge(&q)?;
                let body = if is_extern {
                    vec![]
                } else {
                    self.parse_block()?
                };
                module.procs.push(Proc {
                    name,
                    args,
                    out,
                    p,
                    q,
                    decreases,
                    reads,
                    modifies,
                    effects,
                    body,
                    entry: is_entry,
                    external: is_extern,
                });
                continue;
            }
            self.need("->")?;
            let out = self.ty()?;
            let mut p = leaf("true");
            while self.take("require") || self.take("requires") {
                p = both(p, self.expr(0)?)
            }
            if !(self.take("ensure") || self.take("ensures")) {
                return Err("expected ensure".into());
            }
            let mut q = self.expr(0)?;
            while self.take("ensure") || self.take("ensures") {
                q = both(q, self.expr(0)?)
            }
            let decreases = if self.take("decreases") {
                Some(self.expr(0)?)
            } else {
                None
            };
            budget::charge(&p)?;
            budget::charge(&q)?;
            let body = if self.take("body") {
                Some(self.expr(0)?)
            } else {
                None
            };
            module.funs.push(Fun {
                name,
                args,
                out,
                p,
                q,
                decreases,
                body,
                entry: is_entry,
            });
        }
        if module.funs.is_empty()
            && module.procs.is_empty()
            && module.consts.is_empty()
            && module.records.is_empty()
            && module.enums.is_empty()
            && module.aliases.is_empty()
            && module.imports.is_empty()
        {
            return Err("no functions".into());
        }
        Ok(module)
    }
}
fn ident(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}
fn encode_ty(ty: &Ty) -> String {
    match ty {
        Ty::Bool => "Bool".into(),
        Ty::Int(l, h) => format!(
            "Int({},{})",
            l.as_ref().map(ToString::to_string).unwrap_or_default(),
            h.as_ref().map(ToString::to_string).unwrap_or_default()
        ),
        Ty::Text => "Text".into(),
        Ty::Array(inner) => format!("Array({})", encode_ty(inner)),
        Ty::Slice(inner) => format!("Slice({})", encode_ty(inner)),
        Ty::Record(name) => format!("Record({name})"),
        Ty::Enum(name) => format!("Enum({name})"),
        Ty::Option(inner) => format!("Option({})", encode_ty(inner)),
        Ty::Result(ok, err) => format!("Result({},{})", encode_ty(ok), encode_ty(err)),
        Ty::List(inner) => format!("List({})", encode_ty(inner)),
        Ty::Map(key, value) => format!("Map({},{})", encode_ty(key), encode_ty(value)),
    }
}
fn decode_ty(text: &str) -> R<Ty> {
    fn parse(input: &str, pos: &mut usize) -> R<Ty> {
        let rest = &input[*pos..];
        if rest.starts_with("Bool") {
            *pos += 4;
            return Ok(Ty::Bool);
        }
        if rest.starts_with("Text") {
            *pos += 4;
            return Ok(Ty::Text);
        }
        for (prefix, kind) in [("Array(", 0u8), ("Slice(", 1), ("Option(", 2), ("List(", 3)] {
            if rest.starts_with(prefix) {
                *pos += prefix.len();
                let inner = parse(input, pos)?;
                if !input[*pos..].starts_with(')') {
                    return Err("malformed encoded type".into());
                }
                *pos += 1;
                let inner = Box::new(inner);
                return Ok(match kind {
                    0 => Ty::Array(inner),
                    1 => Ty::Slice(inner),
                    2 => Ty::Option(inner),
                    _ => Ty::List(inner),
                });
            }
        }
        if let Some(body) = rest.strip_prefix("Result(") {
            let _ = body;
            *pos += "Result(".len();
            let ok = parse(input, pos)?;
            if !input[*pos..].starts_with(',') {
                return Err("malformed encoded type".into());
            }
            *pos += 1;
            let err = parse(input, pos)?;
            if !input[*pos..].starts_with(')') {
                return Err("malformed encoded type".into());
            }
            *pos += 1;
            return Ok(Ty::Result(Box::new(ok), Box::new(err)));
        }
        if rest.starts_with("Map(") {
            *pos += "Map(".len();
            let key = parse(input, pos)?;
            if !input[*pos..].starts_with(',') {
                return Err("malformed encoded type".into());
            }
            *pos += 1;
            let value = parse(input, pos)?;
            if !input[*pos..].starts_with(')') {
                return Err("malformed encoded type".into());
            }
            *pos += 1;
            return Ok(Ty::Map(Box::new(key), Box::new(value)));
        }
        if let Some(end) = rest.find(')') {
            if rest.starts_with("Int(") {
                let body = &rest[4..end];
                let (l, h) = body.split_once(',').ok_or("malformed encoded type")?;
                let l = if l.is_empty() {
                    None
                } else {
                    Some(l.parse().map_err(|_| "malformed encoded type")?)
                };
                let h = if h.is_empty() {
                    None
                } else {
                    Some(h.parse().map_err(|_| "malformed encoded type")?)
                };
                *pos += end + 1;
                return Ok(Ty::Int(l, h));
            }
            if rest.starts_with("Record(") {
                let name = rest["Record(".len()..end].to_string();
                *pos += end + 1;
                return Ok(Ty::Record(name));
            }
            if rest.starts_with("Enum(") {
                let name = rest["Enum(".len()..end].to_string();
                *pos += end + 1;
                return Ok(Ty::Enum(name));
            }
        }
        Err("malformed encoded type".into())
    }
    let mut pos = 0;
    let ty = parse(text, &mut pos)?;
    if pos != text.len() {
        return Err("malformed encoded type".into());
    }
    Ok(ty)
}
fn parse_module(src: &str) -> R<Module> {
    budget::source(src.len())?;
    let mut t = vec![];
    let mut i = 0usize;
    while i < src.len() {
        let rest = &src[i..];
        let c = rest.chars().next().ok_or("unexpected token")?;
        if c.is_whitespace() {
            i += c.len_utf8();
            continue;
        }
        if rest.starts_with("//") {
            match rest.find('\n') {
                Some(pos) => i += pos + 1,
                None => break,
            }
            continue;
        }
        if c == '"' {
            let mut j = 1usize;
            let mut text = String::new();
            let mut closed = false;
            while j < rest.len() {
                let ch = rest[j..].chars().next().ok_or("unterminated string")?;
                j += ch.len_utf8();
                if ch == '"' {
                    closed = true;
                    break;
                }
                if ch == '\\' {
                    let esc = rest[j..]
                        .chars()
                        .next()
                        .ok_or("unterminated string escape")?;
                    j += esc.len_utf8();
                    text.push(match esc {
                        'n' => '\n',
                        'r' => '\r',
                        't' => '\t',
                        '"' => '"',
                        '\\' => '\\',
                        '0' => '\0',
                        other => return Err(format!("unknown escape \\{other}").into()),
                    });
                } else {
                    text.push(ch);
                }
            }
            if !closed {
                return Err("unterminated string literal".into());
            }
            budget::tick()?;
            t.push(format!("\u{1}{text}"));
            i += j;
            continue;
        }
        budget::tick()?;
        let n = if ident(rest) {
            rest.bytes()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
                .count()
        } else if c.is_ascii_digit() {
            rest.bytes().take_while(u8::is_ascii_digit).count()
        } else if let Some(op) = ["==>", "=>", "->", "..", "==", "!=", "<=", ">=", ":=", "::"]
            .iter()
            .find(|p| rest.starts_with(**p))
        {
            op.len()
        } else if "()[]{},:=<>+-*/%;.".contains(c) {
            c.len_utf8()
        } else {
            return Err(format!("unexpected token {rest}").into());
        };
        t.push(rest[..n].to_string());
        i += n;
    }
    let mut aliases = BTreeSet::new();
    for k in 0..t.len() {
        if t[k] == "import" && k + 1 < t.len() {
            let name = &t[k + 1];
            let alias = if k + 3 < t.len() && t[k + 2] == "as" {
                &t[k + 3]
            } else {
                name
            };
            if ident(name) && ident(alias) {
                aliases.insert(alias.clone());
            }
        }
    }
    let mut types: Map<String, Ty> = Map::new();
    types.insert("Json".into(), Ty::Enum("Json".into()));
    for record in builtin_records() {
        types.insert(record.name.clone(), Ty::Record(record.name));
    }
    let mut p = Parser {
        t,
        i: 0,
        types,
        aliases,
        nesting: 0,
    };
    p.module()
        .map_err(|m| m.context(format!("token {}", p.i + 1)))
}
mod codegen;
mod imp;
mod worker;
#[derive(Clone)]
struct Options {
    command: String,
    path: String,
    z3: Option<String>,
    out: Option<String>,
    emit_verified: Option<String>,
    limits: budget::Limits,
    stats: bool,
}
impl Options {
    fn parse(args: &[String]) -> R<Self> {
        let usage = "axiom check|compile FILE [--z3 PATH] [--out PATH] [--time-ms N] [--memory-mb N] [--candidates N] [--steps N] [--nodes N] [--stats]";
        let mut a = args.iter();
        let command = a.next().ok_or(usage)?.clone();
        if !matches!(command.as_str(), "check" | "compile") {
            return Err(usage.into());
        }
        let mut o = Self {
            command,
            path: a.next().ok_or(usage)?.clone(),
            z3: None,
            out: None,
            emit_verified: None,
            limits: budget::Limits::default(),
            stats: false,
        };
        while let Some(k) = a.next() {
            match k.as_str() {
                "--no-synth" => {}
                "--stats" => o.stats = true,
                "--z3" => o.z3 = Some(a.next().ok_or(usage)?.clone()),
                "--out" => o.out = Some(a.next().ok_or(usage)?.clone()),
                "--emit-verified" => o.emit_verified = Some(a.next().ok_or(usage)?.clone()),
                "--time-ms" | "--memory-mb" | "--candidates" | "--steps" | "--nodes" => {
                    let n = a.next().ok_or(usage)?.parse::<usize>().map_err(|_| usage)?;
                    match k.as_str() {
                        "--time-ms" => o.limits.millis = n as u64,
                        "--memory-mb" => {
                            if n == 0 || n > 65536 {
                                return Err("memory limit must be 1..65536 MiB".into());
                            }
                            o.limits.memory_mb = n
                        }
                        "--candidates" => o.limits.candidates = n,
                        "--steps" => o.limits.steps = n,
                        _ => o.limits.nodes = n,
                    }
                }
                _ => return Err(usage.into()),
            }
        }
        if o.command == "compile" && o.out.is_none() {
            return Err("compile requires --out PATH".into());
        }
        Ok(o)
    }
}
const ARTIFACT_MARKER: &str = "__AXIOM_ARTIFACT_SHA256__ ";
fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let digest = Sha256::digest(bytes);
    digest.iter().map(|b| format!("{b:02x}")).collect()
}
fn compile_from_artifact(
    options: &Options,
    program: &modules::LoadedProgram,
    _bodies: &str,
) -> R<()> {
    let total_source: usize = program.modules.iter().map(|m| m.source.len()).sum();
    budget::source(total_source)?;
    if total_source > options.limits.source_bytes {
        return Err("verified source snapshot exceeds source limit".into());
    }
    let linked = modules::link_program(program)?;
    let module = linked.module;
    for f in &module.funs {
        if f.body.is_none() {
            return Err(format!("missing body for {}", f.name).into());
        }
    }
    let out = options
        .out
        .as_deref()
        .ok_or("compile requires --out PATH")?;
    let entry = codegen::compile(&module, out)?;
    println!("compiled {entry} -> {out}");
    Ok(())
}
fn cli() -> R<()> {
    use std::io::BufRead;
    let mut args = std::env::args().skip(1).collect::<Vec<_>>();
    let is_worker = args.first().is_some_and(|s| s == "--worker");
    if is_worker {
        args.remove(0);
    }
    let mut options = Options::parse(&args)?;
    if !is_worker {
        if options.command == "compile" {
            let artifact = std::env::temp_dir().join(format!(
                "axiom-verified-{}-{}.txt",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_nanos())
                    .unwrap_or(0)
            ));
            let mut worker_args = args.clone();
            worker_args.push("--emit-verified".into());
            worker_args.push(artifact.to_string_lossy().into_owned());
            let captured = match worker::supervise_capture(&worker_args, &options.limits) {
                Ok(captured) => captured,
                Err(e) => {
                    let _ = std::fs::remove_file(&artifact);
                    return Err(e);
                }
            };
            use std::io::Write as _;
            std::io::stderr()
                .write_all(&captured.stderr)
                .map_err(|e| e.to_string())?;
            if !captured.success {
                let _ = std::fs::remove_file(&artifact);
                return Err(format!(
                    "verification worker failed ({}); no result accepted; memory cap {} MiB",
                    captured.status, options.limits.memory_mb
                )
                .into());
            }
            let stdout = String::from_utf8_lossy(&captured.stdout);
            let mut expected_hash = None;
            for line in stdout.lines() {
                if let Some(hash) = line.strip_prefix(ARTIFACT_MARKER) {
                    if expected_hash.replace(hash.trim().to_string()).is_some() {
                        let _ = std::fs::remove_file(&artifact);
                        return Err("duplicate artifact hash marker from worker".into());
                    }
                } else {
                    println!("{line}");
                }
            }
            let expected_hash = match expected_hash {
                Some(hash) => hash,
                None => {
                    let _ = std::fs::remove_file(&artifact);
                    return Err("worker did not report verified artifact hash".into());
                }
            };
            let artifact_bytes = match std::fs::read(&artifact) {
                Ok(bytes) => bytes,
                Err(e) => {
                    let _ = std::fs::remove_file(&artifact);
                    return Err(e.to_string().into());
                }
            };
            let _ = std::fs::remove_file(&artifact);
            if sha256_hex(&artifact_bytes) != expected_hash {
                return Err("verified artifact hash mismatch; refusing to compile".into());
            }
            let (program, bodies) = modules::decode_artifact(&artifact_bytes)?;
            return compile_from_artifact(&options, &program, &bodies);
        }
        return worker::supervise(&args, &options.limits);
    }
    let mut gate = String::new();
    std::io::stdin()
        .lock()
        .read_line(&mut gate)
        .map_err(|e| e.to_string())?;
    options.limits.millis = options.limits.millis.min(
        gate.trim()
            .parse::<u64>()
            .map_err(|_| "missing resource supervisor")?,
    );
    let source_limit = options.limits.source_bytes;
    let _scope = budget::Scope::new(options.limits);
    let result = || -> R<(Vec<String>, Option<String>)> {
        let loaded = modules::load_program(&options.path, source_limit)?;
        let linked = modules::link_program(&loaded)?;
        let metas = linked.modules;
        let (verified_module, lines) = imp::verify_module(linked.module, options.z3.as_deref())
            .map_err(|error| modules::annotate_diagnostic(error, &metas))?;
        let marker = if let Some(path) = &options.emit_verified {
            let mut bodies = String::new();
            for f in &verified_module.funs {
                let body = f.body.as_ref().ok_or("internal: missing verified body")?;
                bodies.push_str(&format!("{}\t{}\n", f.name, body));
            }
            let artifact = modules::encode_artifact(&loaded, &bodies);
            std::fs::write(path, &artifact).map_err(|e| e.to_string())?;
            Some(format!("{ARTIFACT_MARKER}{}", sha256_hex(&artifact)))
        } else {
            None
        };
        Ok((lines, marker))
    }();
    if options.stats {
        let s = budget::stats();
        eprintln!(
            "stats: candidates={} steps={} nodes={} calls={} elapsed_ms={}",
            s.candidates, s.steps, s.nodes, s.calls, s.elapsed_ms
        );
    }
    let (lines, marker) = result?;
    for line in lines {
        println!("{line}")
    }
    if let Some(marker) = marker {
        println!("{marker}")
    }
    Ok(())
}
fn main() {
    if let Err(m) = cli() {
        eprintln!("error: {m}");
        std::process::exit(1)
    }
}

#[cfg(test)]
mod tests;
