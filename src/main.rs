use num_bigint::BigInt as N;
use std::collections::{BTreeMap as Map, BTreeSet};
mod outcome;
use outcome::{Diagnostic, Kind, Position, Span};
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
#[derive(Clone, Debug, Default)]
struct Loc {
    file: String,
    module: String,
    chain: String,
    symbol: String,
    span: Span,
    requires_span: Span,
    ensures_span: Span,
    body_span: Span,
}
impl Loc {
    fn named(span: Span, symbol: impl Into<String>) -> Self {
        Self {
            symbol: symbol.into(),
            span,
            requires_span: span,
            ensures_span: span,
            body_span: span,
            ..Default::default()
        }
    }
    fn set_origin(&mut self, file: &str, module: &str, chain: &str) {
        self.file = file.to_string();
        self.module = module.to_string();
        self.chain = chain.to_string();
    }
    fn span_for(&self, kind: &outcome::Obligation) -> Span {
        use outcome::Obligation as O;
        let span = match kind {
            O::Precondition => self.requires_span,
            O::Postcondition => self.ensures_span,
            _ => self.body_span,
        };
        span.or(self.span)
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
    loc: Box<Loc>,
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
    loc: Box<Loc>,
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
    span: Span,
}
#[derive(Clone, Debug)]
struct ImportDecl {
    name: String,
    alias: String,
    loc: Box<Loc>,
}
#[derive(Clone, Debug)]
struct ConstDecl {
    name: String,
    ty: Ty,
    expr: E,
    loc: Box<Loc>,
}
#[derive(Clone, Debug)]
struct RecordDecl {
    name: String,
    fields: Vec<(String, Ty)>,
    invariants: Vec<E>,
    loc: Box<Loc>,
}
#[derive(Clone, Debug)]
struct EnumDecl {
    name: String,
    variants: Vec<(String, Vec<Ty>)>,
    loc: Box<Loc>,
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
        loc: Box::new(Loc::default()),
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
            loc: Box::new(Loc::default()),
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
            loc: Box::new(Loc::default()),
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
    spans: Vec<Span>,
    eof: Span,
    i: usize,
    types: Map<String, Ty>,
    aliases: BTreeSet<String>,
    nesting: usize,
}
impl Parser {
    fn current_span(&self) -> Span {
        self.spans.get(self.i).copied().unwrap_or(self.eof)
    }
    fn span_since(&self, start: usize) -> Span {
        let first = self.spans.get(start).copied().unwrap_or(self.eof);
        if self.i > start {
            let last = self.spans.get(self.i - 1).copied().unwrap_or(first);
            Span {
                start: first.start,
                end: last.end,
            }
        } else {
            first
        }
    }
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
            let decl_start = self.i;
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
                let loc = Box::new(Loc::named(self.span_since(decl_start), &name));
                module.imports.push(ImportDecl { name, alias, loc });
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
                let loc = Box::new(Loc::named(self.span_since(decl_start), &name));
                module.consts.push(ConstDecl {
                    name,
                    ty,
                    expr,
                    loc,
                });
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
                let loc = Box::new(Loc::named(self.span_since(decl_start), &name));
                module.records.push(RecordDecl {
                    name: name.clone(),
                    fields,
                    invariants,
                    loc,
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
                let loc = Box::new(Loc::named(self.span_since(decl_start), &name));
                module.enums.push(EnumDecl {
                    name: name.clone(),
                    variants,
                    loc,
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
                let mut requires_span = Span::default();
                let mut ensures_span = Span::default();
                loop {
                    let clause_start = self.i;
                    if self.take("require") || self.take("requires") {
                        p = both(p, self.expr(0)?);
                        requires_span = requires_span.merge(self.span_since(clause_start));
                    } else if self.take("ensure") || self.take("ensures") {
                        let e = self.expr(0)?;
                        q = if q_seen { both(q, e) } else { e };
                        q_seen = true;
                        ensures_span = ensures_span.merge(self.span_since(clause_start));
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
                let block_start = self.i;
                let body = if is_extern {
                    vec![]
                } else {
                    self.parse_block()?
                };
                let body_span = if is_extern {
                    self.span_since(decl_start)
                } else {
                    self.span_since(block_start)
                };
                let loc = Box::new(Loc {
                    symbol: name.clone(),
                    span: self.span_since(decl_start),
                    requires_span,
                    ensures_span,
                    body_span,
                    ..Default::default()
                });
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
                    loc,
                });
                continue;
            }
            self.need("->")?;
            let out = self.ty()?;
            let mut p = leaf("true");
            let mut requires_span = Span::default();
            while self.peek() == "require" || self.peek() == "requires" {
                let start = self.i;
                self.i += 1;
                p = both(p, self.expr(0)?);
                requires_span = requires_span.merge(self.span_since(start));
            }
            if !(self.take("ensure") || self.take("ensures")) {
                return Err("expected ensure".into());
            }
            let ensure_start = self.i - 1;
            let mut q = self.expr(0)?;
            let mut ensures_span = self.span_since(ensure_start);
            while self.peek() == "ensure" || self.peek() == "ensures" {
                let start = self.i;
                self.i += 1;
                q = both(q, self.expr(0)?);
                ensures_span = ensures_span.merge(self.span_since(start));
            }
            let decreases = if self.take("decreases") {
                Some(self.expr(0)?)
            } else {
                None
            };
            budget::charge(&p)?;
            budget::charge(&q)?;
            let mut body_span = Span::default();
            let body = if self.peek() == "body" {
                let start = self.i;
                self.i += 1;
                let value = self.expr(0)?;
                body_span = self.span_since(start);
                Some(value)
            } else {
                None
            };
            let loc = Box::new(Loc {
                symbol: name.clone(),
                span: self.span_since(decl_start),
                requires_span,
                ensures_span,
                body_span,
                ..Default::default()
            });
            module.funs.push(Fun {
                name,
                args,
                out,
                p,
                q,
                decreases,
                body,
                entry: is_entry,
                loc,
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
fn advance_position(text: &str, line: &mut u32, column: &mut u32) {
    for ch in text.chars() {
        if ch == '\n' {
            *line += 1;
            *column = 1;
        } else {
            *column += 1;
        }
    }
}
fn end_position(src: &str) -> Position {
    let mut line = 1u32;
    let mut column = 1u32;
    advance_position(src, &mut line, &mut column);
    Position {
        line,
        column,
        byte: src.len(),
    }
}
fn source_full_span(src: &str) -> Span {
    Span {
        start: Position {
            line: 1,
            column: 1,
            byte: 0,
        },
        end: end_position(src),
    }
}
fn lex_source(src: &str) -> R<(Vec<String>, Vec<Span>, Span)> {
    budget::source(src.len()).map_err(|e| {
        if e.has_span() {
            e
        } else {
            e.with_span(source_full_span(src))
        }
    })?;
    let mut t = vec![];
    let mut spans = vec![];
    let mut i = 0usize;
    let mut line = 1u32;
    let mut column = 1u32;
    while i < src.len() {
        let rest = &src[i..];
        let start_pos = Position {
            line,
            column,
            byte: i,
        };
        let c = rest.chars().next().ok_or_else(|| {
            Diagnostic::lex(
                "unexpected token",
                Span {
                    start: start_pos,
                    end: start_pos,
                },
            )
        })?;
        if c.is_whitespace() {
            let n = c.len_utf8();
            advance_position(&rest[..n], &mut line, &mut column);
            i += n;
            continue;
        }
        if rest.starts_with("//") {
            match rest.find('\n') {
                Some(pos) => {
                    advance_position(&rest[..pos], &mut line, &mut column);
                    i += pos;
                }
                None => break,
            }
            continue;
        }
        if c == '"' {
            let mut j = 1usize;
            let mut text = String::new();
            let mut closed = false;
            while j < rest.len() {
                let ch = rest[j..].chars().next().expect("string char");
                if ch == '"' {
                    j += ch.len_utf8();
                    closed = true;
                    break;
                }
                if ch == '\\' {
                    let Some(esc) = rest[j + 1..].chars().next() else {
                        let mut end_line = line;
                        let mut end_col = column;
                        advance_position(&rest[..j], &mut end_line, &mut end_col);
                        return Err(Diagnostic::lex(
                            "unterminated string escape",
                            Span {
                                start: start_pos,
                                end: Position {
                                    line: end_line,
                                    column: end_col,
                                    byte: i + j,
                                },
                            },
                        ));
                    };
                    let consumed = 1 + esc.len_utf8();
                    j += consumed;
                    match esc {
                        'n' => text.push('\n'),
                        'r' => text.push('\r'),
                        't' => text.push('\t'),
                        '"' => text.push('"'),
                        '\\' => text.push('\\'),
                        '0' => text.push('\0'),
                        other => {
                            let mut end_line = line;
                            let mut end_col = column;
                            advance_position(&rest[..j], &mut end_line, &mut end_col);
                            return Err(Diagnostic::lex(
                                format!("unknown escape \\{other}"),
                                Span {
                                    start: start_pos,
                                    end: Position {
                                        line: end_line,
                                        column: end_col,
                                        byte: i + j,
                                    },
                                },
                            ));
                        }
                    }
                } else {
                    text.push(ch);
                    j += ch.len_utf8();
                }
            }
            if !closed {
                return Err(Diagnostic::lex(
                    "unterminated string literal",
                    Span {
                        start: start_pos,
                        end: Position {
                            line,
                            column,
                            byte: i + rest.len(),
                        },
                    },
                ));
            }
            let mut end_line = line;
            let mut end_col = column;
            advance_position(&rest[..j], &mut end_line, &mut end_col);
            let span = Span {
                start: start_pos,
                end: Position {
                    line: end_line,
                    column: end_col,
                    byte: i + j,
                },
            };
            budget::tick().map_err(|e| if e.has_span() { e } else { e.with_span(span) })?;
            t.push(format!("\u{1}{text}"));
            spans.push(span);
            advance_position(&rest[..j], &mut line, &mut column);
            i += j;
            continue;
        }
        let pos_error = |msg: String, end: Position| {
            Diagnostic::lex(
                msg,
                Span {
                    start: start_pos,
                    end,
                },
            )
        };
        budget::tick().map_err(|e| {
            if e.has_span() {
                e
            } else {
                e.with_span(Span {
                    start: start_pos,
                    end: start_pos,
                })
            }
        })?;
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
            let mut end_line = line;
            let mut end_col = column;
            advance_position(&rest[..c.len_utf8()], &mut end_line, &mut end_col);
            return Err(pos_error(
                format!("unexpected token {rest}"),
                Position {
                    line: end_line,
                    column: end_col,
                    byte: i + c.len_utf8(),
                },
            ));
        };
        let mut end_line = line;
        let mut end_col = column;
        advance_position(&rest[..n], &mut end_line, &mut end_col);
        let span = Span {
            start: start_pos,
            end: Position {
                line: end_line,
                column: end_col,
                byte: i + n,
            },
        };
        t.push(rest[..n].to_string());
        spans.push(span);
        advance_position(&rest[..n], &mut line, &mut column);
        i += n;
    }
    let eof = Span {
        start: Position {
            line,
            column,
            byte: i,
        },
        end: Position {
            line,
            column,
            byte: i,
        },
    };
    Ok((t, spans, eof))
}
fn parse_module(src: &str) -> R<Module> {
    let (t, spans, eof) = lex_source(src)?;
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
        spans,
        eof,
        i: 0,
        types,
        aliases,
        nesting: 0,
    };
    match p.module() {
        Ok(mut module) => {
            module.span = if p.spans.is_empty() {
                eof
            } else {
                Span {
                    start: p.spans[0].start,
                    end: p.spans.last().expect("last span").end,
                }
            };
            Ok(module)
        }
        Err(m) => {
            let span = p.current_span();
            let m = m.coerce_kind(Kind::Syntax).with_span(span);
            Err(m.context(format!("token {}", p.i + 1)))
        }
    }
}
mod codegen;
mod imp;
mod worker;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OutputFormat {
    Text,
    Json,
}
impl OutputFormat {
    fn is_json(self) -> bool {
        matches!(self, Self::Json)
    }
}
#[derive(Clone)]
struct Options {
    command: String,
    path: String,
    z3: Option<String>,
    out: Option<String>,
    emit_verified: Option<String>,
    meta: Option<String>,
    limits: budget::Limits,
    stats: bool,
    format: OutputFormat,
}
impl Options {
    fn parse(args: &[String]) -> R<Self> {
        let usage = "axiom check|compile FILE [--z3 PATH] [--out PATH] [--time-ms N] [--memory-mb N] [--candidates N] [--steps N] [--nodes N] [--stats] [--format=text|json]";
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
            meta: None,
            limits: budget::Limits::default(),
            stats: false,
            format: OutputFormat::Text,
        };
        while let Some(k) = a.next() {
            match k.as_str() {
                "--no-synth" => {}
                "--stats" => o.stats = true,
                "--z3" => o.z3 = Some(a.next().ok_or(usage)?.clone()),
                "--out" => o.out = Some(a.next().ok_or(usage)?.clone()),
                "--emit-verified" => o.emit_verified = Some(a.next().ok_or(usage)?.clone()),
                "--meta" => o.meta = Some(a.next().ok_or(usage)?.clone()),
                "--format=json" => o.format = OutputFormat::Json,
                "--format=text" => o.format = OutputFormat::Text,
                "--format" => {
                    o.format = match a.next().ok_or(usage)?.as_str() {
                        "json" => OutputFormat::Json,
                        "text" => OutputFormat::Text,
                        _ => return Err(usage.into()),
                    }
                }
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
    let linked = modules::link_program(program)
        .map_err(|error| modules::annotate_program_error(error, program))?;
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
    if !options.format.is_json() {
        println!("compiled {entry} -> {out}");
    }
    Ok(())
}
fn locate_parent_error(mut diagnostic: Diagnostic, options: &Options) -> Diagnostic {
    diagnostic.set_file_if_missing(options.path.clone());
    let module = std::path::Path::new(&options.path)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module")
        .to_string();
    diagnostic.set_module_if_missing(module);
    if !diagnostic.has_span()
        && let Ok(source) = std::fs::read_to_string(&options.path)
    {
        diagnostic.set_span_if_missing(source_full_span(&source));
    }
    diagnostic
}
fn args_format_json(args: &[String]) -> bool {
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        if arg == "--format=json" {
            return true;
        }
        if arg == "--format=text" {
            return false;
        }
        if arg == "--format" {
            return iter.next().is_some_and(|value| value == "json");
        }
    }
    false
}
fn write_stdout_json(document: &str) {
    use std::io::Write as _;
    let mut out = std::io::stdout();
    let _ = out.write_all(document.as_bytes());
    let _ = out.write_all(b"\n");
    let _ = out.flush();
}
fn write_meta(path: &str, marker: Option<&str>, stats: &budget::Stats) -> R<()> {
    let marker = marker
        .unwrap_or("")
        .strip_prefix(ARTIFACT_MARKER)
        .unwrap_or(marker.unwrap_or(""))
        .replace('\n', " ");
    let phase = stats.phase.replace('\n', " ");
    let text = format!(
        "marker {}\nstats {} {} {} {} {}\nphase {}\n",
        marker, stats.candidates, stats.steps, stats.nodes, stats.calls, stats.elapsed_ms, phase
    );
    std::fs::write(path, text).map_err(|e| Diagnostic::new(Kind::Internal, e.to_string()))
}
fn read_meta(path: &str) -> R<(String, budget::Stats)> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| Diagnostic::new(Kind::Internal, e.to_string()))?;
    let mut marker = None;
    let mut stats = budget::Stats::default();
    for line in text.lines() {
        if let Some(value) = line.strip_prefix("marker ") {
            marker = Some(value.trim().to_string());
        } else if let Some(value) = line.strip_prefix("stats ") {
            let parts = value.split_whitespace().collect::<Vec<_>>();
            if parts.len() == 5 {
                stats.candidates = parts[0].parse().unwrap_or(0);
                stats.steps = parts[1].parse().unwrap_or(0);
                stats.nodes = parts[2].parse().unwrap_or(0);
                stats.calls = parts[3].parse().unwrap_or(0);
                stats.elapsed_ms = parts[4].parse().unwrap_or(0);
            }
        } else if let Some(value) = line.strip_prefix("phase ") {
            stats.phase = value.to_string();
        }
    }
    let marker = marker.filter(|m| !m.is_empty()).ok_or_else(|| {
        Diagnostic::new(
            Kind::Internal,
            "worker did not report verified artifact hash",
        )
    })?;
    Ok((marker, stats))
}
fn cli(mut args: Vec<String>, _json_mode: bool) -> R<()> {
    use std::io::BufRead;
    let is_worker = args.first().is_some_and(|s| s == "--worker");
    if is_worker {
        args.remove(0);
    }
    let mut options = Options::parse(&args)?;
    if !is_worker {
        if options.command == "compile" {
            let stamp = format!(
                "{}-{}",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_nanos())
                    .unwrap_or(0)
            );
            let artifact = std::env::temp_dir().join(format!("axiom-verified-{stamp}.txt"));
            let meta_path = options
                .format
                .is_json()
                .then(|| std::env::temp_dir().join(format!("axiom-meta-{stamp}.txt")));
            let mut worker_args = args.clone();
            worker_args.push("--emit-verified".into());
            worker_args.push(artifact.to_string_lossy().into_owned());
            if let Some(meta) = &meta_path {
                worker_args.push("--meta".into());
                worker_args.push(meta.to_string_lossy().into_owned());
            }
            let captured = match worker::supervise_capture(&worker_args, &options.limits) {
                Ok(captured) => captured,
                Err(e) => {
                    let _ = std::fs::remove_file(&artifact);
                    if let Some(meta) = &meta_path {
                        let _ = std::fs::remove_file(meta);
                    }
                    return Err(if options.format.is_json() {
                        locate_parent_error(e, &options)
                    } else {
                        e
                    });
                }
            };
            use std::io::Write as _;
            std::io::stderr()
                .write_all(&captured.stderr)
                .map_err(|e| e.to_string())?;
            if !captured.success {
                let _ = std::fs::remove_file(&artifact);
                if let Some(meta) = &meta_path {
                    let _ = std::fs::remove_file(meta);
                }
                if options.format.is_json() && !captured.stdout.is_empty() {
                    std::io::stdout()
                        .write_all(&captured.stdout)
                        .map_err(|e| e.to_string())?;
                    std::io::stdout().flush().map_err(|e| e.to_string())?;
                    std::process::exit(1);
                }
                let message = format!(
                    "verification worker failed ({}); no result accepted; memory cap {} MiB",
                    captured.status, options.limits.memory_mb
                );
                return Err(if options.format.is_json() {
                    Diagnostic::new(Kind::Internal, message)
                } else {
                    message.into()
                });
            }
            let mut expected_hash = None;
            let mut meta_stats = None;
            if let Some(meta_path) = &meta_path {
                let (marker, stats) = match read_meta(&meta_path.to_string_lossy()) {
                    Ok(value) => value,
                    Err(error) => {
                        let _ = std::fs::remove_file(&artifact);
                        let _ = std::fs::remove_file(meta_path);
                        return Err(error);
                    }
                };
                expected_hash = Some(marker);
                meta_stats = Some(stats);
            } else {
                let stdout = String::from_utf8_lossy(&captured.stdout);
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
            }
            let expected_hash = match expected_hash {
                Some(hash) => hash,
                None => {
                    let _ = std::fs::remove_file(&artifact);
                    if let Some(meta) = &meta_path {
                        let _ = std::fs::remove_file(meta);
                    }
                    return Err("worker did not report verified artifact hash".into());
                }
            };
            let artifact_bytes = match std::fs::read(&artifact) {
                Ok(bytes) => bytes,
                Err(e) => {
                    let _ = std::fs::remove_file(&artifact);
                    if let Some(meta) = &meta_path {
                        let _ = std::fs::remove_file(meta);
                    }
                    return Err(e.to_string().into());
                }
            };
            let _ = std::fs::remove_file(&artifact);
            if let Some(meta) = &meta_path {
                let _ = std::fs::remove_file(meta);
            }
            if sha256_hex(&artifact_bytes) != expected_hash {
                return Err("verified artifact hash mismatch; refusing to compile".into());
            }
            let (program, bodies) = modules::decode_artifact(&artifact_bytes)?;
            compile_from_artifact(&options, &program, &bodies)?;
            if options.format.is_json() {
                let budget_json = if options.stats {
                    meta_stats.as_ref().map(|s| s.json())
                } else {
                    None
                };
                let document = outcome::document("ok", &[], budget_json.as_deref());
                write_stdout_json(&document);
            }
            return Ok(());
        }
        if options.format.is_json() {
            let captured = worker::supervise_capture(&args, &options.limits)
                .map_err(|e| locate_parent_error(e, &options))?;
            use std::io::Write as _;
            std::io::stderr()
                .write_all(&captured.stderr)
                .map_err(|e| e.to_string())?;
            if !captured.stdout.is_empty() {
                std::io::stdout()
                    .write_all(&captured.stdout)
                    .map_err(|e| e.to_string())?;
                std::io::stdout().flush().map_err(|e| e.to_string())?;
                if !captured.success {
                    std::process::exit(1);
                }
                return Ok(());
            }
            if !captured.success {
                return Err(Diagnostic::new(
                    Kind::Internal,
                    format!(
                        "verification worker failed ({}); no result accepted; memory cap {} MiB",
                        captured.status, options.limits.memory_mb
                    ),
                ));
            }
            return Err(Diagnostic::new(
                Kind::Internal,
                "verification worker produced no JSON document",
            ));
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
        let loaded = modules::load_program(&options.path, source_limit)
            .map_err(|error| modules::annotate_root_error(error, &options.path))?;
        let linked = modules::link_program(&loaded)
            .map_err(|error| modules::annotate_program_error(error, &loaded))?;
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
    if options.format.is_json() {
        let stats = budget::stats();
        let budget_json = if options.stats {
            Some(stats.json())
        } else {
            None
        };
        match result {
            Ok((_lines, marker)) => {
                if let Some(meta) = &options.meta {
                    write_meta(meta, marker.as_deref(), &stats)?;
                }
                if options.emit_verified.is_none() {
                    let document = outcome::document("ok", &[], budget_json.as_deref());
                    write_stdout_json(&document);
                }
                return Ok(());
            }
            Err(error) => {
                let document = outcome::document("rejected", &[error], budget_json.as_deref());
                write_stdout_json(&document);
                std::process::exit(1);
            }
        }
    }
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
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let json_mode = args_format_json(&args);
    let want_stats = args.iter().any(|a| a == "--stats");
    if let Err(m) = cli(args, json_mode) {
        if json_mode {
            let budget = if want_stats {
                Some(budget::stats().json())
            } else {
                None
            };
            let document = outcome::document("rejected", &[m], budget.as_deref());
            write_stdout_json(&document);
        } else {
            eprintln!("error: {m}");
        }
        std::process::exit(1)
    }
}

#[cfg(test)]
mod tests;
