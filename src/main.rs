use num_bigint::BigInt as N;
use std::collections::{BTreeMap as Map, BTreeSet};
mod cli;
mod outcome;
use outcome::{Diagnostic, Kind, Position, Span};
type R<T> = Result<T, Diagnostic>;
type Env = Map<String, N>;
mod budget;
mod fmt;
mod guide;
mod incremental;
mod inspect;
mod modules;
mod proofs;
#[allow(dead_code)]
#[path = "protocol.rs"]
mod protocol_codec;
mod registry;
pub(crate) use cli::{args_format_json, sha256_hex, write_stdout_json};
use registry::{builtin_enums_map, builtin_records, builtin_records_map};
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ty {
    Bool,
    Int(Option<N>, Option<N>),
    Text,
    Bytes,
    Array(Box<Ty>),
    Slice(Box<Ty>),
    Record(String),
    Enum(String),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    List(Box<Ty>),
    Map(Box<Ty>, Box<Ty>),
    Set(Box<Ty>),
    Task(Box<Ty>),
    Channel(Box<Ty>),
    View(Box<Ty>),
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
pub(crate) fn is_index_op(op: &str) -> bool {
    op == "index" || op.starts_with("index#")
}

pub(crate) fn split_node_id(op: &str) -> (&str, Option<u64>) {
    if let Some((base, id)) = op.rsplit_once('#')
        && !base.is_empty()
        && !id.is_empty()
        && id.bytes().all(|b| b.is_ascii_digit())
        && let Ok(node_id) = id.parse::<u64>()
    {
        return (base, Some(node_id));
    }
    (op, None)
}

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
        match split_node_id(self.0.as_str()).0 {
            s if a.is_empty()
                && !s.starts_with('@')
                && !s.starts_with("record_new:")
                && !s.starts_with("enum_new:") =>
            {
                write!(f, "{s}")
            }
            "if" => write!(f, "(if {} then {} else {})", a[0], a[1], a[2]),
            s if is_index_op(s) => write!(f, "({}[{}])", a[0], a[1]),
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
#[derive(Clone, Debug, PartialEq)]
enum Stmt {
    Let {
        name: String,
        ty: Ty,
        init: E,
        mutable: bool,
    },
    Provide {
        bindings: Vec<(String, E)>,
        body: Vec<Stmt>,
    },
    Assign {
        name: String,
        value: E,
    },
    IndexAssign {
        array: String,
        index: E,
        value: E,
        node: u64,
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
    Assert(E, Span, u64),
    Return(Option<E>),
    Block(Vec<Stmt>),
    Break,
    Continue,
    Call {
        proc: String,
        args: Vec<E>,
        mode: CallMode,
    },
    Spawn {
        name: Option<String>,
        ty: Option<Ty>,
        mutable: bool,
        proc: String,
        args: Vec<E>,
    },
}
#[derive(Clone, Debug, PartialEq)]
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
#[derive(Clone, Debug)]
struct TestDecl {
    name: String,
    effects: Vec<String>,
    body: Vec<Stmt>,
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
    services: Vec<ServiceDecl>,
    tests: Vec<TestDecl>,
    concurrents: Vec<ConcurrentDecl>,
    span: Span,
}
#[derive(Clone, Debug)]
struct ServiceDecl {
    name: String,
    handler: String,
    key: Ty,
    loc: Box<Loc>,
}
#[derive(Clone, Debug)]
struct ConcurrentDecl {
    name: String,
    state: Ty,
    init: String,
    invariants: Vec<E>,
    terminal: Option<E>,
    tasks: Vec<TaskDecl>,
    abstract_ty: Option<Ty>,
    abstract_init: Option<String>,
    relation: Option<String>,
    liveness: Vec<LivenessDecl>,
    loc: Box<Loc>,
}
#[derive(Clone, Debug)]
struct TaskDecl {
    name: String,
    environment: bool,
    actions: Vec<ActionDecl>,
    rely: Option<E>,
    guarantee: Option<E>,
    loc: Box<Loc>,
}
#[derive(Clone, Debug)]
struct ActionDecl {
    func: String,
    maps: Option<String>,
    loc: Box<Loc>,
}
#[derive(Clone, Debug)]
struct LivenessDecl {
    name: String,
    from: E,
    to: E,
    measure: E,
    fairness: String,
    loc: Box<Loc>,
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
        .or_else(|| registry::find_builtin_enum(name))
}

fn find_record_decl(module: &Module, name: &str) -> Option<RecordDecl> {
    module
        .records
        .iter()
        .find(|r| r.name == name)
        .cloned()
        .or_else(|| builtin_records().into_iter().find(|r| r.name == name))
}
fn map_key_supported(ty: &Ty) -> bool {
    match ty {
        Ty::Bool | Ty::Int(..) | Ty::Text | Ty::Bytes | Ty::Record(_) | Ty::Enum(_) => true,
        Ty::Array(_) | Ty::Slice(_) => false,
        Ty::Option(inner) | Ty::List(inner) => map_key_supported(inner),
        Ty::Result(ok, err) => map_key_supported(ok) && map_key_supported(err),
        Ty::Map(key, value) => map_key_supported(key) && map_key_supported(value),
        Ty::Set(inner) => map_key_supported(inner),
        Ty::Task(_) | Ty::Channel(_) | Ty::View(_) => false,
    }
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
        if !ident(&s) || registry::is_reserved_word(&s) {
            return Err(format!("invalid name {s}").into());
        }
        Ok(s)
    }
    fn field_name(&mut self) -> R<String> {
        if self.peek() == "effects" {
            self.pop()?;
            return Ok("effects".into());
        }
        self.name()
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
        if s == "std" && self.peek() == "." {
            let mut name = "std".to_string();
            while self.take(".") {
                let segment = self.pop()?;
                if !ident(&segment) {
                    return Err(format!("invalid type name segment {segment}").into());
                }
                name.push('.');
                name.push_str(&segment);
            }
            return match name.as_str() {
                "std.test.CaptureConsole"
                | "std.test.MemFs"
                | "std.test.FixedClock"
                | "std.test.SeededRandom"
                | "std.test.MemoryScheduler"
                | "std.test.Network"
                | "std.test.ScriptedHost" => Ok(Ty::Record(name)),
                "std.test.HostResponse" => Ok(Ty::Record("HostResponse".into())),
                "std.test.HostCall" => Ok(Ty::Record("HostCall".into())),
                "std.test.HostOutcome" => Ok(Ty::Enum("HostOutcome".into())),
                _ => Err(format!("unknown type {name}").into()),
            };
        }
        if ident(&s) && self.take(".") {
            let name = self.name()?;
            return Ok(Ty::Record(format!("{s}.{name}")));
        }
        match s.as_str() {
            "view" => {
                let inner = self.ty()?;
                if matches!(inner, Ty::View(_)) {
                    return Err("nested view types are not supported".into());
                }
                Ok(Ty::View(Box::new(inner)))
            }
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
            "Bytes" => Ok(Ty::Bytes),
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
                if !map_key_supported(&key) {
                    return Err("Map key must support structural equality (no Array/Slice)".into());
                }
                Ok(Ty::Map(Box::new(key), Box::new(value)))
            }
            "Set" => {
                self.need("<")?;
                let inner = self.ty()?;
                self.need(">")?;
                if !matches!(inner, Ty::Bool | Ty::Int(..) | Ty::Text) {
                    return Err("Set element must be Bool, Integer or Text".into());
                }
                Ok(Ty::Set(Box::new(inner)))
            }
            "Task" => {
                self.need("<")?;
                let inner = self.ty()?;
                self.need(">")?;
                Ok(Ty::Task(Box::new(inner)))
            }
            "Channel" => {
                self.need("<")?;
                let inner = self.ty()?;
                self.need(">")?;
                Ok(Ty::Channel(Box::new(inner)))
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
                let field = self.field_name()?;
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
                let field = self.field_name()?;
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
        if s == "std" && self.peek() == "." {
            let mut name = "std".to_string();
            while self.take(".") {
                let segment = self.pop()?;
                if !ident(&segment) {
                    return Err(format!("invalid qualified name segment {segment}").into());
                }
                name.push('.');
                name.push_str(&segment);
            }
            let canonical = match name.as_str() {
                "std.test.HostResponse" => "HostResponse".to_string(),
                "std.test.HostCall" => "HostCall".to_string(),
                "std.test.HostOutcome" => "HostOutcome".to_string(),
                _ => name.clone(),
            };
            if self.peek() == "::" {
                return self.parse_enum_new(&canonical);
            }
            if canonical == "HostResponse" || canonical == "HostCall" {
                if self.record_literal_ahead() {
                    return self.parse_record_new(&canonical);
                }
            }
            if self.take("(") {
                return self.parse_call_expr(&name);
            }
            return Ok(leaf(&canonical));
        }
        match s {
            "(" => {
                let v = self.expr(0)?;
                self.need(")")?;
                Ok(v)
            }
            "if" => self.parse_if_expr(),
            "forall" | "exists" => self.parse_quantifier(s),
            "move" => {
                let name = self.name()?;
                Ok(e("move", vec![leaf(&name)]))
            }
            "match" => self.parse_match_expr(),
            "None" => Ok(e("option_none", vec![])),
            "Some" | "Ok" | "Err" if self.take("(") => self.parse_builtin_constructor(s),
            "-" | "not" => Ok(e(if s == "-" { "neg" } else { "not" }, vec![self.expr(6)?])),
            _ if s == "Some" || s == "Ok" || s == "Err" => {
                Err(format!("{s} expects one argument").into())
            }
            _ if is_reserved_keyword(s)
                && !matches!(s, "true" | "false" | "result" | "old" | "length") =>
            {
                Err(format!("bad expression {s}").into())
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
                let field = self.field_name()?;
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
        let index = self.i;
        let s = self.pop()?;
        let span = self.spans.get(index).copied().unwrap_or(self.eof);
        let x = self.parse_primary(&s).map_err(|e| e.with_span(span))?;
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
    fn clause_name(&mut self) -> R<String> {
        let s = self.pop()?;
        if !ident(&s) {
            return Err(format!("invalid clause {s}").into());
        }
        Ok(s)
    }
    fn parse_concurrent_task(&mut self) -> R<TaskDecl> {
        let decl_start = self.i - 1;
        let name = self.name()?;
        self.need("{")?;
        let mut environment = false;
        let mut actions = vec![];
        let mut rely = None;
        let mut guarantee = None;
        loop {
            if self.take("}") {
                break;
            }
            let clause_start = self.i;
            let clause = self.clause_name()?;
            match clause.as_str() {
                "action" => {
                    self.need(":")?;
                    let func = self.name()?;
                    let mut maps = None;
                    if self.take("maps") {
                        maps = Some(self.name()?);
                    }
                    actions.push(ActionDecl {
                        func,
                        maps,
                        loc: Box::new(Loc::named(self.span_since(clause_start), &name)),
                    });
                }
                "rely" => {
                    if rely.is_some() {
                        return Err("duplicate task rely".into());
                    }
                    self.need(":")?;
                    rely = Some(self.expr(0)?);
                }
                "guarantee" => {
                    if guarantee.is_some() {
                        return Err("duplicate task guarantee".into());
                    }
                    self.need(":")?;
                    guarantee = Some(self.expr(0)?);
                }
                "environment" => {
                    self.need(":")?;
                    if self.take("true") {
                        environment = true;
                    } else if self.take("false") {
                        environment = false;
                    } else {
                        return Err("environment expects true or false".into());
                    }
                }
                _ => return Err(format!("unknown task clause {clause}").into()),
            }
            let _ = self.take(";");
            let _ = self.take(",");
        }
        Ok(TaskDecl {
            name,
            environment,
            actions,
            rely,
            guarantee,
            loc: Box::new(Loc::named(self.span_since(decl_start), "task")),
        })
    }
    fn parse_concurrent_liveness(&mut self) -> R<LivenessDecl> {
        let decl_start = self.i - 1;
        let name = self.name()?;
        self.need("{")?;
        let mut from = None;
        let mut to = None;
        let mut measure = None;
        let mut fairness = None;
        loop {
            if self.take("}") {
                break;
            }
            let clause = self.clause_name()?;
            match clause.as_str() {
                "from" => {
                    self.need(":")?;
                    from = Some(self.expr(0)?);
                }
                "to" => {
                    self.need(":")?;
                    to = Some(self.expr(0)?);
                }
                "measure" => {
                    self.need(":")?;
                    measure = Some(self.expr(0)?);
                }
                "fairness" => {
                    self.need(":")?;
                    let _ = self.take("task");
                    fairness = Some(self.name()?);
                }
                _ => return Err(format!("unknown liveness clause {clause}").into()),
            }
            let _ = self.take(";");
            let _ = self.take(",");
        }
        Ok(LivenessDecl {
            name,
            from: from.ok_or("liveness requires from: expr")?,
            to: to.ok_or("liveness requires to: expr")?,
            measure: measure.ok_or("liveness requires measure: expr")?,
            fairness: fairness.ok_or("liveness requires fairness: task")?,
            loc: Box::new(Loc::named(self.span_since(decl_start), "liveness")),
        })
    }
    fn parse_concurrent(&mut self, decl_start: usize) -> R<ConcurrentDecl> {
        let name = self.name()?;
        self.need("{")?;
        let mut state: Option<Ty> = None;
        let mut init: Option<String> = None;
        let mut invariants = vec![];
        let mut terminal = None;
        let mut tasks = vec![];
        let mut abstract_ty = None;
        let mut abstract_init = None;
        let mut relation = None;
        let mut liveness = vec![];
        loop {
            if self.take("}") {
                break;
            }
            let clause = self.clause_name()?;
            match clause.as_str() {
                "state" => {
                    if state.is_some() {
                        return Err("duplicate concurrent state".into());
                    }
                    self.need(":")?;
                    state = Some(self.ty()?);
                }
                "init" => {
                    if init.is_some() {
                        return Err("duplicate concurrent init".into());
                    }
                    self.need(":")?;
                    init = Some(self.name()?);
                }
                "invariant" => {
                    self.need(":")?;
                    invariants.push(self.expr(0)?);
                }
                "terminal" => {
                    if terminal.is_some() {
                        return Err("duplicate concurrent terminal".into());
                    }
                    self.need(":")?;
                    terminal = Some(self.expr(0)?);
                }
                "task" => {
                    tasks.push(self.parse_concurrent_task()?);
                }
                "abstract" => {
                    if abstract_ty.is_some() {
                        return Err("duplicate concurrent abstract".into());
                    }
                    self.need(":")?;
                    abstract_ty = Some(self.ty()?);
                }
                "abstract_init" => {
                    if abstract_init.is_some() {
                        return Err("duplicate concurrent abstract_init".into());
                    }
                    self.need(":")?;
                    abstract_init = Some(self.name()?);
                }
                "relation" => {
                    if relation.is_some() {
                        return Err("duplicate concurrent relation".into());
                    }
                    self.need(":")?;
                    relation = Some(self.name()?);
                }
                "liveness" => {
                    liveness.push(self.parse_concurrent_liveness()?);
                }
                _ => return Err(format!("unknown concurrent clause {clause}").into()),
            }
            let _ = self.take(";");
            let _ = self.take(",");
        }
        Ok(ConcurrentDecl {
            name,
            state: state.ok_or("concurrent requires state: type")?,
            init: init.ok_or("concurrent requires init: name")?,
            invariants,
            terminal,
            tasks,
            abstract_ty,
            abstract_init,
            relation,
            liveness,
            loc: Box::new(Loc::named(self.span_since(decl_start), "concurrent")),
        })
    }
    fn parse_spawn_args(&mut self) -> R<(String, Vec<E>)> {
        let proc = self.name()?;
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
        self.need(";")?;
        Ok((proc, args))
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
        if self.take("spawn") {
            let (proc, args) = self.parse_spawn_args()?;
            return Ok(Stmt::Spawn {
                name: Some(name),
                ty: Some(ty),
                mutable,
                proc,
                args,
            });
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
        if self.take("provide") {
            self.need("{")?;
            let mut bindings = vec![];
            if !self.take("}") {
                loop {
                    let effect = self.name()?;
                    self.need("=>")?;
                    let provider = self.expr(0)?;
                    bindings.push((effect, provider));
                    if self.take("}") {
                        break;
                    }
                    self.need(",")?;
                    if self.take("}") {
                        break;
                    }
                }
            }
            let body = self.parse_block()?;
            return Ok(Stmt::Provide { bindings, body });
        }
        if self.take("assert") {
            let start = self.i - 1;
            let cond = self.expr(0)?;
            self.need(";")?;
            return Ok(Stmt::Assert(cond, self.span_since(start), 0));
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
        if self.take("spawn") {
            let (proc, args) = self.parse_spawn_args()?;
            return Ok(Stmt::Spawn {
                name: None,
                ty: None,
                mutable: false,
                proc,
                args,
            });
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
                node: 0,
            });
        }
        Err(format!("expected assignment to {name}").into())
    }
    fn module_with_recovery(&mut self, recover: bool) -> R<(Module, Vec<Diagnostic>)> {
        let mut module = Module::default();
        let mut entry_seen = false;
        let mut errors = Vec::new();
        while !self.peek().is_empty() {
            let decl_start = self.i;
            let item: R<()> = (|| {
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
                    return Ok(());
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
                    return Ok(());
                }
                if self.take("test") {
                    let raw_name = self.pop()?;
                    let name = raw_name
                        .strip_prefix('\u{1}')
                        .ok_or("test name must be a string literal")?
                        .to_string();
                    if name.is_empty() {
                        return Err("test name must not be empty".into());
                    }
                    if module.tests.iter().any(|t| t.name == name) {
                        return Err(format!("duplicate test {name}").into());
                    }
                    let mut effects = vec![];
                    if self.take("effects") {
                        self.parse_names(&mut effects)?;
                    }
                    let body = self.parse_block()?;
                    let loc = Box::new(Loc::named(self.span_since(decl_start), &name));
                    module.tests.push(TestDecl {
                        name,
                        effects,
                        body,
                        loc,
                    });
                    return Ok(());
                }
                if self.take("service") {
                    let name = self.name()?;
                    if module.imports.iter().any(|i| i.alias == name)
                        || self.types.contains_key(&name)
                        || module.funs.iter().any(|f| f.name == name)
                        || module.procs.iter().any(|p| p.name == name)
                        || module.records.iter().any(|r| r.name == name)
                        || module.enums.iter().any(|e| e.name == name)
                        || module.consts.iter().any(|c| c.name == name)
                        || module.services.iter().any(|s| s.name == name)
                    {
                        return Err(format!("duplicate {name}").into());
                    }
                    self.need("{")?;
                    let mut handler: Option<String> = None;
                    let mut key: Option<Ty> = None;
                    loop {
                        if self.take("}") {
                            break;
                        }
                        let field = self.name()?;
                        self.need(":")?;
                        match field.as_str() {
                            "handler" => {
                                if handler.is_some() {
                                    return Err("duplicate service handler".into());
                                }
                                handler = Some(self.name()?);
                            }
                            "key" => {
                                if key.is_some() {
                                    return Err("duplicate service key".into());
                                }
                                key = Some(self.ty()?);
                            }
                            _ => return Err(format!("unknown service field {field}").into()),
                        }
                        let _ = self.take(",");
                        let _ = self.take(";");
                    }
                    let handler = handler.ok_or("service requires handler: NAME")?;
                    let key = key.ok_or("service requires key: TYPE")?;
                    let loc = Box::new(Loc::named(self.span_since(decl_start), &name));
                    module.services.push(ServiceDecl {
                        name,
                        handler,
                        key,
                        loc,
                    });
                    return Ok(());
                }
                if self.peek() == "concurrent" {
                    let decl_start = self.i;
                    self.i += 1;
                    let saved = self.i;
                    let candidate = self.name()?;
                    self.i = saved;
                    if module.imports.iter().any(|i| i.alias == candidate)
                        || self.types.contains_key(&candidate)
                        || module.funs.iter().any(|f| f.name == candidate)
                        || module.procs.iter().any(|p| p.name == candidate)
                        || module.records.iter().any(|r| r.name == candidate)
                        || module.enums.iter().any(|e| e.name == candidate)
                        || module.consts.iter().any(|c| c.name == candidate)
                        || module.services.iter().any(|s| s.name == candidate)
                        || module.concurrents.iter().any(|c| c.name == candidate)
                    {
                        return Err(format!("duplicate {candidate}").into());
                    }
                    let decl = self.parse_concurrent(decl_start)?;
                    module.concurrents.push(decl);
                    return Ok(());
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
                        let field = self.field_name()?;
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
                    return Ok(());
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
                    return Ok(());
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
                    return Ok(());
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
                    return Ok(());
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
                Ok(())
            })();
            match item {
                Ok(()) => {}
                Err(error) => {
                    if !recover {
                        return Err(error);
                    }
                    if matches!(error.kind, Kind::Budget | Kind::Internal) {
                        return Err(error);
                    }
                    let original_span = error.span();
                    let span = original_span.unwrap_or_else(|| self.current_span());
                    let diagnostic = error
                        .coerce_kind(Kind::Syntax)
                        .with_span(span)
                        .context(format!("token {}", self.i + 1));
                    errors.push(diagnostic);
                    if let Some(span) = original_span
                        && let Some(index) = self
                            .spans
                            .iter()
                            .position(|item| item.start.byte == span.start.byte)
                        && index < self.i
                        && is_item_start(&self.t[index])
                    {
                        self.i = index;
                    }
                    self.recover_item(decl_start);
                }
            }
        }
        if errors.is_empty()
            && module.funs.is_empty()
            && module.procs.is_empty()
            && module.consts.is_empty()
            && module.records.is_empty()
            && module.enums.is_empty()
            && module.aliases.is_empty()
            && module.imports.is_empty()
            && module.services.is_empty()
            && module.tests.is_empty()
        {
            return Err("no functions".into());
        }
        Ok((module, errors))
    }
    fn recover_item(&mut self, decl_start: usize) {
        if self.i < self.t.len() && !(self.i > decl_start && is_item_start(&self.t[self.i])) {
            self.i += 1;
        }
        while self.i < self.t.len() && !is_item_start(&self.t[self.i]) {
            self.i += 1;
        }
    }
}
fn ident(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}
fn is_item_start(token: &str) -> bool {
    matches!(
        token,
        "import"
            | "const"
            | "service"
            | "entry"
            | "extern"
            | "record"
            | "enum"
            | "type"
            | "fn"
            | "proc"
            | "test"
            | "concurrent"
    )
}
fn is_reserved_keyword(s: &str) -> bool {
    "fn proc type entry extern Array Integer Bool Text String Bytes Slice Option Result Set Task Channel true false if then else not and or in result require requires ensure ensures var let while invariant decreases assert return reads modifies effects forall exists old length call break continue record enum match import as const test provide concurrent spawn view move"
        .split_whitespace()
        .any(|w| w == s)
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
        Ty::Bytes => "Bytes".into(),
        Ty::Array(inner) => format!("Array({})", encode_ty(inner)),
        Ty::Slice(inner) => format!("Slice({})", encode_ty(inner)),
        Ty::Record(name) => format!("Record({name})"),
        Ty::Enum(name) => format!("Enum({name})"),
        Ty::Option(inner) => format!("Option({})", encode_ty(inner)),
        Ty::Result(ok, err) => format!("Result({},{})", encode_ty(ok), encode_ty(err)),
        Ty::List(inner) => format!("List({})", encode_ty(inner)),
        Ty::Map(key, value) => format!("Map({},{})", encode_ty(key), encode_ty(value)),
        Ty::Set(inner) => format!("Set({})", encode_ty(inner)),
        Ty::Task(inner) => format!("Task({})", encode_ty(inner)),
        Ty::Channel(inner) => format!("Channel({})", encode_ty(inner)),
        Ty::View(inner) => format!("View({})", encode_ty(inner)),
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
        if rest.starts_with("View(") {
            *pos += 5;
            let inner = parse(input, pos)?;
            if !input[*pos..].starts_with(')') {
                return Err("malformed encoded type".into());
            }
            *pos += 1;
            return Ok(Ty::View(Box::new(inner)));
        }
        if rest.starts_with("Bytes") {
            *pos += 5;
            return Ok(Ty::Bytes);
        }
        for (prefix, kind) in [
            ("Array(", 0u8),
            ("Slice(", 1),
            ("Option(", 2),
            ("List(", 3),
            ("Set(", 4),
            ("Task(", 5),
            ("Channel(", 6),
        ] {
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
                    3 => Ty::List(inner),
                    4 => Ty::Set(inner),
                    5 => Ty::Task(inner),
                    _ => Ty::Channel(inner),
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
type LexModeResult = (Vec<String>, Vec<Span>, Span, Vec<Diagnostic>);

fn lex_source_mode(src: &str, recover: bool) -> R<LexModeResult> {
    budget::source(src.len()).map_err(|e| {
        if e.has_span() {
            e
        } else {
            e.with_span(source_full_span(src))
        }
    })?;
    let mut t = vec![];
    let mut spans = vec![];
    let mut errors = Vec::new();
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
                None => {
                    advance_position(rest, &mut line, &mut column);
                    i += rest.len();
                    break;
                }
            }
            continue;
        }
        if c == '"' {
            let mut j = 1usize;
            let mut text = String::new();
            let mut closed = false;
            let mut unterminated_escape = false;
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
                        let diagnostic = Diagnostic::lex(
                            "unterminated string escape",
                            Span {
                                start: start_pos,
                                end: Position {
                                    line: end_line,
                                    column: end_col,
                                    byte: i + j,
                                },
                            },
                        );
                        if !recover {
                            return Err(diagnostic);
                        }
                        errors.push(diagnostic);
                        unterminated_escape = true;
                        j = rest.len();
                        break;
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
                            let diagnostic = Diagnostic::lex(
                                format!("unknown escape \\{other}"),
                                Span {
                                    start: start_pos,
                                    end: Position {
                                        line: end_line,
                                        column: end_col,
                                        byte: i + j,
                                    },
                                },
                            );
                            if !recover {
                                return Err(diagnostic);
                            }
                            errors.push(diagnostic);
                            text.push(other);
                        }
                    }
                } else {
                    text.push(ch);
                    j += ch.len_utf8();
                }
            }
            if !closed {
                if unterminated_escape {
                    advance_position(rest, &mut line, &mut column);
                    i += rest.len();
                    break;
                }
                let diagnostic = Diagnostic::lex(
                    "unterminated string literal",
                    Span {
                        start: start_pos,
                        end: Position {
                            line,
                            column,
                            byte: i + rest.len(),
                        },
                    },
                );
                if !recover {
                    return Err(diagnostic);
                }
                errors.push(diagnostic);
                advance_position(rest, &mut line, &mut column);
                i += rest.len();
                break;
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
            let diagnostic = pos_error(
                format!("unexpected token {rest}"),
                Position {
                    line: end_line,
                    column: end_col,
                    byte: i + c.len_utf8(),
                },
            );
            if !recover {
                return Err(diagnostic);
            }
            errors.push(diagnostic);
            advance_position(&rest[..c.len_utf8()], &mut line, &mut column);
            i += c.len_utf8();
            continue;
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
    Ok((t, spans, eof, errors))
}
fn parse_module(src: &str) -> R<Module> {
    parse_module_mode(src, false).map(|(module, _)| module)
}

fn parse_module_mode(src: &str, recover: bool) -> R<(Module, Vec<Diagnostic>)> {
    let (t, spans, eof, lex_errors) = lex_source_mode(src, recover)?;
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
    types.insert("HostOutcome".into(), Ty::Enum("HostOutcome".into()));
    types.insert("NetworkError".into(), Ty::Enum("NetworkError".into()));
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
    match p.module_with_recovery(recover) {
        Ok((mut module, parser_errors)) => {
            module.span = if p.spans.is_empty() {
                eof
            } else {
                Span {
                    start: p.spans[0].start,
                    end: p.spans.last().expect("last span").end,
                }
            };
            let mut errors = lex_errors;
            errors.extend(parser_errors);
            Ok((module, errors))
        }
        Err(m) => {
            let span = p.current_span();
            let m = m.coerce_kind(Kind::Syntax).with_span(span);
            Err(m.context(format!("token {}", p.i + 1)))
        }
    }
}

fn parse_module_all(src: &str) -> (Module, Vec<Diagnostic>) {
    match parse_module_mode(src, true) {
        Ok(result) => result,
        Err(error) => {
            let span = error
                .span()
                .filter(|span| !span.is_empty())
                .unwrap_or_else(|| source_full_span(src));
            let module = Module {
                span: source_full_span(src),
                ..Default::default()
            };
            (module, vec![error.with_span(span)])
        }
    }
}
mod codegen;
mod imp;
mod ownership;
mod testing;
mod worker;

fn main() {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    // Recursive AST traversal in the debug compiler (typechecking long boolean
    // chains, code generation, test input generation) exceeds Windows' default
    // 1 MiB main-thread stack. Run every command on a dedicated stack; this is
    // the same approach as verify::run for symbolic execution.
    let handle = std::thread::Builder::new()
        .name("axiom-main".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(move || cli::main(args));
    let code = match handle {
        Ok(handle) => match handle.join() {
            Ok(code) => code,
            Err(payload) => std::panic::resume_unwind(payload),
        },
        Err(error) => {
            eprintln!("error: cannot start compiler thread: {error}");
            4
        }
    };
    std::process::exit(code);
}

#[cfg(test)]
mod tests;
