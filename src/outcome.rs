//! Machine-readable verification decisions. Message text never selects a branch.
use super::{Env, N};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Position {
    pub line: u32,
    pub column: u32,
    pub byte: usize,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Span {
    pub start: Position,
    pub end: Position,
}

impl Span {
    pub fn is_empty(&self) -> bool {
        self.start.line == 0 && self.end.line == 0 && self.start.byte == 0 && self.end.byte == 0
    }
    pub fn or(self, fallback: Span) -> Span {
        if self.is_empty() { fallback } else { self }
    }
    pub fn merge(self, other: Span) -> Span {
        if self.is_empty() {
            other
        } else if other.is_empty() {
            self
        } else {
            Span {
                start: self.start,
                end: other.end,
            }
        }
    }
    fn json(&self) -> String {
        format!(
            "{{\"start\":{{\"line\":{},\"column\":{},\"byte\":{}}},\"end\":{{\"line\":{},\"column\":{},\"byte\":{}}}}}",
            self.start.line,
            self.start.column,
            self.start.byte,
            self.end.line,
            self.end.column,
            self.end.byte
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Obligation {
    Precondition,
    Postcondition,
    Invariant,
    LoopInvariant,
    Decreases,
    Assertion,
    Call,
    Definedness,
    Domain,
    Other(String),
}

impl Obligation {
    pub fn name(&self) -> String {
        match self {
            Self::Precondition => "Precondition".into(),
            Self::Postcondition => "Postcondition".into(),
            Self::Invariant => "Invariant".into(),
            Self::LoopInvariant => "LoopInvariant".into(),
            Self::Decreases => "Decreases".into(),
            Self::Assertion => "Assertion".into(),
            Self::Call => "Call".into(),
            Self::Definedness => "Definedness".into(),
            Self::Domain => "Domain".into(),
            Self::Other(s) => s.clone(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    pub obligation: Obligation,
    pub inputs: Env,
    pub outputs: Vec<N>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    InvalidInput,
    TestInput,
    Lex,
    Syntax,
    Type,
    Module,
    Refuted(Box<Counterexample>),
    NotApplicable,
    Unknown,
    Budget,
    Internal,
    UnknownSymbol,
}

impl Kind {
    pub fn code(&self) -> &'static str {
        match self {
            Self::Lex => "AX1000",
            Self::Syntax => "AX1001",
            Self::Type => "AX2001",
            Self::Module => "AX3001",
            Self::Refuted(_) => "AX4101",
            Self::Unknown => "AX4102",
            Self::Budget => "AX4103",
            Self::NotApplicable => "AX4104",
            Self::InvalidInput => "AX5001",
            Self::TestInput => "AX5201",
            Self::Internal => "AX5000",
            Self::UnknownSymbol => "AX5202",
        }
    }
    pub fn name(&self) -> &'static str {
        match self {
            Self::InvalidInput | Self::TestInput | Self::UnknownSymbol => "InvalidInput",
            Self::Lex | Self::Syntax => "Syntax",
            Self::Type => "Type",
            Self::Module => "Module",
            Self::Refuted(_) => "Refuted",
            Self::NotApplicable => "NotApplicable",
            Self::Unknown => "Unknown",
            Self::Budget => "Budget",
            Self::Internal => "Internal",
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Details {
    pub file: Option<String>,
    pub module: Option<String>,
    pub span: Option<Span>,
    pub symbol: Option<String>,
    pub obligation: Option<Obligation>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub kind: Kind,
    pub code: &'static str,
    pub message: Box<str>,
    context: Option<Box<[String]>>,
    pub details: Option<Box<Details>>,
}

impl Diagnostic {
    pub fn new(kind: Kind, message: impl Into<String>) -> Self {
        let code = kind.code();
        Self {
            kind,
            code,
            message: message.into().into_boxed_str(),
            context: None,
            details: None,
        }
    }
    pub fn exit_code(&self) -> i32 {
        match self.kind {
            Kind::UnknownSymbol => 2,
            _ => 1,
        }
    }
    pub fn context(mut self, s: impl Into<String>) -> Self {
        let mut items = self.context.take().map(Vec::from).unwrap_or_default();
        items.push(s.into());
        self.context = Some(items.into_boxed_slice());
        self
    }
    pub fn context_items(&self) -> &[String] {
        self.context.as_deref().unwrap_or(&[])
    }
    pub fn budget(resource: impl Into<String>) -> Self {
        let resource = resource.into();
        Self::new(
            Kind::Budget,
            format!("BUDGET_EXHAUSTED: {resource}; obligation remains unproved"),
        )
    }
    pub fn lex(message: impl Into<String>, span: Span) -> Self {
        Self::new(Kind::Lex, message).with_span(span)
    }
    pub fn module(message: impl Into<String>) -> Self {
        Self::new(Kind::Module, message)
    }
    pub fn set_kind(&mut self, kind: Kind) {
        self.code = kind.code();
        self.kind = kind;
    }
    pub fn coerce_kind(mut self, kind: Kind) -> Self {
        if matches!(self.kind, Kind::InvalidInput) {
            self.set_kind(kind);
        }
        self
    }
    fn details_mut(&mut self) -> &mut Details {
        self.details
            .get_or_insert_with(|| Box::new(Details::default()))
    }
    pub fn file(&self) -> Option<&str> {
        self.details.as_ref().and_then(|d| d.file.as_deref())
    }
    pub fn module_name(&self) -> Option<&str> {
        self.details.as_ref().and_then(|d| d.module.as_deref())
    }
    pub fn span(&self) -> Option<Span> {
        self.details.as_ref().and_then(|d| d.span)
    }
    pub fn has_span(&self) -> bool {
        self.span().is_some()
    }
    pub fn symbol(&self) -> Option<&str> {
        self.details.as_ref().and_then(|d| d.symbol.as_deref())
    }
    pub fn obligation(&self) -> Option<&Obligation> {
        self.details.as_ref().and_then(|d| d.obligation.as_ref())
    }
    pub fn set_file_if_missing(&mut self, file: impl Into<String>) {
        let details = self.details_mut();
        if details.file.is_none() {
            details.file = Some(file.into());
        }
    }
    pub fn set_module_if_missing(&mut self, module: impl Into<String>) {
        let details = self.details_mut();
        if details.module.is_none() {
            details.module = Some(module.into());
        }
    }
    pub fn set_span_if_missing(&mut self, span: Span) {
        if !span.is_empty() {
            let details = self.details_mut();
            if details.span.is_none() {
                details.span = Some(span);
            }
        }
    }
    pub fn with_span(mut self, span: Span) -> Self {
        self.set_span_if_missing(span);
        self
    }
    pub fn with_origin(mut self, file: impl Into<String>, module: impl Into<String>) -> Self {
        self.set_file_if_missing(file);
        self.set_module_if_missing(module);
        self
    }
    pub fn with_symbol(mut self, symbol: impl Into<String>) -> Self {
        let details = self.details_mut();
        if details.symbol.is_none() {
            details.symbol = Some(symbol.into());
        }
        self
    }
    pub fn with_obligation(mut self, obligation: Obligation) -> Self {
        let details = self.details_mut();
        if details.obligation.is_none() {
            details.obligation = Some(obligation);
        }
        self
    }
    pub fn json(&self) -> String {
        let span = self
            .span()
            .map(|s| s.json())
            .unwrap_or_else(|| "null".to_string());
        let file = self
            .file()
            .map(json_string)
            .unwrap_or_else(|| "null".to_string());
        let module = self
            .module_name()
            .map(json_string)
            .unwrap_or_else(|| "null".to_string());
        let symbol = self
            .symbol()
            .map(json_string)
            .unwrap_or_else(|| "null".to_string());
        let obligation = self
            .obligation()
            .or(match &self.kind {
                Kind::Refuted(c) => Some(&c.obligation),
                _ => None,
            })
            .map(|o| json_string(&o.name()))
            .unwrap_or_else(|| "null".to_string());
        let counterexample = match &self.kind {
            Kind::Refuted(c) => {
                let inputs = c
                    .inputs
                    .iter()
                    .map(|(k, v)| format!("{}:{}", json_string(k), json_string(&v.to_string())))
                    .collect::<Vec<_>>()
                    .join(",");
                let mut outputs = String::from("{");
                if c.outputs.len() == 1 {
                    outputs.push_str(&format!(
                        "\"result\":{}",
                        json_string(&c.outputs[0].to_string())
                    ));
                } else {
                    for (i, v) in c.outputs.iter().enumerate() {
                        if i > 0 {
                            outputs.push(',');
                        }
                        outputs.push_str(&format!(
                            "{}:{}",
                            json_string(&format!("result{}", i + 1)),
                            json_string(&v.to_string())
                        ));
                    }
                }
                outputs.push('}');
                format!("{{\"inputs\":{{{inputs}}},\"outputs\":{outputs}}}")
            }
            _ => "null".to_string(),
        };
        let context = self
            .context_items()
            .iter()
            .map(|c| json_string(c))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "{{\"code\":{},\"kind\":{},\"severity\":\"error\",\"message\":{},\"file\":{},\"module\":{},\"span\":{},\"symbol\":{},\"obligation\":{},\"counterexample\":{},\"context\":[{}]}}",
            json_string(self.code),
            json_string(self.kind.name()),
            json_string(&self.message),
            file,
            module,
            span,
            symbol,
            obligation,
            counterexample,
            context
        )
    }
}

pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

pub fn json_string(s: &str) -> String {
    format!("\"{}\"", json_escape(s))
}

/// Additive `cache` object of the `axiom.diagnostics.v1` report.
/// Present only when proof-cache accounting applies to the run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CacheReport {
    pub enabled: bool,
    pub hits: u64,
    pub misses: u64,
    pub writes: u64,
    pub reused_refuted: u64,
    pub verified_hits: u64,
}

impl CacheReport {
    pub fn json(&self) -> String {
        format!(
            "{{\"enabled\":{},\"hits\":{},\"misses\":{},\"writes\":{},\"reused_refuted\":{},\"verified_hits\":{}}}",
            self.enabled,
            self.hits,
            self.misses,
            self.writes,
            self.reused_refuted,
            self.verified_hits
        )
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ElisionMode {
    #[default]
    Guards,
    /// Reserved for the `--release` compile slice (check-elision S1–S3).
    #[allow(dead_code)]
    Release,
}

impl ElisionMode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Guards => "guards",
            Self::Release => "release",
        }
    }
}

/// Additive `elision` object of the `axiom.diagnostics.v1` report.
/// Present only in reports where guard-elision statistics apply.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElisionReport {
    pub mode: ElisionMode,
    pub guards_total: u64,
    pub guards_elided: u64,
    pub by_kind: BTreeMap<String, u64>,
    pub proofs_digest: String,
}

impl Default for ElisionReport {
    fn default() -> Self {
        Self {
            mode: ElisionMode::Guards,
            guards_total: 0,
            guards_elided: 0,
            by_kind: BTreeMap::new(),
            proofs_digest: String::new(),
        }
    }
}

impl ElisionReport {
    pub fn json(&self) -> String {
        let by_kind = self
            .by_kind
            .iter()
            .map(|(kind, count)| format!("{}:{}", json_string(kind), count))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "{{\"mode\":{},\"guards_total\":{},\"guards_elided\":{},\"by_kind\":{{{}}},\"proofs_digest\":{}}}",
            json_string(self.mode.as_str()),
            self.guards_total,
            self.guards_elided,
            by_kind,
            json_string(&self.proofs_digest)
        )
    }
}

/// Additive `selection` object for targeted checks and `--changed`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SelectionReport {
    pub changed_only: bool,
    pub baseline: Option<String>,
    pub selected: Vec<String>,
    pub reused: Vec<String>,
    pub warning: Option<String>,
}

impl SelectionReport {
    pub fn json(&self) -> String {
        let list = |items: &[String]| {
            items
                .iter()
                .map(|item| json_string(item))
                .collect::<Vec<_>>()
                .join(",")
        };
        let baseline = self
            .baseline
            .as_deref()
            .map(json_string)
            .unwrap_or_else(|| "null".to_string());
        let warning = self
            .warning
            .as_deref()
            .map(json_string)
            .unwrap_or_else(|| "null".to_string());
        format!(
            "{{\"changed_only\":{},\"baseline\":{},\"selected\":[{}],\"reused\":[{}],\"warning\":{}}}",
            self.changed_only,
            baseline,
            list(&self.selected),
            list(&self.reused),
            warning
        )
    }
}

/// Optional additive top-level objects of an `axiom.diagnostics.v1` document.
/// Omitted fields leave the existing schema bytes unchanged.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReportExtras<'a> {
    pub cache: Option<&'a CacheReport>,
    pub selection: Option<&'a SelectionReport>,
    pub elision: Option<&'a ElisionReport>,
}

pub fn document(status: &str, diagnostics: &[Diagnostic], budget: Option<&str>) -> String {
    document_with(status, diagnostics, budget, &ReportExtras::default())
}

pub fn document_with(
    status: &str,
    diagnostics: &[Diagnostic],
    budget: Option<&str>,
    extras: &ReportExtras<'_>,
) -> String {
    let diagnostics = diagnostics
        .iter()
        .map(Diagnostic::json)
        .collect::<Vec<_>>()
        .join(",");
    let mut out = format!(
        "{{\"schema\":\"axiom.diagnostics.v1\",\"status\":{},\"diagnostics\":[{}]",
        json_string(status),
        diagnostics
    );
    if let Some(budget) = budget {
        out.push_str(",\"budget\":");
        out.push_str(budget);
    }
    if let Some(cache) = extras.cache {
        out.push_str(",\"cache\":");
        out.push_str(&cache.json());
    }
    if let Some(selection) = extras.selection {
        out.push_str(",\"selection\":");
        out.push_str(&selection.json());
    }
    if let Some(elision) = extras.elision {
        out.push_str(",\"elision\":");
        out.push_str(&elision.json());
    }
    out.push('}');
    out
}

impl From<String> for Diagnostic {
    fn from(s: String) -> Self {
        Self::new(Kind::InvalidInput, s)
    }
}
impl From<&str> for Diagnostic {
    fn from(s: &str) -> Self {
        Self::from(s.to_string())
    }
}
impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        for c in self.context_items().iter().rev() {
            write!(f, "{c}: ")?;
        }
        write!(f, "{}", self.message.as_ref())?;
        if let Kind::Refuted(c) = &self.kind {
            write!(f, ", obligation {:?}, input {:?}", c.obligation, c.inputs)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn diagnostic_display_keeps_context() {
        let d = Diagnostic::new(Kind::Unknown, "solver timeout").context("fn f");
        assert_eq!(d.to_string(), "fn f: solver timeout");
        let d = Diagnostic::new(Kind::Internal, "internal");
        assert!(matches!(d.kind, Kind::Internal));
        assert_eq!(d.code, "AX5000");
    }
    #[test]
    fn json_escapes_control_characters() {
        assert_eq!(json_string("a\"b\\c\n"), "\"a\\\"b\\\\c\\n\"");
        assert_eq!(json_string("\u{1}"), "\"\\u0001\"");
    }

    #[test]
    fn document_omits_absent_additive_reports() {
        assert_eq!(
            document("ok", &[], None),
            "{\"schema\":\"axiom.diagnostics.v1\",\"status\":\"ok\",\"diagnostics\":[]}"
        );
        assert_eq!(
            document("ok", &[], Some("{\"steps\":0}")),
            "{\"schema\":\"axiom.diagnostics.v1\",\"status\":\"ok\",\"diagnostics\":[],\"budget\":{\"steps\":0}}"
        );
    }

    #[test]
    fn cache_report_has_stable_json_fields() {
        let report = CacheReport {
            enabled: true,
            hits: 14,
            misses: 2,
            writes: 2,
            reused_refuted: 0,
            verified_hits: 3,
        };
        assert_eq!(
            report.json(),
            "{\"enabled\":true,\"hits\":14,\"misses\":2,\"writes\":2,\"reused_refuted\":0,\"verified_hits\":3}"
        );
    }

    #[test]
    fn elision_report_serializes_mode_counts_and_sorted_kinds() {
        let report = ElisionReport {
            mode: ElisionMode::Release,
            guards_total: 9,
            guards_elided: 7,
            by_kind: [
                ("BoundsWrite".to_string(), 1),
                ("BoundsRead".to_string(), 6),
            ]
            .into_iter()
            .collect::<BTreeMap<_, _>>(),
            proofs_digest: "abc\"def".to_string(),
        };
        assert_eq!(
            report.json(),
            "{\"mode\":\"release\",\"guards_total\":9,\"guards_elided\":7,\"by_kind\":{\"BoundsRead\":6,\"BoundsWrite\":1},\"proofs_digest\":\"abc\\\"def\"}"
        );
        assert_eq!(ElisionReport::default().mode.as_str(), "guards");
    }

    #[test]
    fn document_with_appends_additive_reports_in_fixed_order() {
        let cache = CacheReport {
            enabled: true,
            hits: 1,
            ..CacheReport::default()
        };
        let elision = ElisionReport {
            mode: ElisionMode::Guards,
            guards_total: 2,
            guards_elided: 0,
            by_kind: BTreeMap::new(),
            proofs_digest: "digest".to_string(),
        };
        let extras = ReportExtras {
            cache: Some(&cache),
            selection: None,
            elision: Some(&elision),
        };
        assert_eq!(
            document_with("ok", &[], Some("{\"steps\":4}"), &extras),
            "{\"schema\":\"axiom.diagnostics.v1\",\"status\":\"ok\",\"diagnostics\":[],\"budget\":{\"steps\":4},\"cache\":{\"enabled\":true,\"hits\":1,\"misses\":0,\"writes\":0,\"reused_refuted\":0,\"verified_hits\":0},\"elision\":{\"mode\":\"guards\",\"guards_total\":2,\"guards_elided\":0,\"by_kind\":{},\"proofs_digest\":\"digest\"}}"
        );
        let only_elision = ReportExtras {
            cache: None,
            selection: None,
            elision: Some(&elision),
        };
        assert_eq!(
            document_with("ok", &[], None, &only_elision),
            "{\"schema\":\"axiom.diagnostics.v1\",\"status\":\"ok\",\"diagnostics\":[],\"elision\":{\"mode\":\"guards\",\"guards_total\":2,\"guards_elided\":0,\"by_kind\":{},\"proofs_digest\":\"digest\"}}"
        );
    }
}
