//! `axiom fmt` — canonical token-preserving source formatter (slice F1).
//!
//! The formatter never adds, removes or rewrites language tokens, string
//! literals or comments; it only chooses whitespace and line breaks. Before
//! any file is written the formatted text is parsed back and its AST is
//! compared with the AST of the original source, so a formatting bug can
//! never change the meaning of a module.
use super::*;
use crate::outcome::{self, json_string};
use std::path::Path;

const USAGE: &str = "axiom fmt [PATH|GLOB...] [--check] [--format=text|json]";

struct FmtError {
    code: i32,
    diagnostic: Diagnostic,
}

impl FmtError {
    fn usage(message: impl Into<String>) -> Self {
        Self {
            code: 2,
            diagnostic: Diagnostic::new(Kind::InvalidInput, message),
        }
    }
    fn input(diagnostic: Diagnostic) -> Self {
        Self {
            code: 2,
            diagnostic,
        }
    }
    fn internal(message: impl Into<String>) -> Self {
        Self {
            code: 4,
            diagnostic: Diagnostic::new(Kind::Internal, message),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TokKind {
    Word,
    Number,
    Str,
    Op,
    Comment,
}

#[derive(Clone, Debug)]
struct RawTok {
    text: String,
    kind: TokKind,
    line: u32,
}

fn scan_tokens(src: &str) -> Result<Vec<RawTok>, Diagnostic> {
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut line = 1u32;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            continue;
        }
        let start_line = line;
        if bytes[i..].starts_with(b"//") {
            let start = i;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            let mut end = i;
            if end > start && bytes[end - 1] == b'\r' {
                end -= 1;
            }
            out.push(RawTok {
                text: src[start..end].to_string(),
                kind: TokKind::Comment,
                line: start_line,
            });
            continue;
        }
        if b == b'"' {
            let start = i;
            i += 1;
            let mut closed = false;
            while i < bytes.len() {
                let ch = src[i..].chars().next().expect("char in string");
                if ch == '"' {
                    i += 1;
                    closed = true;
                    break;
                }
                if ch == '\\' {
                    i += 1;
                    if i >= bytes.len() {
                        break;
                    }
                    let esc = src[i..].chars().next().expect("escape char");
                    if esc == '\n' {
                        line += 1;
                    }
                    i += esc.len_utf8();
                } else {
                    if ch == '\n' {
                        line += 1;
                    }
                    i += ch.len_utf8();
                }
            }
            if !closed {
                return Err(Diagnostic::lex(
                    "unterminated string literal",
                    Span {
                        start: Position {
                            line: start_line,
                            column: 1,
                            byte: start,
                        },
                        end: Position {
                            line,
                            column: 1,
                            byte: i,
                        },
                    },
                ));
            }
            out.push(RawTok {
                text: src[start..i].to_string(),
                kind: TokKind::Str,
                line: start_line,
            });
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(RawTok {
                text: src[start..i].to_string(),
                kind: TokKind::Word,
                line: start_line,
            });
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            out.push(RawTok {
                text: src[start..i].to_string(),
                kind: TokKind::Number,
                line: start_line,
            });
            continue;
        }
        let multi = ["==>", "=>", "->", "..", "==", "!=", "<=", ">=", ":=", "::"];
        if let Some(op) = multi
            .iter()
            .find(|op| bytes[i..].starts_with(op.as_bytes()))
        {
            out.push(RawTok {
                text: (*op).to_string(),
                kind: TokKind::Op,
                line: start_line,
            });
            i += op.len();
            continue;
        }
        if b"()[]{},:=<>+-*/%;.".contains(&b) {
            out.push(RawTok {
                text: (b as char).to_string(),
                kind: TokKind::Op,
                line: start_line,
            });
            i += 1;
            continue;
        }
        let ch = src[i..].chars().next().expect("unexpected char");
        return Err(Diagnostic::lex(
            format!("unexpected token {ch}"),
            Span {
                start: Position {
                    line: start_line,
                    column: 1,
                    byte: i,
                },
                end: Position {
                    line: start_line,
                    column: 2,
                    byte: i + ch.len_utf8(),
                },
            },
        ));
    }
    Ok(out)
}

type Res<T> = Result<T, FmtError>;

struct Formatter {
    toks: Vec<RawTok>,
    i: usize,
    out: String,
    indent: usize,
    line_indent: usize,
    at_line_start: bool,
    last_orig_line: u32,
    soft: bool,
    break_pending: bool,
    cont: Option<usize>,
    expr_depth: usize,
    record_types: std::collections::BTreeSet<String>,
}

impl Formatter {
    fn new(toks: Vec<RawTok>) -> Self {
        let mut record_types = std::collections::BTreeSet::new();
        for name in [
            "HttpRequest",
            "HttpResponse",
            "HostResponse",
            "HostCall",
            "CaptureConsole",
            "MemFs",
            "FixedClock",
            "SeededRandom",
            "MemoryScheduler",
            "ScriptedHost",
        ] {
            record_types.insert(name.to_string());
        }
        for k in 0..toks.len() {
            if toks[k].kind == TokKind::Word && toks[k].text == "record" {
                if let Some(next) = toks[k + 1..].iter().find(|t| t.kind != TokKind::Comment) {
                    record_types.insert(next.text.clone());
                }
            }
        }
        Self {
            record_types,
            toks,
            i: 0,
            out: String::new(),
            indent: 0,
            line_indent: 0,
            at_line_start: true,
            last_orig_line: 0,
            soft: false,
            break_pending: false,
            cont: None,
            expr_depth: 0,
        }
    }

    // ---- cursor over significant tokens (comments are trivia) ----

    fn next_sig_index(&self, n: usize) -> Option<usize> {
        let mut count = 0usize;
        for k in self.i..self.toks.len() {
            if self.toks[k].kind != TokKind::Comment {
                if count == n {
                    return Some(k);
                }
                count += 1;
            }
        }
        None
    }

    fn peek(&self) -> &str {
        self.next_sig_index(0)
            .map(|k| self.toks[k].text.as_str())
            .unwrap_or("")
    }

    fn peek_n(&self, n: usize) -> &str {
        self.next_sig_index(n)
            .map(|k| self.toks[k].text.as_str())
            .unwrap_or("")
    }

    fn peek_kind(&self) -> Option<TokKind> {
        self.next_sig_index(0).map(|k| self.toks[k].kind)
    }

    fn at_end(&self) -> bool {
        self.next_sig_index(0).is_none()
    }

    fn blank(&mut self) {
        if !self.out.is_empty() && !self.out.ends_with("\n\n") {
            self.out.push('\n');
        }
    }

    fn next_pending_line(&self) -> Option<u32> {
        self.toks.get(self.i).map(|t| t.line)
    }

    fn flush_comments(&mut self) {
        while self.i < self.toks.len() && self.toks[self.i].kind == TokKind::Comment {
            let tok = self.toks[self.i].clone();
            self.i += 1;
            if !self.at_line_start && tok.line == self.last_orig_line {
                self.space();
                self.out.push_str(&tok.text);
                self.nl_hard();
            } else {
                if !self.at_line_start {
                    self.nl_hard();
                }
                self.write_indent();
                self.out.push_str(&tok.text);
                self.nl_hard();
                if self
                    .next_pending_line()
                    .is_some_and(|line| line > tok.line + 1)
                {
                    self.blank();
                }
            }
        }
    }

    fn next_sig_line(&self) -> Option<u32> {
        self.next_sig_index(0).map(|k| self.toks[k].line)
    }

    fn take(&mut self) -> String {
        self.flush_comments();
        let idx = self.next_sig_index(0).expect("significant token");
        let text = self.toks[idx].text.clone();
        let line = self.toks[idx].line;
        let prev = self.last_orig_line;
        self.i = idx + 1;
        self.last_orig_line = line;
        self.break_pending = self.soft && prev != 0 && line > prev && !self.at_line_start;
        text
    }

    /// Break before a closing delimiter when the original had it on a new line.
    fn break_before_closing(&mut self, base: usize) {
        if self.soft
            && !self.at_line_start
            && self
                .next_sig_line()
                .is_some_and(|line| line > self.last_orig_line)
        {
            self.break_pending = false;
            self.nl_hard();
            self.indent = base;
        }
    }

    fn eat(&mut self, text: &str) -> bool {
        if self.peek() == text {
            let got = self.take();
            debug_assert_eq!(got, text);
            true
        } else {
            false
        }
    }

    fn need(&mut self, text: &str) -> Res<()> {
        if self.eat(text) {
            Ok(())
        } else {
            Err(FmtError::internal(format!(
                "formatter expected `{text}`, found `{}`",
                self.peek()
            )))
        }
    }

    // ---- output helpers ----

    fn write_indent(&mut self) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
        self.line_indent = self.indent;
        self.at_line_start = false;
    }

    fn put(&mut self, text: &str) {
        if text.is_empty() {
            return;
        }
        if self.break_pending {
            self.break_pending = false;
            if !self.at_line_start
                && !matches!(text, ")" | "]" | "}" | "," | ";" | ":" | "." | "::")
            {
                let n = self.cont.unwrap_or(self.line_indent + 1);
                self.nl_hard();
                self.indent = n;
            }
        }
        if self.at_line_start {
            self.write_indent();
        }
        self.out.push_str(text);
    }

    fn space(&mut self) {
        if !self.at_line_start && !self.out.ends_with(' ') && !self.out.ends_with('\n') {
            self.out.push(' ');
        }
    }

    fn tight(&mut self, text: &str) {
        self.put(text);
    }

    fn nl_hard(&mut self) {
        while self.out.ends_with(' ') || self.out.ends_with('\t') {
            self.out.pop();
        }
        if !self.at_line_start {
            self.out.push('\n');
            self.at_line_start = true;
        }
    }

    /// Finish the current line, keeping same-line trailing comments attached.
    fn end_line(&mut self) {
        loop {
            let Some(tok) = self.toks.get(self.i) else {
                break;
            };
            if tok.kind != TokKind::Comment || tok.line != self.last_orig_line {
                break;
            }
            let tok = tok.clone();
            self.i += 1;
            if !self.at_line_start {
                self.space();
                self.out.push_str(&tok.text);
            }
        }
        self.nl_hard();
        if self
            .next_pending_line()
            .is_some_and(|line| line > self.last_orig_line + 1)
        {
            self.blank();
        }
    }

    // ---- module and items ----

    fn format_module(mut self) -> Res<String> {
        self.indent = 0;
        let mut first = true;
        let mut previous = String::new();
        while !self.at_end() {
            let current = self.peek().to_string();
            if !first {
                let grouped = matches!(current.as_str(), "type" | "import")
                    && matches!(previous.as_str(), "type" | "import");
                if !grouped {
                    // Canonical blank line between top-level declarations.
                    self.nl_hard();
                    self.blank();
                }
            }
            self.indent = 0;
            self.item()?;
            previous = current;
            first = false;
        }
        self.end_line();
        self.indent = 0;
        self.flush_comments();
        self.end_line();
        while self.out.ends_with("\n\n") {
            self.out.pop();
        }
        if !self.out.is_empty() && !self.out.ends_with('\n') {
            self.out.push('\n');
        }
        Ok(self.out)
    }

    fn item(&mut self) -> Res<()> {
        match self.peek() {
            "import" => self.format_import(),
            "const" => self.format_const(),
            "type" => self.format_type_alias(),
            "record" => self.format_record(),
            "enum" => self.format_enum(),
            "service" => self.format_service(),
            "test" => self.format_test(),
            "concurrent" => self.format_concurrent(),
            "entry" | "extern" | "fn" | "proc" => self.format_callable(),
            other => Err(FmtError::internal(format!(
                "formatter unexpected top-level token `{other}`"
            ))),
        }
    }

    fn format_concurrent(&mut self) -> Res<()> {
        self.flush_comments();
        let start = self.i;
        if self.toks.get(start).map(|t| t.text.as_str()) != Some("concurrent") {
            return Err(FmtError::internal("formatter expected concurrent"));
        }
        let mut depth = 0usize;
        let mut end = None;
        for k in start..self.toks.len() {
            let tok = &self.toks[k];
            if tok.kind == TokKind::Comment {
                continue;
            }
            if tok.text == "{" {
                depth += 1;
            } else if tok.text == "}" {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    end = Some(k + 1);
                    break;
                }
            }
        }
        let end = end.ok_or_else(|| FmtError::internal("formatter: unclosed concurrent block"))?;
        let slice = self.toks[start..end].to_vec();
        let mut cur_indent = 0usize;
        let mut pos = 0usize;
        let mut last_line = 0u32;
        while pos < slice.len() {
            let line = slice[pos].line;
            let mut j = pos;
            while j < slice.len() && slice[j].line == line {
                j += 1;
            }
            let group = &slice[pos..j];
            pos = j;
            let leading_closes = group.iter().take_while(|t| t.text == "}").count();
            let line_indent = cur_indent.saturating_sub(leading_closes);
            let mut text = String::new();
            for tok in group {
                let t = tok.text.as_str();
                let no_space_before = matches!(t, "," | ";" | ":" | ")" | "]" | "." | "::");
                let prev = text.chars().last();
                let prev_is_open = matches!(prev, Some('(' | '[' | '.')) || text.ends_with("::");
                if !text.is_empty() && !no_space_before && !prev_is_open && tok.kind != TokKind::Comment {
                    text.push(' ');
                }
                if tok.kind == TokKind::Comment && !text.is_empty() && !text.ends_with(' ') {
                    text.push(' ');
                }
                text.push_str(t);
            }
            for _ in 0..line_indent {
                self.out.push_str("    ");
            }
            self.out.push_str(text.trim_end());
            self.out.push('\n');
            for tok in group {
                if tok.kind == TokKind::Comment {
                    continue;
                }
                if tok.text == "{" {
                    cur_indent += 1;
                } else if tok.text == "}" {
                    cur_indent = cur_indent.saturating_sub(1);
                }
            }
            last_line = line;
        }
        self.i = end;
        self.last_orig_line = last_line;
        self.at_line_start = true;
        self.indent = 0;
        Ok(())
    }

    fn format_import(&mut self) -> Res<()> {
        self.need("import")?;
        self.put("import");
        self.space();
        let name = self.take();
        self.put(&name);
        if self.eat("as") {
            self.space();
            self.put("as");
            self.space();
            let alias = self.take();
            self.put(&alias);
        }
        self.end_line();
        Ok(())
    }

    fn format_const(&mut self) -> Res<()> {
        self.need("const")?;
        self.put("const");
        self.space();
        let name = self.take();
        self.put(&name);
        self.need(":")?;
        self.tight(":");
        self.space();
        self.format_ty()?;
        self.space();
        self.need("=")?;
        self.put("=");
        self.space();
        self.format_expr(0)?;
        if self.eat(";") {
            self.tight(";");
        }
        self.end_line();
        Ok(())
    }

    fn format_type_alias(&mut self) -> Res<()> {
        self.need("type")?;
        self.put("type");
        self.space();
        let name = self.take();
        self.put(&name);
        self.space();
        self.need("=")?;
        self.put("=");
        self.space();
        self.format_ty()?;
        self.end_line();
        Ok(())
    }

    fn format_record(&mut self) -> Res<()> {
        let base = self.indent;
        self.need("record")?;
        self.put("record");
        self.space();
        let name = self.take();
        self.put(&name);
        self.space();
        self.need("{")?;
        self.put("{");
        self.nl_hard();
        while self.peek() != "}" {
            self.indent = base + 1;
            if self.eat("invariant") {
                self.put("invariant");
                self.space();
                self.format_expr(0)?;
                if self.eat(",") {
                    self.tight(",");
                }
                self.end_line();
            } else {
                let field = self.take();
                self.put(&field);
                self.need(":")?;
                self.tight(":");
                self.space();
                self.format_ty()?;
                if self.eat(",") {
                    self.tight(",");
                }
                self.end_line();
            }
        }
        self.indent = base;
        self.need("}")?;
        self.put("}");
        self.end_line();
        Ok(())
    }

    fn format_enum(&mut self) -> Res<()> {
        let base = self.indent;
        self.need("enum")?;
        self.put("enum");
        self.space();
        let name = self.take();
        self.put(&name);
        self.space();
        self.need("{")?;
        self.put("{");
        self.nl_hard();
        while self.peek() != "}" {
            self.indent = base + 1;
            let variant = self.take();
            self.put(&variant);
            if self.eat("(") {
                self.tight("(");
                if self.peek() != ")" {
                    loop {
                        self.format_ty()?;
                        if self.eat(")") {
                            self.tight(")");
                            break;
                        }
                        self.need(",")?;
                        self.tight(",");
                        self.space();
                    }
                } else {
                    self.need(")")?;
                    self.tight(")");
                }
            }
            if self.eat(",") {
                self.tight(",");
            }
            self.end_line();
        }
        self.indent = base;
        self.need("}")?;
        self.put("}");
        self.end_line();
        Ok(())
    }

    fn format_service(&mut self) -> Res<()> {
        let base = self.indent;
        self.need("service")?;
        self.put("service");
        self.space();
        let name = self.take();
        self.put(&name);
        self.space();
        self.need("{")?;
        self.put("{");
        self.nl_hard();
        while self.peek() != "}" {
            self.indent = base + 1;
            let field = self.take();
            self.put(&field);
            self.need(":")?;
            self.tight(":");
            self.space();
            if field == "key" {
                self.format_ty()?;
            } else {
                let value = self.take();
                self.put(&value);
            }
            if self.peek() == "," || self.peek() == ";" {
                let sep = self.take();
                self.tight(&sep);
            }
            self.end_line();
        }
        self.indent = base;
        self.need("}")?;
        self.put("}");
        self.end_line();
        Ok(())
    }

    fn format_test(&mut self) -> Res<()> {
        let base = self.indent;
        self.need("test")?;
        self.put("test");
        self.space();
        let name = self.take();
        self.put(&name);
        if self.eat("effects") {
            self.space();
            self.put("effects");
            self.space();
            self.format_names()?;
        }
        self.format_block(base, true)?;
        self.end_line();
        Ok(())
    }

    fn format_names(&mut self) -> Res<()> {
        let first = self.take();
        self.put(&first);
        while self.eat(",") {
            self.tight(",");
            self.space();
            let next = self.take();
            self.put(&next);
        }
        Ok(())
    }

    /// Approximate width of the flat parameter list starting at `(` and
    /// whether the source already spans several lines there.
    fn params_layout(&self) -> (usize, bool) {
        let Some(start) = self.next_sig_index(0) else {
            return (0, false);
        };
        if self.toks[start].text != "(" {
            return (0, false);
        }
        let open_line = self.toks[start].line;
        let mut depth = 0usize;
        let mut width = 0usize;
        let mut multiline = false;
        for tok in &self.toks[start..] {
            if tok.kind == TokKind::Comment {
                continue;
            }
            if tok.line > open_line {
                multiline = true;
            }
            width += tok.text.len() + 1;
            match tok.text.as_str() {
                "(" => depth += 1,
                ")" => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        break;
                    }
                }
                _ => {}
            }
        }
        let column = self
            .out
            .rsplit('\n')
            .next()
            .map(|line| line.len())
            .unwrap_or(0);
        (column + width, multiline)
    }

    fn format_callable(&mut self) -> Res<()> {
        let base = self.indent;
        if self.peek() == "entry" || self.peek() == "extern" {
            let modifier = self.take();
            self.put(&modifier);
            self.space();
        }
        let kind = self.take();
        if kind != "fn" && kind != "proc" {
            return Err(FmtError::internal(format!(
                "formatter expected fn or proc, found `{kind}`"
            )));
        }
        self.put(&kind);
        self.space();
        let name = self.take();
        self.put(&name);
        let params_base = self.line_indent;
        let saved = (self.soft, self.cont, self.break_pending);
        let (params_width, params_multiline) = self.params_layout();
        let force_wrap = self.peek() == "(" && !params_multiline && params_width > 100;
        self.soft = true;
        self.cont = Some(params_base + 1);
        let params_result = (|| -> Res<()> {
            self.need("(")?;
            self.tight("(");
            if self.peek() != ")" {
                if force_wrap {
                    loop {
                        self.nl_hard();
                        self.indent = params_base + 1;
                        let param = self.take();
                        self.put(&param);
                        self.need(":")?;
                        self.tight(":");
                        self.space();
                        self.format_ty()?;
                        if self.peek() == ")" {
                            self.nl_hard();
                            self.indent = params_base;
                            self.need(")")?;
                            self.tight(")");
                            break;
                        }
                        self.need(",")?;
                        self.tight(",");
                    }
                } else {
                    loop {
                        let param = self.take();
                        self.put(&param);
                        self.need(":")?;
                        self.tight(":");
                        self.space();
                        self.format_ty()?;
                        self.break_before_closing(params_base);
                        if self.eat(")") {
                            self.tight(")");
                            break;
                        }
                        self.need(",")?;
                        self.tight(",");
                        self.space();
                    }
                }
            } else {
                self.need(")")?;
                self.tight(")");
            }
            Ok(())
        })();
        self.soft = saved.0;
        self.cont = saved.1;
        self.break_pending = saved.2;
        params_result?;
        if self.peek() == "->" {
            self.space();
            self.need("->")?;
            self.put("->");
            self.space();
            self.format_ty()?;
        }
        loop {
            let kw = self.peek().to_string();
            if !matches!(
                kw.as_str(),
                "require"
                    | "requires"
                    | "ensure"
                    | "ensures"
                    | "decreases"
                    | "reads"
                    | "modifies"
                    | "effects"
            ) {
                break;
            }
            self.end_line();
            self.indent = base + 1;
            self.take();
            self.put(&kw);
            self.space();
            if matches!(kw.as_str(), "reads" | "modifies" | "effects") {
                self.format_names()?;
            } else {
                self.format_expr(0)?;
            }
            self.end_line();
        }
        if self.peek() == "body" {
            self.indent = base + 1;
            self.need("body")?;
            self.put("body");
            self.space();
            self.format_expr(0)?;
            self.end_line();
        } else if self.peek() == "{" {
            self.indent = base;
            self.format_block(base, false)?;
            self.end_line();
        } else if self.peek() == ";" {
            // Tolerated only if the parser accepted it (extern proc has none).
            self.need(";")?;
            self.tight(";");
            self.end_line();
        } else {
            self.end_line();
        }
        Ok(())
    }

    // ---- types ----

    fn format_ty(&mut self) -> Res<()> {
        let name = self.take();
        self.put(&name);
        if name == "view" {
            self.space();
            self.format_ty()?;
            return Ok(());
        }
        if name == "Integer" && self.peek() == "[" {
            self.need("[")?;
            self.tight("[");
            if self.peek() != ".." {
                self.format_bound()?;
            }
            self.need("..")?;
            self.tight("..");
            if self.peek() != "]" {
                self.format_bound()?;
            }
            self.need("]")?;
            self.tight("]");
            return Ok(());
        }
        if matches!(
            name.as_str(),
            "Array" | "Slice" | "Option" | "List" | "Result" | "Map" | "Set" | "Task" | "Channel"
        ) {
            self.need("<")?;
            self.tight("<");
            self.format_ty()?;
            if name == "Result" || name == "Map" {
                self.need(",")?;
                self.tight(",");
                self.space();
                self.format_ty()?;
            }
            self.need(">")?;
            self.tight(">");
            return Ok(());
        }
        while self.peek() == "." {
            self.need(".")?;
            self.tight(".");
            let segment = self.take();
            self.put(&segment);
        }
        Ok(())
    }

    fn format_bound(&mut self) -> Res<()> {
        if self.eat("-") {
            self.tight("-");
        }
        let n = self.take();
        self.put(&n);
        Ok(())
    }

    // ---- expressions ----

    fn format_expr(&mut self, min: u8) -> Res<()> {
        let outer = self.expr_depth == 0;
        let saved = if outer {
            Some((self.soft, self.cont, self.break_pending))
        } else {
            None
        };
        if outer {
            self.soft = true;
            if self.cont.is_none() {
                self.cont = Some(self.line_indent + 1);
            }
        }
        self.expr_depth += 1;
        let result = self.format_expr_body(min);
        self.expr_depth -= 1;
        if let Some((soft, cont, pending)) = saved {
            self.soft = soft;
            self.cont = cont;
            self.break_pending = pending;
        }
        result
    }

    fn format_expr_body(&mut self, min: u8) -> Res<()> {
        self.format_primary()?;
        self.format_postfix()?;
        loop {
            let op = self.peek().to_string();
            let prec = match op.as_str() {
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
            self.take();
            self.space();
            self.put(&op);
            if op == "in" {
                self.space();
                self.need("{")?;
                self.put("{");
                if self.peek() != "}" {
                    loop {
                        self.format_expr(0)?;
                        if self.eat(",") {
                            self.tight(",");
                            self.space();
                            continue;
                        }
                        break;
                    }
                }
                self.need("}")?;
                self.tight("}");
            } else {
                self.space();
                self.format_expr(prec + 1)?;
            }
        }
        Ok(())
    }

    fn format_primary(&mut self) -> Res<()> {
        if matches!(self.peek_kind(), Some(TokKind::Number) | Some(TokKind::Str)) {
            let lit = self.take();
            self.put(&lit);
            return Ok(());
        }
        let word = self.peek().to_string();
        match word.as_str() {
            "(" => {
                let base = self.line_indent;
                self.need("(")?;
                self.put("(");
                self.format_expr(0)?;
                self.break_before_closing(base);
                self.need(")")?;
                self.tight(")");
            }
            "-" => {
                self.need("-")?;
                self.put("-");
                self.format_expr(6)?;
            }
            "not" => {
                self.need("not")?;
                self.put("not");
                self.space();
                self.format_expr(6)?;
            }
            "move" => {
                self.need("move")?;
                self.put("move");
                self.space();
                self.format_expr(6)?;
            }
            "if" => {
                self.need("if")?;
                self.put("if");
                self.space();
                self.format_expr(0)?;
                self.space();
                self.need("then")?;
                self.put("then");
                self.space();
                self.format_expr(0)?;
                self.space();
                self.need("else")?;
                self.put("else");
                self.space();
                self.format_expr(0)?;
            }
            "forall" | "exists" => {
                self.take();
                self.put(&word);
                self.space();
                let var = self.take();
                self.put(&var);
                self.space();
                if self.eat("in") {
                    self.put("in");
                    self.space();
                    self.format_expr(0)?;
                    self.need("..")?;
                    self.tight("..");
                    self.format_expr(0)?;
                    self.space();
                    self.need("::")?;
                    self.put("::");
                    self.space();
                    self.format_expr(0)?;
                } else {
                    self.need(":")?;
                    self.tight(":");
                    self.space();
                    self.format_ty()?;
                    self.space();
                    self.need("::")?;
                    self.put("::");
                    self.space();
                    self.format_expr(0)?;
                }
            }
            "match" => self.format_match()?,
            "" => {
                return Err(FmtError::internal(
                    "formatter reached unexpected end of expression",
                ));
            }
            _ => {
                let name = self.take();
                self.put(&name);
                while self.peek() == "." {
                    self.need(".")?;
                    self.tight(".");
                    let segment = self.take();
                    self.put(&segment);
                }
                if self.peek() == "::" {
                    self.need("::")?;
                    self.tight("::");
                    let variant = self.take();
                    self.put(&variant);
                }
                if self.peek() == "{" && self.record_literal_ahead(&name) {
                    self.space();
                    self.need("{")?;
                    self.put("{");
                    self.format_record_fields()?;
                } else if self.peek() == "(" {
                    self.format_call_args()?;
                }
            }
        }
        Ok(())
    }

    fn record_literal_ahead(&self, name: &str) -> bool {
        if self.peek() != "{" {
            return false;
        }
        let t1 = self.peek_n(1);
        let t2 = self.peek_n(2);
        if !t1.is_empty() && t2 == ":" {
            return true;
        }
        if t1 == "}" {
            let last = name.rsplit('.').next().unwrap_or(name);
            return self.record_types.contains(last)
                || last.chars().next().is_some_and(|c| c.is_ascii_uppercase());
        }
        false
    }

    fn record_update_ahead(&self) -> bool {
        self.peek() == "{" && !self.peek_n(1).is_empty() && self.peek_n(2) == ":"
    }

    fn format_postfix(&mut self) -> Res<()> {
        loop {
            if self.peek() == "[" {
                self.need("[")?;
                self.tight("[");
                self.format_expr(0)?;
                self.need("]")?;
                self.tight("]");
            } else if self.peek() == "." {
                self.need(".")?;
                self.tight(".");
                let field = self.take();
                self.put(&field);
            } else if self.record_update_ahead() {
                self.space();
                self.need("{")?;
                self.put("{");
                self.format_record_fields()?;
            } else {
                break;
            }
        }
        Ok(())
    }

    fn format_record_fields(&mut self) -> Res<()> {
        let base = self.line_indent;
        let saved = (self.soft, self.cont, self.break_pending);
        self.soft = true;
        self.cont = Some(base + 1);
        let result = self.format_record_fields_body();
        self.soft = saved.0;
        self.cont = saved.1;
        self.break_pending = saved.2;
        result
    }

    fn format_record_fields_body(&mut self) -> Res<()> {
        let base = self.line_indent;
        let empty = self.peek() == "}";
        if !empty {
            loop {
                self.space();
                let field = self.take();
                self.put(&field);
                self.need(":")?;
                self.tight(":");
                self.space();
                self.format_expr(0)?;
                if self.eat(",") {
                    self.tight(",");
                    if self.peek() == "}" {
                        break;
                    }
                    continue;
                }
                break;
            }
        }
        self.break_before_closing(base);
        if !empty {
            self.space();
        }
        self.need("}")?;
        self.tight("}");
        Ok(())
    }

    fn format_call_args(&mut self) -> Res<()> {
        let base = self.line_indent;
        let saved = (self.soft, self.cont, self.break_pending);
        self.soft = true;
        self.cont = Some(base + 1);
        let result = (|| -> Res<()> {
            self.need("(")?;
            self.tight("(");
            if self.peek() != ")" {
                loop {
                    self.format_expr(0)?;
                    self.break_before_closing(base);
                    if self.eat(")") {
                        self.tight(")");
                        break;
                    }
                    self.need(",")?;
                    self.tight(",");
                    self.space();
                }
            } else {
                self.need(")")?;
                self.tight(")");
            }
            Ok(())
        })();
        self.soft = saved.0;
        self.cont = saved.1;
        self.break_pending = saved.2;
        result
    }

    fn format_match(&mut self) -> Res<()> {
        self.need("match")?;
        self.put("match");
        self.space();
        self.format_expr(0)?;
        self.space();
        self.need("{")?;
        self.put("{");
        let brace_line = self.last_orig_line;
        let inline = self.next_sig_line() == Some(brace_line);
        if inline {
            if self.peek() == "}" {
                self.need("}")?;
                self.tight("}");
                return Ok(());
            }
            loop {
                self.space();
                let variant = self.take();
                self.put(&variant);
                if self.eat("(") {
                    self.tight("(");
                    if self.peek() != ")" {
                        loop {
                            let pat = self.take();
                            self.put(&pat);
                            if self.eat(")") {
                                self.tight(")");
                                break;
                            }
                            self.need(",")?;
                            self.tight(",");
                            self.space();
                        }
                    } else {
                        self.need(")")?;
                        self.tight(")");
                    }
                }
                self.space();
                self.need("=>")?;
                self.put("=>");
                self.space();
                self.format_expr(0)?;
                if self.eat(",") {
                    self.tight(",");
                }
                if self.peek() == "}" {
                    break;
                }
            }
            self.space();
            self.need("}")?;
            self.tight("}");
            return Ok(());
        }
        let base = self.line_indent;
        self.nl_hard();
        loop {
            if self.peek() == "}" {
                break;
            }
            self.indent = base + 1;
            let variant = self.take();
            self.put(&variant);
            if self.eat("(") {
                self.tight("(");
                if self.peek() != ")" {
                    loop {
                        let pat = self.take();
                        self.put(&pat);
                        if self.eat(")") {
                            self.tight(")");
                            break;
                        }
                        self.need(",")?;
                        self.tight(",");
                        self.space();
                    }
                } else {
                    self.need(")")?;
                    self.tight(")");
                }
            }
            self.space();
            self.need("=>")?;
            self.put("=>");
            self.space();
            let outer_cont = self.cont;
            self.cont = Some(base + 2);
            let arm_body = self.format_expr(0);
            self.cont = outer_cont;
            arm_body?;
            if self.eat(",") {
                self.tight(",");
            }
            self.end_line();
        }
        self.indent = base;
        self.need("}")?;
        self.put("}");
        Ok(())
    }

    // ---- blocks and statements ----

    fn format_block(&mut self, base: usize, same_line: bool) -> Res<()> {
        if same_line {
            let brace_on_new_line = self
                .next_sig_line()
                .is_some_and(|line| line > self.last_orig_line);
            if brace_on_new_line {
                self.break_pending = false;
                self.nl_hard();
                self.indent = base;
            } else {
                self.space();
            }
        }
        self.need("{")?;
        self.put("{");
        self.nl_hard();
        while self.peek() != "}" {
            self.indent = base + 1;
            if self.at_end() {
                return Err(FmtError::internal("formatter reached unterminated block"));
            }
            self.statement()?;
        }
        self.indent = base;
        self.need("}")?;
        self.put("}");
        Ok(())
    }

    fn statement(&mut self) -> Res<()> {
        match self.peek() {
            "var" | "let" => self.format_binding_stmt(),
            "if" => self.format_if_stmt(),
            "while" => self.format_while_stmt(),
            "provide" => self.format_provide_stmt(),
            "assert" => {
                self.need("assert")?;
                self.put("assert");
                self.space();
                self.format_expr(0)?;
                self.need(";")?;
                self.tight(";");
                self.end_line();
                Ok(())
            }
            "return" => {
                self.need("return")?;
                self.put("return");
                if self.peek() == ";" {
                    self.need(";")?;
                    self.tight(";");
                } else {
                    self.space();
                    self.format_expr(0)?;
                    self.need(";")?;
                    self.tight(";");
                }
                self.end_line();
                Ok(())
            }
            "break" | "continue" => {
                let kw = self.take();
                self.put(&kw);
                self.need(";")?;
                self.tight(";");
                self.end_line();
                Ok(())
            }
            "call" => {
                self.need("call")?;
                self.put("call");
                self.space();
                self.format_qualified_name()?;
                self.format_call_args()?;
                self.need(";")?;
                self.tight(";");
                self.end_line();
                Ok(())
            }
            "spawn" => {
                self.format_spawn_stmt()?;
                Ok(())
            }
            "{" => {
                let base = self.indent;
                self.format_block(base, false)?;
                self.end_line();
                Ok(())
            }
            _ => self.format_assignment_stmt(),
        }
    }

    fn format_qualified_name(&mut self) -> Res<()> {
        let name = self.take();
        self.put(&name);
        while self.peek() == "." {
            self.need(".")?;
            self.tight(".");
            let member = self.take();
            self.put(&member);
        }
        Ok(())
    }

    fn format_spawn_head(&mut self) -> Res<()> {
        self.need("spawn")?;
        self.put("spawn");
        self.space();
        self.format_qualified_name()?;
        self.format_call_args()
    }

    fn format_spawn_stmt(&mut self) -> Res<()> {
        self.format_spawn_head()?;
        self.need(";")?;
        self.tight(";");
        self.end_line();
        Ok(())
    }

    fn format_binding_stmt(&mut self) -> Res<()> {
        let kw = self.take();
        self.put(&kw);
        self.space();
        let name = self.take();
        self.put(&name);
        self.need(":")?;
        self.tight(":");
        self.space();
        self.format_ty()?;
        self.space();
        let op = if kw == "let" { "=" } else { ":=" };
        self.need(op)?;
        self.put(op);
        self.space();
        if self.peek() == "call" {
            self.need("call")?;
            self.put("call");
            self.space();
            self.format_qualified_name()?;
            self.format_call_args()?;
        } else if self.peek() == "spawn" {
            self.format_spawn_head()?;
        } else {
            self.format_expr(0)?;
        }
        self.need(";")?;
        self.tight(";");
        self.end_line();
        Ok(())
    }

    fn format_assignment_stmt(&mut self) -> Res<()> {
        let name = self.take();
        self.put(&name);
        if self.peek() == ":=" {
            self.need(":=")?;
            self.space();
            self.put(":=");
            self.space();
            if self.peek() == "call" {
                self.need("call")?;
                self.put("call");
                self.space();
                self.format_qualified_name()?;
                self.format_call_args()?;
            } else if self.peek() == "spawn" {
                self.format_spawn_head()?;
            } else {
                self.format_expr(0)?;
            }
            self.need(";")?;
            self.tight(";");
            self.end_line();
            return Ok(());
        }
        if self.peek() == "[" {
            self.need("[")?;
            self.tight("[");
            self.format_expr(0)?;
            self.need("]")?;
            self.tight("]");
            self.space();
            self.need(":=")?;
            self.put(":=");
            self.space();
            self.format_expr(0)?;
            self.need(";")?;
            self.tight(";");
            self.end_line();
            return Ok(());
        }
        Err(FmtError::internal(format!(
            "formatter expected assignment after `{name}`, found `{}`",
            self.peek()
        )))
    }

    fn format_if_stmt(&mut self) -> Res<()> {
        let base = self.indent;
        self.need("if")?;
        self.put("if");
        self.space();
        self.format_expr(0)?;
        self.format_block(base, true)?;
        while self.peek() == "else" {
            self.need("else")?;
            self.space();
            self.put("else");
            if self.peek() == "if" {
                self.space();
                self.need("if")?;
                self.put("if");
                self.space();
                self.format_expr(0)?;
                self.format_block(base, true)?;
            } else {
                self.format_block(base, true)?;
                break;
            }
        }
        self.end_line();
        Ok(())
    }

    fn format_while_stmt(&mut self) -> Res<()> {
        let base = self.indent;
        self.need("while")?;
        self.put("while");
        self.space();
        self.format_expr(0)?;
        let mut has_clauses = false;
        while matches!(self.peek(), "invariant" | "decreases") {
            has_clauses = true;
            self.end_line();
            self.indent = base + 1;
            let kw = self.take();
            self.put(&kw);
            self.space();
            self.format_expr(0)?;
            self.end_line();
        }
        if has_clauses {
            self.indent = base;
            self.format_block(base, false)?;
        } else {
            self.format_block(base, true)?;
        }
        self.end_line();
        Ok(())
    }

    fn format_provide_stmt(&mut self) -> Res<()> {
        let base = self.indent;
        self.need("provide")?;
        self.put("provide");
        self.space();
        self.need("{")?;
        self.put("{");
        self.nl_hard();
        while self.peek() != "}" {
            self.indent = base + 1;
            let effect = self.take();
            self.put(&effect);
            self.space();
            self.need("=>")?;
            self.put("=>");
            self.space();
            self.format_expr(0)?;
            if self.eat(",") {
                self.tight(",");
            }
            self.end_line();
        }
        self.indent = base;
        self.need("}")?;
        self.put("}");
        self.format_block(base, true)?;
        self.end_line();
        Ok(())
    }
}

fn same_stmts(a: &[Stmt], b: &[Stmt]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same_stmt(x, y))
}

fn same_stmt(a: &Stmt, b: &Stmt) -> bool {
    match (a, b) {
        (
            Stmt::Let {
                name: an,
                ty: at,
                init: ai,
                mutable: am,
            },
            Stmt::Let {
                name: bn,
                ty: bt,
                init: bi,
                mutable: bm,
            },
        ) => an == bn && at == bt && ai == bi && am == bm,
        (
            Stmt::Provide {
                bindings: ab,
                body: abody,
            },
            Stmt::Provide {
                bindings: bb,
                body: bbody,
            },
        ) => ab == bb && same_stmts(abody, bbody),
        (
            Stmt::Assign {
                name: an,
                value: av,
            },
            Stmt::Assign {
                name: bn,
                value: bv,
            },
        ) => an == bn && av == bv,
        (
            Stmt::IndexAssign {
                array: aa,
                index: ai,
                value: av,
                ..
            },
            Stmt::IndexAssign {
                array: ba,
                index: bi,
                value: bv,
                ..
            },
        ) => aa == ba && ai == bi && av == bv,
        (
            Stmt::If {
                cond: ac,
                then_body: at,
                else_body: ae,
            },
            Stmt::If {
                cond: bc,
                then_body: bt,
                else_body: be,
            },
        ) => ac == bc && same_stmts(at, bt) && same_stmts(ae, be),
        (
            Stmt::While {
                cond: ac,
                invariants: ai,
                decreases: ad,
                body: ab,
            },
            Stmt::While {
                cond: bc,
                invariants: bi,
                decreases: bd,
                body: bb,
            },
        ) => ac == bc && ai == bi && ad == bd && same_stmts(ab, bb),
        (Stmt::Assert(ac, _, _), Stmt::Assert(bc, _, _)) => ac == bc,
        (Stmt::Return(av), Stmt::Return(bv)) => av == bv,
        (Stmt::Block(ab), Stmt::Block(bb)) => same_stmts(ab, bb),
        (Stmt::Break, Stmt::Break) => true,
        (Stmt::Continue, Stmt::Continue) => true,
        (
            Stmt::Call {
                proc: ap,
                args: aa,
                mode: am,
            },
            Stmt::Call {
                proc: bp,
                args: ba,
                mode: bm,
            },
        ) => ap == bp && aa == ba && am == bm,
        (
            Stmt::Spawn {
                name: an,
                ty: at,
                mutable: am,
                proc: ap,
                args: aa,
            },
            Stmt::Spawn {
                name: bn,
                ty: bt,
                mutable: bm,
                proc: bp,
                args: ba,
            },
        ) => an == bn && at == bt && am == bm && ap == bp && aa == ba,
        _ => false,
    }
}

fn same_ast(a: &Module, b: &Module) -> bool {
    a.imports.len() == b.imports.len()
        && a.imports
            .iter()
            .zip(&b.imports)
            .all(|(x, y)| x.name == y.name && x.alias == y.alias)
        && a.consts.len() == b.consts.len()
        && a.consts
            .iter()
            .zip(&b.consts)
            .all(|(x, y)| x.name == y.name && x.ty == y.ty && x.expr == y.expr)
        && a.aliases == b.aliases
        && a.records.len() == b.records.len()
        && a.records
            .iter()
            .zip(&b.records)
            .all(|(x, y)| x.name == y.name && x.fields == y.fields && x.invariants == y.invariants)
        && a.enums.len() == b.enums.len()
        && a.enums
            .iter()
            .zip(&b.enums)
            .all(|(x, y)| x.name == y.name && x.variants == y.variants)
        && a.services.len() == b.services.len()
        && a.services
            .iter()
            .zip(&b.services)
            .all(|(x, y)| x.name == y.name && x.handler == y.handler && x.key == y.key)
        && a.tests.len() == b.tests.len()
        && a.tests.iter().zip(&b.tests).all(|(x, y)| {
            x.name == y.name && x.effects == y.effects && same_stmts(&x.body, &y.body)
        })
        && a.funs.len() == b.funs.len()
        && a.funs.iter().zip(&b.funs).all(|(x, y)| {
            x.name == y.name
                && x.args == y.args
                && x.out == y.out
                && x.p == y.p
                && x.q == y.q
                && x.decreases == y.decreases
                && x.body == y.body
                && x.entry == y.entry
        })
        && a.procs.len() == b.procs.len()
        && a.procs.iter().zip(&b.procs).all(|(x, y)| {
            x.name == y.name
                && x.args == y.args
                && x.out == y.out
                && x.p == y.p
                && x.q == y.q
                && x.decreases == y.decreases
                && x.reads == y.reads
                && x.modifies == y.modifies
                && x.effects == y.effects
                && same_stmts(&x.body, &y.body)
                && x.entry == y.entry
                && x.external == y.external
        })
}

fn format_source(src: &str) -> Res<String> {
    let original = parse_module(src).map_err(FmtError::input)?;
    let tokens = scan_tokens(src).map_err(FmtError::input)?;
    let formatted = Formatter::new(tokens.clone()).format_module()?;
    let reparsed = parse_module(&formatted).map_err(|e| {
        FmtError::internal(format!(
            "formatted source failed to parse ({}): {}",
            e.code, e.message
        ))
    })?;
    if !same_ast(&original, &reparsed) {
        let new_tokens = scan_tokens(&formatted).unwrap_or_default();
        let a: Vec<&str> = tokens
            .iter()
            .filter(|t| t.kind != TokKind::Comment)
            .map(|t| t.text.as_str())
            .collect();
        let b: Vec<&str> = new_tokens
            .iter()
            .filter(|t| t.kind != TokKind::Comment)
            .map(|t| t.text.as_str())
            .collect();
        let mut detail = String::from("token sequences equal");
        if a != b {
            let pos = a
                .iter()
                .zip(&b)
                .position(|(x, y)| x != y)
                .unwrap_or(a.len().min(b.len()));
            let lo = pos.saturating_sub(3);
            detail = format!(
                "token diff at {pos}: orig {:?} vs fmt {:?} (lens {} {})",
                &a[lo..(pos + 4).min(a.len())],
                &b[lo..(pos + 4).min(b.len())],
                a.len(),
                b.len()
            );
        }
        return Err(FmtError::internal(format!(
            "formatted source changed the AST; refusing to write ({detail})"
        )));
    }
    Ok(formatted)
}

// ---- file discovery ----

fn normalize_path(path: &str) -> String {
    let normalized = path.replace('\\', "/");
    normalized
        .strip_prefix("./")
        .unwrap_or(&normalized)
        .to_string()
}

fn wildcard_match(pattern: &str, text: &str) -> bool {
    fn go(p: &[char], t: &[char], pi: usize, ti: usize) -> bool {
        if pi == p.len() {
            return ti == t.len();
        }
        match p[pi] {
            '*' => {
                let mut next = ti;
                loop {
                    if go(p, t, pi + 1, next) {
                        return true;
                    }
                    if next == t.len() {
                        return false;
                    }
                    next += 1;
                }
            }
            '?' => ti < t.len() && go(p, t, pi + 1, ti + 1),
            c => ti < t.len() && t[ti] == c && go(p, t, pi + 1, ti + 1),
        }
    }
    let p = pattern.chars().collect::<Vec<_>>();
    let t = text.chars().collect::<Vec<_>>();
    go(&p, &t, 0, 0)
}

fn skipped_dir(name: &str) -> bool {
    matches!(name, "target" | "build" | ".git" | "node_modules")
}

fn collect_ax_files(dir: &Path, out: &mut Vec<String>) -> Res<()> {
    let read = std::fs::read_dir(dir).map_err(|e| {
        FmtError::input(Diagnostic::new(
            Kind::InvalidInput,
            format!("cannot read {}: {e}", dir.display()),
        ))
    })?;
    let mut entries = Vec::new();
    for entry in read {
        let entry = entry.map_err(|e| {
            FmtError::input(Diagnostic::new(
                Kind::InvalidInput,
                format!("cannot read {}: {e}", dir.display()),
            ))
        })?;
        entries.push(entry);
    }
    entries.sort_by_key(|entry| entry.file_name());
    for entry in entries {
        let path = entry.path();
        if path.is_dir() {
            if let Some(name) = path.file_name().and_then(|n| n.to_str())
                && skipped_dir(name)
            {
                continue;
            }
            collect_ax_files(&path, out)?;
        } else if path.extension().and_then(|x| x.to_str()) == Some("ax") {
            out.push(path.to_string_lossy().to_string());
        }
    }
    Ok(())
}

fn expand_one_path(input: &str) -> Res<Vec<String>> {
    if input.contains('*') || input.contains('?') {
        let meta = input.find(['*', '?']).expect("wildcard");
        let prefix = &input[..meta];
        let separator = prefix.rfind(['/', '\\']);
        let base = match separator {
            Some(index) => &prefix[..index],
            None => ".",
        };
        let base_path = if base.is_empty() {
            Path::new(".")
        } else {
            Path::new(base)
        };
        if !base_path.is_dir() {
            return Err(FmtError::input(Diagnostic::new(
                Kind::InvalidInput,
                format!("cannot read {}: directory not found", base_path.display()),
            )));
        }
        let mut candidates = Vec::new();
        collect_ax_files(base_path, &mut candidates)?;
        let pattern = normalize_path(input);
        let mut matched: Vec<String> = candidates
            .into_iter()
            .filter(|candidate| wildcard_match(&pattern, &normalize_path(candidate)))
            .collect();
        matched.sort();
        matched.dedup();
        if matched.is_empty() {
            return Err(FmtError::input(Diagnostic::new(
                Kind::InvalidInput,
                format!("no module files match {input}"),
            )));
        }
        return Ok(matched);
    }
    let path = Path::new(input);
    if !path.exists() {
        return Err(FmtError::input(Diagnostic::new(
            Kind::InvalidInput,
            format!("cannot read {input}: no such file or directory"),
        )));
    }
    if path.is_dir() {
        let mut files = Vec::new();
        collect_ax_files(path, &mut files)?;
        files.sort();
        files.dedup();
        if files.is_empty() {
            return Err(FmtError::input(Diagnostic::new(
                Kind::InvalidInput,
                format!("no .ax modules found under {input}"),
            )));
        }
        return Ok(files);
    }
    Ok(vec![input.to_string()])
}

fn expand_paths(inputs: &[String]) -> Res<Vec<String>> {
    let inputs = if inputs.is_empty() {
        vec![".".to_string()]
    } else {
        inputs.to_vec()
    };
    let mut all = Vec::new();
    for input in &inputs {
        all.extend(expand_one_path(input)?);
    }
    all.sort();
    all.dedup();
    if all.is_empty() {
        return Err(FmtError::input(Diagnostic::new(
            Kind::InvalidInput,
            "no modules found",
        )));
    }
    Ok(all)
}

// ---- diff ----

fn unified_diff(path: &str, old: &str, new: &str) -> String {
    let old_lines: Vec<&str> = old.lines().collect();
    let new_lines: Vec<&str> = new.lines().collect();
    let n = old_lines.len();
    let m = new_lines.len();
    let mut lcs = vec![vec![0u32; m + 1]; n + 1];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            lcs[i][j] = if old_lines[i] == new_lines[j] {
                lcs[i + 1][j + 1] + 1
            } else {
                lcs[i + 1][j].max(lcs[i][j + 1])
            };
        }
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Op {
        Same(usize, usize),
        Del(usize),
        Add(usize),
    }
    let mut ops = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < n && j < m {
        if old_lines[i] == new_lines[j] {
            ops.push(Op::Same(i, j));
            i += 1;
            j += 1;
        } else if lcs[i + 1][j] >= lcs[i][j + 1] {
            ops.push(Op::Del(i));
            i += 1;
        } else {
            ops.push(Op::Add(j));
            j += 1;
        }
    }
    while i < n {
        ops.push(Op::Del(i));
        i += 1;
    }
    while j < m {
        ops.push(Op::Add(j));
        j += 1;
    }
    let mut out = format!("--- {path}\n+++ {path}\n");
    let mut k = 0usize;
    while k < ops.len() {
        if matches!(ops[k], Op::Same(..)) {
            k += 1;
            continue;
        }
        let start = k.saturating_sub(3);
        let mut end = k;
        let mut last_change = k;
        while end < ops.len() {
            if !matches!(ops[end], Op::Same(..)) {
                last_change = end;
            }
            if end - last_change >= 6 {
                break;
            }
            end += 1;
        }
        let end = (last_change + 4).min(ops.len());
        let (mut old_start, mut new_start) = (None, None);
        let mut old_count = 0usize;
        let mut new_count = 0usize;
        let mut body = String::new();
        for op in &ops[start..end] {
            match *op {
                Op::Same(oi, ni) => {
                    old_start.get_or_insert(oi);
                    new_start.get_or_insert(ni);
                    old_count += 1;
                    new_count += 1;
                    body.push_str(&format!(" {}\n", old_lines[oi]));
                }
                Op::Del(oi) => {
                    old_start.get_or_insert(oi);
                    old_count += 1;
                    body.push_str(&format!("-{}\n", old_lines[oi]));
                }
                Op::Add(ni) => {
                    new_start.get_or_insert(ni);
                    new_count += 1;
                    body.push_str(&format!("+{}\n", new_lines[ni]));
                }
            }
        }
        let old_start = old_start.map(|v| v + 1).unwrap_or(0);
        let new_start = new_start.map(|v| v + 1).unwrap_or(0);
        out.push_str(&format!(
            "@@ -{old_start},{old_count} +{new_start},{new_count} @@\n"
        ));
        out.push_str(&body);
        k = end;
    }
    out
}

fn atomic_write(path: &Path, text: &str) -> Res<()> {
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty());
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("module.ax");
    let dir = parent.unwrap_or_else(|| Path::new("."));
    let tmp = dir.join(format!(".{file_name}.axiom-fmt-{}.tmp", std::process::id()));
    std::fs::write(&tmp, text)
        .map_err(|e| FmtError::internal(format!("cannot write {}: {e}", tmp.display())))?;
    if let Err(e) = std::fs::rename(&tmp, path) {
        let _ = std::fs::remove_file(&tmp);
        return Err(FmtError::internal(format!(
            "cannot replace {}: {e}",
            path.display()
        )));
    }
    Ok(())
}

struct Plan {
    path: String,
    formatted: String,
    changed: bool,
    diff: String,
}

struct Options {
    paths: Vec<String>,
    check: bool,
    json: bool,
}

fn parse_args(args: &[String]) -> Res<Options> {
    let mut o = Options {
        paths: Vec::new(),
        check: false,
        json: false,
    };
    let mut i = 1;
    while i < args.len() {
        let arg = &args[i];
        match arg.as_str() {
            "--check" => o.check = true,
            "--format=json" => o.json = true,
            "--format=text" => o.json = false,
            "--format" => {
                i += 1;
                match args.get(i).map(String::as_str) {
                    Some("json") => o.json = true,
                    Some("text") => o.json = false,
                    _ => return Err(FmtError::usage(USAGE)),
                }
            }
            other if other.starts_with('-') => {
                return Err(FmtError::usage(format!("unknown option {other}; {USAGE}")));
            }
            path => o.paths.push(path.to_string()),
        }
        i += 1;
    }
    Ok(o)
}

fn json_report(status: &str, changed: &[String], diff: &str) -> String {
    let list = changed
        .iter()
        .map(|p| json_string(p))
        .collect::<Vec<_>>()
        .join(",");
    let document = outcome::document(status, &[], None);
    // Additive fields of `axiom.diagnostics.v1`.
    let mut out = document;
    out.pop();
    out.push_str(&format!(
        ",\"changed_files\":[{}],\"diff\":{}}}",
        list,
        json_string(diff)
    ));
    out
}

fn run(args: &[String]) -> Res<i32> {
    let options = parse_args(args)?;
    let paths = expand_paths(&options.paths)?;
    let mut plans = Vec::new();
    for path in &paths {
        let original = std::fs::read_to_string(path).map_err(|e| {
            FmtError::input(Diagnostic::new(
                Kind::InvalidInput,
                format!("cannot read {path}: {e}"),
            ))
        })?;
        let formatted = format_source(&original).map_err(|mut e| {
            e.diagnostic.set_file_if_missing(path.clone());
            e
        })?;
        let changed = formatted != original;
        let diff = if changed {
            unified_diff(&normalize_path(path), &original, &formatted)
        } else {
            String::new()
        };
        plans.push(Plan {
            path: path.clone(),
            formatted,
            changed,
            diff,
        });
    }
    let changed_paths: Vec<String> = plans
        .iter()
        .filter(|p| p.changed)
        .map(|p| normalize_path(&p.path))
        .collect();
    let full_diff = plans
        .iter()
        .filter(|p| p.changed)
        .map(|p| p.diff.clone())
        .collect::<Vec<_>>()
        .join("");
    if options.check {
        let status = if changed_paths.is_empty() {
            "ok"
        } else {
            "unformatted"
        };
        if options.json {
            super::write_stdout_json(&json_report(status, &changed_paths, &full_diff));
        } else {
            for path in &changed_paths {
                println!("{path}");
            }
        }
        return Ok(if changed_paths.is_empty() { 0 } else { 1 });
    }
    for plan in &plans {
        if plan.changed {
            atomic_write(Path::new(&plan.path), &plan.formatted)?;
        }
    }
    if options.json {
        super::write_stdout_json(&json_report("ok", &changed_paths, &full_diff));
    } else {
        for path in &changed_paths {
            println!("{path}");
        }
    }
    Ok(0)
}

pub(super) fn main(args: Vec<String>) -> i32 {
    let json = super::args_format_json(&args);
    match run(&args) {
        Ok(code) => code,
        Err(error) => {
            if json {
                let mut report = outcome::document("rejected", &[error.diagnostic], None);
                report.pop();
                report.push_str(",\"changed_files\":[],\"diff\":\"\"}");
                super::write_stdout_json(&report);
            } else {
                eprintln!("error: {}", error.diagnostic);
            }
            error.code
        }
    }
}
