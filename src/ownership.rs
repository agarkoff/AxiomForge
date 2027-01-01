//! Ownership, borrow and task-boundary checking (stage 6c, memory model M3).
//!
//! The checks run after type checking and before SMT obligations. They are
//! deliberately independent of SMT: they only reason about bindings, explicit
//! `move`, borrowed views `view T` and the task boundary (`spawn`).
use super::*;
use std::collections::BTreeMap as BMap;

const BOUND: usize = usize::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Source {
    owner: usize,
    version: u64,
}

#[derive(Clone)]
struct Binding {
    name: String,
    ty: Ty,
    view: bool,
    _is_param: bool,
    is_view_param: bool,
    is_array_param: bool,
    moved: bool,
    version: u64,
    sources: Vec<Source>,
    stale: bool,
}

#[derive(Clone)]
struct Flow {
    scopes: Vec<Map<String, usize>>,
    vars: BMap<usize, Binding>,
}

impl Flow {
    fn new() -> Self {
        Self {
            scopes: vec![Map::new()],
            vars: BMap::new(),
        }
    }
    fn lookup(&self, name: &str) -> Option<usize> {
        for scope in self.scopes.iter().rev() {
            if let Some(id) = scope.get(name) {
                return Some(*id);
            }
        }
        None
    }
    fn push_scope(&mut self) {
        self.scopes.push(Map::new());
    }
    fn pop_scope(&mut self) {
        self.scopes.pop();
    }
}

struct Checker<'a> {
    funs: &'a Map<String, Fun>,
    procs: &'a Map<String, Proc>,
    next_id: usize,
    next_version: u64,
    out_is_view: bool,
}

struct RawDiag {
    message: String,
}

impl From<String> for RawDiag {
    fn from(message: String) -> Self {
        Self { message }
    }
}
impl From<&str> for RawDiag {
    fn from(message: &str) -> Self {
        Self {
            message: message.to_string(),
        }
    }
}
type C<T> = Result<T, RawDiag>;

fn is_copy(ty: &Ty) -> bool {
    matches!(ty, Ty::Bool | Ty::Int(..) | Ty::Task(_) | Ty::Channel(_))
}

fn is_view(ty: &Ty) -> bool {
    matches!(ty, Ty::View(_))
}

fn is_array(ty: &Ty) -> bool {
    matches!(ty, Ty::Array(_) | Ty::Slice(_))
}

fn nested_view(ty: &Ty) -> bool {
    fn contains(ty: &Ty) -> bool {
        match ty {
            Ty::View(_) => true,
            Ty::Array(i) | Ty::Slice(i) | Ty::Option(i) | Ty::List(i) => contains(i),
            Ty::Result(a, b) => contains(a) || contains(b),
            Ty::Map(k, v) => contains(k) || contains(v),
            _ => false,
        }
    }
    match ty {
        Ty::View(inner) => contains(inner),
        Ty::Array(i) | Ty::Slice(i) | Ty::Option(i) | Ty::List(i) => nested_view(i),
        Ty::Result(a, b) => nested_view(a) || nested_view(b),
        Ty::Map(k, v) => nested_view(k) || nested_view(v),
        _ => false,
    }
}

fn leaf_name(x: &E) -> Option<&str> {
    let (op, _) = split_node_id(x.0.as_str());
    if x.1.is_empty()
        && !op.starts_with('@')
        && !op.starts_with("record_new:")
        && !op.starts_with("enum_new:")
    {
        Some(op)
    } else {
        None
    }
}

impl<'a> Checker<'a> {
    fn new(funs: &'a Map<String, Fun>, procs: &'a Map<String, Proc>) -> Self {
        Self {
            funs,
            procs,
            next_id: 1,
            next_version: 1,
            out_is_view: false,
        }
    }
    fn fresh_id(&mut self) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        id
    }
    fn bump(&mut self) -> u64 {
        let version = self.next_version;
        self.next_version += 1;
        version
    }
    fn declare(&mut self, flow: &mut Flow, name: &str, mut binding: Binding) -> usize {
        let id = self.fresh_id();
        if binding.view && !binding.is_view_param {
            for source in &mut binding.sources {
                if source.owner == BOUND {
                    *source = Source {
                        owner: BOUND,
                        version: 0,
                    };
                }
            }
        }
        flow.vars.insert(id, binding);
        flow.scopes.last_mut().unwrap().insert(name.to_string(), id);
        id
    }
    fn bind_param(&mut self, flow: &mut Flow, name: &str, ty: &Ty) -> C<()> {
        let id = self.fresh_id();
        let view = is_view(ty);
        let binding = Binding {
            name: name.to_string(),
            ty: ty.clone(),
            view,
            _is_param: true,
            is_view_param: view,
            is_array_param: matches!(ty, Ty::Array(_)),
            moved: false,
            version: 0,
            sources: if view {
                vec![Source {
                    owner: id,
                    version: 0,
                }]
            } else {
                vec![]
            },
            stale: false,
        };
        flow.vars.insert(id, binding);
        flow.scopes.last_mut().unwrap().insert(name.to_string(), id);
        Ok(())
    }
    fn binding(&self, flow: &Flow, id: usize) -> C<Binding> {
        flow.vars
            .get(&id)
            .cloned()
            .ok_or_else(|| "ownership: unknown binding".into())
    }
    fn validate_use(&self, flow: &Flow, id: usize) -> C<()> {
        if id == BOUND {
            return Ok(());
        }
        let binding = self.binding(flow, id)?;
        if binding.moved {
            return Err(format!("ownership: use of moved value {}", binding.name).into());
        }
        if binding.stale {
            return Err(format!(
                "ownership: view {} is invalidated along a branch or loop",
                binding.name
            )
            .into());
        }
        if binding.view {
            for source in &binding.sources {
                if source.owner == BOUND {
                    continue;
                }
                let owner = self.binding(flow, source.owner)?;
                if owner.is_view_param {
                    continue;
                }
                if owner.moved {
                    return Err(format!(
                        "ownership: view {} borrows {}, which was moved",
                        binding.name, owner.name
                    )
                    .into());
                }
                if owner.version != source.version || owner.stale {
                    return Err(format!(
                        "ownership: view {} borrows {}, which was reassigned",
                        binding.name, owner.name
                    )
                    .into());
                }
            }
        }
        Ok(())
    }
    fn do_move(&mut self, flow: &mut Flow, name: &str) -> C<()> {
        let Some(id) = flow.lookup(name) else {
            return Err(format!("ownership: move expects a local variable, unknown {name}").into());
        };
        if id == BOUND {
            return Ok(());
        }
        self.validate_use(flow, id)?;
        let binding = self.binding(flow, id)?;
        if binding.view {
            return Err(format!("ownership: cannot move view {name}; use to_owned({name})").into());
        }
        if binding.is_array_param || matches!(binding.ty, Ty::Array(_)) {
            return Err(format!("ownership: cannot move borrowed array parameter {name}").into());
        }
        if is_copy(&binding.ty) {
            return Err(
                format!("ownership: {name} is Copy; move applies to owned heap values").into(),
            );
        }
        let version = self.bump();
        if let Some(b) = flow.vars.get_mut(&id) {
            b.moved = true;
            b.version = version;
        }
        Ok(())
    }
    fn check_expr(&mut self, x: &E, flow: &mut Flow) -> C<()> {
        let (op, _) = split_node_id(x.0.as_str());
        if op == "text_lit" {
            return Ok(());
        }
        if op == "move" {
            if x.1.len() != 1 {
                return Err("ownership: move expects one variable".into());
            }
            let Some(name) = leaf_name(&x.1[0]) else {
                return Err("ownership: move expects a variable name".into());
            };
            return self.do_move(flow, name);
        }
        if let Some(name) = leaf_name(x) {
            if let Some(id) = flow.lookup(name) {
                self.validate_use(flow, id)?;
            }
            return Ok(());
        }
        if op.starts_with("record_new:") {
            for pair in x.1.chunks(2) {
                if pair.len() == 2 {
                    self.check_expr(&pair[1], flow)?;
                }
            }
            return Ok(());
        }
        if op == "record_update" {
            if x.1.is_empty() {
                return Err("ownership: malformed record update".into());
            }
            self.check_expr(&x.1[0], flow)?;
            for pair in x.1[1..].chunks(2) {
                if pair.len() == 2 {
                    self.check_expr(&pair[1], flow)?;
                }
            }
            return Ok(());
        }
        if op == "field" {
            if x.1.is_empty() {
                return Err("ownership: malformed field access".into());
            }
            return self.check_expr(&x.1[0], flow);
        }
        if is_index_op(op) {
            if x.1.len() != 2 {
                return Err("ownership: malformed index".into());
            }
            self.check_expr(&x.1[0], flow)?;
            return self.check_expr(&x.1[1], flow);
        }
        if op == "match" {
            if x.1.is_empty() {
                return Err("ownership: malformed match".into());
            }
            self.check_expr(&x.1[0], flow)?;
            for arm in &x.1[1..] {
                let rest = arm
                    .0
                    .strip_prefix("arm:")
                    .ok_or("ownership: malformed match arm")?;
                let (_, pats) = rest.split_once(':').unwrap_or(("", ""));
                flow.push_scope();
                if !pats.is_empty() {
                    for pat in pats.split(',').filter(|p| !p.is_empty()) {
                        flow.scopes
                            .last_mut()
                            .unwrap()
                            .insert(pat.to_string(), BOUND);
                    }
                }
                let body = arm.1.first().ok_or("ownership: malformed match arm body")?;
                let result = self.check_expr(body, flow);
                flow.pop_scope();
                result?;
            }
            return Ok(());
        }
        if op == "forall_b" || op == "exists_b" {
            if x.1.len() != 4 {
                return Err("ownership: malformed bounded quantifier".into());
            }
            self.check_expr(&x.1[1], flow)?;
            self.check_expr(&x.1[2], flow)?;
            flow.push_scope();
            flow.scopes
                .last_mut()
                .unwrap()
                .insert(x.1[0].0.clone(), BOUND);
            let result = self.check_expr(&x.1[3], flow);
            flow.pop_scope();
            return result;
        }
        if op == "forall_u" || op == "exists_u" {
            if x.1.len() != 2 {
                return Err("ownership: malformed quantifier".into());
            }
            flow.push_scope();
            flow.scopes
                .last_mut()
                .unwrap()
                .insert(x.1[0].0.clone(), BOUND);
            let result = self.check_expr(&x.1[1], flow);
            flow.pop_scope();
            return result;
        }
        if op.starts_with("@typed:") {
            if x.1.len() != 1 {
                return Err("ownership: malformed typed expression".into());
            }
            return self.check_expr(&x.1[0], flow);
        }
        if let Some(name) = op.strip_prefix('@')
            && let Some(f) = self.funs.get(name)
        {
            for ((formal, pty), arg) in f.args.iter().zip(&x.1) {
                if is_view(pty) && split_node_id(arg.0.as_str()).0 == "move" {
                    return Err(format!(
                        "ownership: view parameter {formal} of {name} borrows its argument; move is not allowed"
                    )
                    .into());
                }
            }
            for child in &x.1 {
                self.check_expr(child, flow)?;
            }
            return Ok(());
        }
        for child in &x.1 {
            self.check_expr(child, flow)?;
        }
        Ok(())
    }
    fn merge_sources(out: &mut Vec<Source>, extra: Vec<Source>) {
        for source in extra {
            if !out.contains(&source) {
                out.push(source);
            }
        }
    }
    fn call_view_sources(
        &mut self,
        formals: &[(String, Ty)],
        args: &[E],
        flow: &Flow,
    ) -> C<Vec<Source>> {
        if formals.len() != args.len() {
            return Err("ownership: arity mismatch in view call".into());
        }
        let mut out = vec![];
        let mut any_view = false;
        for ((_, pty), arg) in formals.iter().zip(args) {
            if is_view(pty) {
                any_view = true;
                let sources = self.static_view_sources(arg, flow)?;
                Self::merge_sources(&mut out, sources);
            }
        }
        if !any_view {
            return Err(
                "ownership: a view can only be bound to a view parameter/result of a view-returning function"
                    .into(),
            );
        }
        Ok(out)
    }
    fn static_view_sources(&mut self, x: &E, flow: &Flow) -> C<Vec<Source>> {
        let (op, _) = split_node_id(x.0.as_str());
        if op == "text_lit" {
            return Err(
                "ownership: a view must borrow a named variable or a view-returning call".into(),
            );
        }
        if op == "move" {
            return Err("ownership: cannot bind a view to move".into());
        }
        if op == "@to_owned" || op == "to_owned" {
            return Err(
                "ownership: to_owned returns an owned value, not a view; bind it to an owned variable"
                    .into(),
            );
        }
        if op == "@typed:" || op.starts_with("@typed:") {
            return Err("ownership: malformed view expression".into());
        }
        if let Some(name) = leaf_name(x) {
            let Some(id) = flow.lookup(name) else {
                return Err(format!(
                    "ownership: view must borrow a named variable, {name} is not a local binding"
                )
                .into());
            };
            if id == BOUND {
                return Err("ownership: a pattern or quantified variable cannot be the source of a returning view".into());
            }
            let binding = self.binding(flow, id)?;
            if binding.view {
                return Ok(binding.sources);
            }
            return Ok(vec![Source {
                owner: id,
                version: binding.version,
            }]);
        }
        if op == "if" {
            if x.1.len() != 3 {
                return Err("ownership: malformed if".into());
            }
            let mut out = self.static_view_sources(&x.1[1], flow)?;
            let other = self.static_view_sources(&x.1[2], flow)?;
            Self::merge_sources(&mut out, other);
            return Ok(out);
        }
        if op == "match" {
            let mut out = vec![];
            let mut first = true;
            for arm in x.1.iter().skip(1) {
                let rest = arm
                    .0
                    .strip_prefix("arm:")
                    .ok_or("ownership: malformed match arm")?;
                let (_, pats) = rest.split_once(':').unwrap_or(("", ""));
                let mut inner = flow.clone();
                inner.push_scope();
                if !pats.is_empty() {
                    for pat in pats.split(',').filter(|p| !p.is_empty()) {
                        inner
                            .scopes
                            .last_mut()
                            .unwrap()
                            .insert(pat.to_string(), BOUND);
                    }
                }
                let body = arm.1.first().ok_or("ownership: malformed match arm body")?;
                let sources = self.static_view_sources(body, &inner)?;
                Self::merge_sources(&mut out, sources);
                first = false;
            }
            if first {
                return Err("ownership: empty match cannot produce a view".into());
            }
            return Ok(out);
        }
        if let Some(name) = op.strip_prefix('@') {
            let Some(f) = self.funs.get(name) else {
                return Err(format!(
                    "ownership: view must borrow a named variable or view-returning function, {name} is not usable here"
                )
                .into());
            };
            if !matches!(f.out, Ty::View(_)) {
                return Err(format!(
                    "ownership: function {name} returns an owned value, not a view; use to_owned or bind it first"
                )
                .into());
            }
            return self.call_view_sources(&f.args, &x.1, flow);
        }
        if op == "field" || is_index_op(op) {
            if x.1.is_empty() {
                return Err("ownership: malformed view projection".into());
            }
            return self.static_view_sources(&x.1[0], flow);
        }
        Err("ownership: a view must borrow a named variable or a view-returning call".into())
    }
    fn expr_yields_view(&self, x: &E, flow: &Flow) -> bool {
        let (op, _) = split_node_id(x.0.as_str());
        if op == "to_owned" || op == "@to_owned" || op == "move" || op == "text_lit" {
            return false;
        }
        if let Some(name) = leaf_name(x) {
            if let Some(id) = flow.lookup(name)
                && id != BOUND
                && let Some(b) = flow.vars.get(&id)
            {
                return b.view;
            }
            return false;
        }
        if let Some(name) = op.strip_prefix('@') {
            if let Some(f) = self.funs.get(name) {
                return matches!(f.out, Ty::View(_));
            }
            return false;
        }
        if op == "if" && x.1.len() == 3 {
            return self.expr_yields_view(&x.1[1], flow) || self.expr_yields_view(&x.1[2], flow);
        }
        if op == "match" {
            return x.1.iter().skip(1).any(|arm| {
                arm.1
                    .first()
                    .is_some_and(|body| self.expr_yields_view(body, flow))
            });
        }
        if op.starts_with("@typed:") && x.1.len() == 1 {
            return self.expr_yields_view(&x.1[0], flow);
        }
        if op == "field" || is_index_op(op) {
            return x
                .1
                .first()
                .is_some_and(|base| self.expr_yields_view(base, flow));
        }
        false
    }
    fn reject_moves_in_contract(&mut self, x: &E, flow: &mut Flow) -> C<()> {
        let (op, _) = split_node_id(x.0.as_str());
        if op == "move" {
            return Err("ownership: move is not allowed in contracts".into());
        }
        if op == "match" {
            self.check_expr(x, flow)?;
            return Ok(());
        }
        self.check_expr(x, flow)
    }
    fn check_stmts(&mut self, stmts: &[Stmt], flow: &mut Flow) -> C<()> {
        for stmt in stmts {
            self.check_stmt(stmt, flow)?;
        }
        Ok(())
    }
    fn check_stmt(&mut self, stmt: &Stmt, flow: &mut Flow) -> C<()> {
        match stmt {
            Stmt::Let {
                name,
                ty,
                init,
                mutable,
            } => {
                if nested_view(ty) {
                    return Err(
                        format!("ownership: {name}: nested view types are not supported").into(),
                    );
                }
                let init_op = split_node_id(init.0.as_str()).0;
                if is_view(ty) {
                    if init_op == "move" {
                        return Err(format!(
                            "ownership: cannot bind view {name} to move; a view borrows a named value"
                        )
                        .into());
                    }
                    self.check_expr(init, flow)?;
                    let sources = self.static_view_sources(init, flow)?;
                    self.declare(
                        flow,
                        name,
                        Binding {
                            name: name.clone(),
                            ty: ty.clone(),
                            view: true,
                            _is_param: false,
                            is_view_param: false,
                            is_array_param: false,
                            moved: false,
                            version: 0,
                            sources,
                            stale: false,
                        },
                    );
                } else {
                    if init_op == "move" && is_copy(ty) {
                        return Err(format!(
                            "ownership: {name}: Bool/Integer are Copy; move applies to owned heap values"
                        )
                        .into());
                    }
                    self.check_expr(init, flow)?;
                    self.declare(
                        flow,
                        name,
                        Binding {
                            name: name.clone(),
                            ty: ty.clone(),
                            view: false,
                            _is_param: false,
                            is_view_param: false,
                            is_array_param: false,
                            moved: false,
                            version: 0,
                            sources: vec![],
                            stale: false,
                        },
                    );
                }
                let _ = mutable;
            }
            Stmt::Assign { name, value } => {
                let Some(id) = flow.lookup(name) else {
                    return Err(format!("ownership: unknown variable {name}").into());
                };
                let target = self.binding(flow, id)?;
                if target.view {
                    if split_node_id(value.0.as_str()).0 == "move" {
                        return Err(format!(
                            "ownership: cannot assign move to view {name}; a view borrows a named value"
                        )
                        .into());
                    }
                    self.check_expr(value, flow)?;
                    let sources = self.static_view_sources(value, flow)?;
                    if let Some(b) = flow.vars.get_mut(&id) {
                        b.sources = sources;
                        b.stale = false;
                        b.moved = false;
                    }
                } else {
                    self.check_expr(value, flow)?;
                    let version = self.bump();
                    if let Some(b) = flow.vars.get_mut(&id) {
                        b.version = version;
                        b.moved = false;
                        b.stale = false;
                        b.sources.clear();
                    }
                }
            }
            Stmt::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                if let Some(id) = flow.lookup(array) {
                    self.validate_use(flow, id)?;
                }
                self.check_expr(index, flow)?;
                self.check_expr(value, flow)?;
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                self.check_expr(cond, flow)?;
                let start = flow.clone();
                let mut then_flow = start.clone();
                then_flow.push_scope();
                self.check_stmts(then_body, &mut then_flow)?;
                then_flow.pop_scope();
                let mut else_flow = start.clone();
                else_flow.push_scope();
                self.check_stmts(else_body, &mut else_flow)?;
                else_flow.pop_scope();
                let ids: Vec<usize> = start.vars.keys().copied().collect();
                for id in ids {
                    let Some(sb) = start.vars.get(&id).cloned() else {
                        continue;
                    };
                    let tb = then_flow
                        .vars
                        .get(&id)
                        .cloned()
                        .unwrap_or_else(|| sb.clone());
                    let eb = else_flow
                        .vars
                        .get(&id)
                        .cloned()
                        .unwrap_or_else(|| sb.clone());
                    let moved = tb.moved || eb.moved;
                    let changed = tb.version != sb.version || eb.version != sb.version;
                    let view_changed = tb.sources != sb.sources
                        || eb.sources != sb.sources
                        || tb.stale
                        || eb.stale;
                    let new_version = if changed { Some(self.bump()) } else { None };
                    if let Some(b) = flow.vars.get_mut(&id) {
                        b.moved = moved;
                        if !b.view {
                            if let Some(version) = new_version {
                                b.version = version;
                            }
                        } else if view_changed {
                            b.stale = true;
                        }
                    }
                }
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                let start = flow.clone();
                let mut probe = start.clone();
                probe.push_scope();
                let first = self.check_stmts(body, &mut probe);
                probe.pop_scope();
                first?;
                let mut head = start.clone();
                let ids: Vec<usize> = start.vars.keys().copied().collect();
                for id in ids {
                    let sb = start.vars[&id].clone();
                    let Some(pb) = probe.vars.get(&id).cloned() else {
                        continue;
                    };
                    let changed = pb.version != sb.version
                        || pb.moved != sb.moved
                        || pb.sources != sb.sources
                        || pb.stale != sb.stale;
                    let new_version = if changed && !sb.view {
                        Some(self.bump())
                    } else {
                        None
                    };
                    if let Some(b) = head.vars.get_mut(&id) {
                        b.moved = sb.moved || pb.moved;
                        if !b.view {
                            if let Some(version) = new_version {
                                b.version = version;
                            }
                        } else if pb.sources != sb.sources || pb.stale || sb.stale {
                            b.stale = true;
                        }
                    }
                }
                head.scopes = start.scopes.clone();
                let mut check = head.clone();
                self.check_expr(cond, &mut check)?;
                for inv in invariants {
                    self.check_expr(inv, &mut check)?;
                }
                for dec in decreases {
                    self.check_expr(dec, &mut check)?;
                }
                check.push_scope();
                let second = self.check_stmts(body, &mut check);
                check.pop_scope();
                second?;
                let mut post = head;
                for (id, hb) in post.vars.iter_mut() {
                    let Some(cb) = check.vars.get(id) else {
                        continue;
                    };
                    if cb.moved {
                        hb.moved = true;
                    }
                    if !hb.view && cb.version != hb.version {
                        hb.version = self.bump();
                    }
                    if hb.view && (cb.sources != hb.sources || cb.stale) {
                        hb.stale = true;
                    }
                }
                post.scopes = start.scopes.clone();
                *flow = post;
            }
            Stmt::Assert(cond, _, _) => {
                self.check_expr(cond, flow)?;
            }
            Stmt::Return(value) => {
                if self.out_is_view {
                    let value = value
                        .as_ref()
                        .ok_or("ownership: returning a view requires a value")?;
                    if split_node_id(value.0.as_str()).0 == "move" {
                        return Err("ownership: cannot return move as a view".into());
                    }
                    self.check_expr(value, flow)?;
                    let sources = self.static_view_sources(value, flow)?;
                    for source in &sources {
                        if source.owner == BOUND {
                            return Err(
                                "ownership: cannot return a view of a pattern or quantified variable"
                                    .into(),
                            );
                        }
                        let owner = self.binding(flow, source.owner)?;
                        if !owner.is_view_param {
                            return Err(format!(
                                "ownership: cannot return a view of local or owned value {}; only view parameters may be returned",
                                owner.name
                            )
                            .into());
                        }
                    }
                } else if let Some(value) = value {
                    self.check_expr(value, flow)?;
                }
            }
            Stmt::Block(body) => {
                flow.push_scope();
                let result = self.check_stmts(body, flow);
                flow.pop_scope();
                result?;
            }
            Stmt::Break | Stmt::Continue => {}
            Stmt::Provide { bindings, body } => {
                for (_, provider) in bindings {
                    self.check_expr(provider, flow)?;
                }
                flow.push_scope();
                let result = self.check_stmts(body, flow);
                flow.pop_scope();
                result?;
            }
            Stmt::Call { proc, args, mode } => {
                if registry::builtin_proc(proc).is_some() {
                    for arg in args {
                        self.check_expr(arg, flow)?;
                    }
                    match mode {
                        CallMode::Discard => {}
                        CallMode::Bind { name, ty, mutable } => {
                            if nested_view(ty) {
                                return Err(format!(
                                    "ownership: {name}: nested view types are not supported"
                                )
                                .into());
                            }
                            self.declare(
                                flow,
                                name,
                                Binding {
                                    name: name.clone(),
                                    ty: ty.clone(),
                                    view: is_view(ty),
                                    _is_param: false,
                                    is_view_param: false,
                                    is_array_param: false,
                                    moved: false,
                                    version: 0,
                                    sources: vec![],
                                    stale: false,
                                },
                            );
                            let _ = mutable;
                        }
                        CallMode::Assign { name } => {
                            if let Some(id) = flow.lookup(name) {
                                let target = self.binding(flow, id)?;
                                if target.view {
                                    if let Some(b) = flow.vars.get_mut(&id) {
                                        b.stale = true;
                                    }
                                } else {
                                    let version = self.bump();
                                    if let Some(b) = flow.vars.get_mut(&id) {
                                        b.version = version;
                                        b.moved = false;
                                    }
                                }
                            }
                        }
                    }
                    return Ok(());
                }
                let Some(callee) = self.procs.get(proc) else {
                    return Err(format!("ownership: unknown procedure {proc}").into());
                };
                if args.len() != callee.args.len() {
                    return Err(format!("ownership: wrong arity in call to {proc}").into());
                }
                for ((formal, pty), arg) in callee.args.iter().zip(args) {
                    if is_array(pty) && matches!(pty, Ty::Array(_)) {
                        if split_node_id(arg.0.as_str()).0 == "move" {
                            return Err(format!(
                                "ownership: array argument {formal} is borrowed, not moved"
                            )
                            .into());
                        }
                        self.check_expr(arg, flow)?;
                    } else if is_view(pty) {
                        if split_node_id(arg.0.as_str()).0 == "move" {
                            return Err(format!(
                                "ownership: view parameter {formal} borrows its argument; move is not allowed"
                            )
                            .into());
                        }
                        self.check_expr(arg, flow)?;
                    } else {
                        self.check_expr(arg, flow)?;
                    }
                }
                match mode {
                    CallMode::Discard => {}
                    CallMode::Bind { name, ty, mutable } => {
                        if nested_view(ty) {
                            return Err(format!(
                                "ownership: {name}: nested view types are not supported"
                            )
                            .into());
                        }
                        if is_view(ty) {
                            if !matches!(callee.out, Some(Ty::View(_))) {
                                return Err(format!(
                                    "ownership: cannot bind view {name} to a call returning an owned value"
                                )
                                .into());
                            }
                            let sources = self.call_view_sources(&callee.args, args, flow)?;
                            self.declare(
                                flow,
                                name,
                                Binding {
                                    name: name.clone(),
                                    ty: ty.clone(),
                                    view: true,
                                    _is_param: false,
                                    is_view_param: false,
                                    is_array_param: false,
                                    moved: false,
                                    version: 0,
                                    sources,
                                    stale: false,
                                },
                            );
                        } else {
                            if matches!(callee.out, Some(Ty::View(_))) {
                                return Err(format!(
                                    "ownership: call to {proc} returns a view; bind it to view T or use to_owned"
                                )
                                .into());
                            }
                            self.declare(
                                flow,
                                name,
                                Binding {
                                    name: name.clone(),
                                    ty: ty.clone(),
                                    view: false,
                                    _is_param: false,
                                    is_view_param: false,
                                    is_array_param: false,
                                    moved: false,
                                    version: 0,
                                    sources: vec![],
                                    stale: false,
                                },
                            );
                        }
                        let _ = mutable;
                    }
                    CallMode::Assign { name } => {
                        if let Some(id) = flow.lookup(name) {
                            let target = self.binding(flow, id)?;
                            if target.view {
                                if !matches!(callee.out, Some(Ty::View(_))) {
                                    return Err(format!(
                                        "ownership: cannot assign an owned call result to view {name}"
                                    )
                                    .into());
                                }
                                let sources = self.call_view_sources(&callee.args, args, flow)?;
                                if let Some(b) = flow.vars.get_mut(&id) {
                                    b.sources = sources;
                                    b.stale = false;
                                }
                            } else {
                                if matches!(callee.out, Some(Ty::View(_))) {
                                    return Err(format!(
                                        "ownership: call to {proc} returns a view; owned variable {name} requires to_owned"
                                    )
                                    .into());
                                }
                                let version = self.bump();
                                if let Some(b) = flow.vars.get_mut(&id) {
                                    b.version = version;
                                    b.moved = false;
                                }
                            }
                        }
                    }
                }
            }
            Stmt::Spawn {
                proc,
                args,
                name,
                ty,
                mutable: _,
            } => {
                let Some(callee) = self.procs.get(proc) else {
                    return Err(format!("ownership: unknown spawned procedure {proc}").into());
                };
                if args.len() != callee.args.len() {
                    return Err(format!("ownership: wrong arity in spawn of {proc}").into());
                }
                for ((formal, pty), arg) in callee.args.iter().zip(args) {
                    if is_view(pty) || is_array(pty) {
                        return Err(format!(
                            "ownership: spawn worker {proc} parameter {formal} cannot be a view, array or slice"
                        )
                        .into());
                    }
                    let arg_op = split_node_id(arg.0.as_str()).0;
                    if arg_op == "move" {
                        self.check_expr(arg, flow)?;
                        continue;
                    }
                    if !is_copy(pty)
                        && let Some(name) = leaf_name(arg)
                        && flow.lookup(name).is_some()
                    {
                        return Err(format!(
                            "ownership: spawn argument {formal} transfers ownership of {name}; use move {name} or pass a fresh owned value"
                        )
                        .into());
                    }
                    if self.expr_yields_view(arg, flow) {
                        return Err(format!(
                            "ownership: view cannot cross the task boundary for {formal}; convert it with to_owned"
                        )
                        .into());
                    }
                    self.check_expr(arg, flow)?;
                }
                if let (Some(name), Some(ty)) = (name, ty) {
                    if nested_view(ty) {
                        return Err(format!(
                            "ownership: {name}: nested view types are not supported"
                        )
                        .into());
                    }
                    if is_view(ty) {
                        return Err("ownership: spawn handle must be an owned Task<T>".into());
                    }
                    self.declare(
                        flow,
                        name,
                        Binding {
                            name: name.clone(),
                            ty: ty.clone(),
                            view: false,
                            _is_param: false,
                            is_view_param: false,
                            is_array_param: false,
                            moved: false,
                            version: 0,
                            sources: vec![],
                            stale: false,
                        },
                    );
                }
            }
        }
        Ok(())
    }
    fn check_fun(&mut self, f: &Fun) -> C<()> {
        let mut flow = Flow::new();
        for (name, ty) in &f.args {
            self.bind_param(&mut flow, name, ty)?;
        }
        self.out_is_view = is_view(&f.out);
        self.reject_moves_in_contract(&f.p, &mut flow)?;
        self.reject_moves_in_contract(&f.q, &mut flow)?;
        if let Some(body) = &f.body {
            if self.out_is_view {
                if split_node_id(body.0.as_str()).0 == "move" {
                    return Err(
                        format!("ownership: {}: cannot return move as a view", f.name).into(),
                    );
                }
                self.check_expr(body, &mut flow)?;
                let sources = self.static_view_sources(body, &flow)?;
                for source in &sources {
                    if source.owner == BOUND {
                        return Err(format!(
                            "ownership: {}: cannot return a view of a pattern or quantified variable",
                            f.name
                        )
                        .into());
                    }
                    let owner = self.binding(&flow, source.owner)?;
                    if !owner.is_view_param {
                        return Err(format!(
                            "ownership: {}: cannot return a view of local or owned value {}; only view parameters may be returned",
                            f.name, owner.name
                        )
                        .into());
                    }
                }
            } else {
                self.check_expr(body, &mut flow)?;
            }
        }
        Ok(())
    }
    fn check_proc(&mut self, p: &Proc) -> C<()> {
        let mut flow = Flow::new();
        for (name, ty) in &p.args {
            self.bind_param(&mut flow, name, ty)?;
        }
        self.out_is_view = matches!(p.out, Some(Ty::View(_)));
        self.reject_moves_in_contract(&p.p, &mut flow)?;
        self.reject_moves_in_contract(&p.q, &mut flow)?;
        if let Some(dec) = &p.decreases {
            self.reject_moves_in_contract(dec, &mut flow)?;
        }
        self.check_stmts(&p.body, &mut flow)
    }
}

fn finish(err: RawDiag, loc: &Loc, symbol: &str) -> Diagnostic {
    crate::imp::locate_type(Diagnostic::new(Kind::Type, err.message), loc, symbol)
}

pub(crate) fn check_module(module: &Module) -> Vec<Diagnostic> {
    let funs: Map<String, Fun> = module
        .funs
        .iter()
        .map(|f| (f.name.clone(), f.clone()))
        .collect();
    let procs: Map<String, Proc> = module
        .procs
        .iter()
        .map(|p| (p.name.clone(), p.clone()))
        .collect();
    let mut diagnostics = Vec::new();
    for f in &module.funs {
        let mut checker = Checker::new(&funs, &procs);
        if let Err(error) = checker.check_fun(f) {
            diagnostics.push(finish(error, &f.loc, &f.name));
        }
    }
    for p in &module.procs {
        if p.external {
            continue;
        }
        let mut checker = Checker::new(&funs, &procs);
        if let Err(error) = checker.check_proc(p) {
            diagnostics.push(finish(error, &p.loc, &p.name));
        }
    }
    diagnostics
}
