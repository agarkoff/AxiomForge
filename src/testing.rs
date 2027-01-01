//! Semantic evaluator, contract test generation and effect providers for `axiom test`.
use super::*;
use axiom::cache::Json;
use std::cell::RefCell;
use std::collections::{BTreeMap as Map, VecDeque};
use std::io::{BufRead, Write};
use std::rc::Rc;
use std::time::{SystemTime, UNIX_EPOCH};

#[allow(dead_code)]
mod netclient {
    include!("network_client.rs");
}

pub(super) fn resolve_builtin_type(name: &str) -> Option<Ty> {
    match name {
        "std.test.CaptureConsole"
        | "std.test.MemFs"
        | "std.test.FixedClock"
        | "std.test.SeededRandom"
        | "std.test.MemoryScheduler"
        | "std.test.Network"
        | "std.test.ScriptedHost" => Some(Ty::Record(name.into())),
        "HostResponse" | "HostCall" | "std.test.HostResponse" | "std.test.HostCall" => Some(
            Ty::Record(name.strip_prefix("std.test.").unwrap_or(name).into()),
        ),
        "HostOutcome" | "std.test.HostOutcome" => Some(Ty::Enum("HostOutcome".into())),
        _ => None,
    }
}

pub(super) fn provider_type_for_effect(effect: &str) -> Option<Ty> {
    let name = match effect {
        "console" => "std.test.CaptureConsole",
        "file" => "std.test.MemFs",
        "clock" => "std.test.FixedClock",
        "random" => "std.test.SeededRandom",
        "scheduler" => "std.test.MemoryScheduler",
        "network" => "std.test.Network",
        "store" | "events" | "http" => "std.test.ScriptedHost",
        _ => return None,
    };
    Some(Ty::Record(name.into()))
}

const OBSERVATIONS: &[&str] = &[
    "console_text",
    "console_lines",
    "remaining_input",
    "fs_put",
    "fs_fault",
    "fs_read",
    "fs_read_text",
    "fs_list",
    "fs_writes",
    "clock_now",
    "clock_sleeps",
    "random_draws",
    "scheduler_events",
    "network_attempts",
    "network_remaining",
    "network_idempotent_hits",
    "host_calls",
    "host_remaining",
];

const CONSTRUCTORS: &[&str] = &[
    "std.test.CaptureConsole.new",
    "std.test.MemFs.new",
    "std.test.FixedClock.new",
    "std.test.SeededRandom.new",
    "std.test.MemoryScheduler.new",
    "std.test.Network.new",
    "std.test.ScriptedHost.new",
];

fn canonical_test_builtin(name: &str) -> &str {
    if let Some(rest) = name.strip_prefix("std.test.")
        && OBSERVATIONS.contains(&rest)
    {
        rest
    } else {
        name
    }
}

pub(super) fn is_test_builtin_name(name: &str) -> bool {
    let name = canonical_test_builtin(name);
    OBSERVATIONS.contains(&name) || CONSTRUCTORS.contains(&name)
}

fn provider_ty(name: &str) -> Ty {
    Ty::Record(name.into())
}

fn expect_args(name: &str, args: &[Ty], expected: &[Ty]) -> R<()> {
    if args.len() != expected.len() {
        return Err(format!(
            "{name} expects {} argument(s), got {}",
            expected.len(),
            args.len()
        )
        .into());
    }
    for (index, (actual, wanted)) in args.iter().zip(expected).enumerate() {
        if actual != wanted {
            return Err(format!(
                "{name}: argument {} has type {}, expected {}",
                index + 1,
                registry::format_ty(actual),
                registry::format_ty(wanted)
            )
            .into());
        }
    }
    Ok(())
}

pub(super) fn builtin_arg_types(name: &str) -> Option<Vec<Ty>> {
    let name = canonical_test_builtin(name);
    let int = Ty::Int(None, None);
    let text = Ty::Text;
    let bool_ty = Ty::Bool;
    let list_text = Ty::List(Box::new(Ty::Text));
    let console = provider_ty("std.test.CaptureConsole");
    let memfs = provider_ty("std.test.MemFs");
    let clock = provider_ty("std.test.FixedClock");
    let random = provider_ty("std.test.SeededRandom");
    let scheduler = provider_ty("std.test.MemoryScheduler");
    let network = provider_ty("std.test.Network");
    let host = provider_ty("std.test.ScriptedHost");
    let network_script = Ty::List(Box::new(Ty::Result(
        Box::new(Ty::Record("HttpResponse".into())),
        Box::new(Ty::Enum("NetworkError".into())),
    )));
    Some(match name {
        "std.test.CaptureConsole.new" => vec![list_text],
        "std.test.MemFs.new" | "std.test.MemoryScheduler.new" => vec![],
        "std.test.FixedClock.new" | "std.test.SeededRandom.new" => vec![int],
        "std.test.Network.new" => vec![network_script],
        "std.test.ScriptedHost.new" => {
            vec![Ty::List(Box::new(provider_ty("HostResponse")))]
        }
        "console_text" | "console_lines" | "remaining_input" => vec![console],
        "fs_put" => vec![memfs, text.clone(), text],
        "fs_fault" => vec![memfs, text, bool_ty, Ty::Text],
        "fs_read" | "fs_read_text" => vec![memfs, Ty::Text],
        "fs_list" | "fs_writes" => vec![memfs],
        "clock_now" | "clock_sleeps" => vec![clock],
        "random_draws" => vec![random],
        "scheduler_events" => vec![scheduler],
        "network_attempts" | "network_remaining" | "network_idempotent_hits" => vec![network],
        "host_calls" | "host_remaining" => vec![host],
        _ => return None,
    })
}

pub(super) fn builtin_result_type(name: &str, args: &[Ty]) -> R<Option<Ty>> {
    let name = canonical_test_builtin(name);
    let int = Ty::Int(None, None);
    let text = Ty::Text;
    let bool_ty = Ty::Bool;
    let list_text = Ty::List(Box::new(Ty::Text));
    let console = provider_ty("std.test.CaptureConsole");
    let memfs = provider_ty("std.test.MemFs");
    let clock = provider_ty("std.test.FixedClock");
    let random = provider_ty("std.test.SeededRandom");
    let scheduler = provider_ty("std.test.MemoryScheduler");
    let network = provider_ty("std.test.Network");
    let host = provider_ty("std.test.ScriptedHost");
    let network_script = Ty::List(Box::new(Ty::Result(
        Box::new(Ty::Record("HttpResponse".into())),
        Box::new(Ty::Enum("NetworkError".into())),
    )));
    let out = match name {
        "std.test.CaptureConsole.new" => {
            expect_args(name, args, &[list_text.clone()])?;
            console
        }
        "std.test.Network.new" => {
            expect_args(name, args, &[network_script])?;
            network.clone()
        }
        "std.test.MemFs.new" => {
            expect_args(name, args, &[])?;
            memfs
        }
        "std.test.FixedClock.new" => {
            expect_args(name, args, &[int.clone()])?;
            clock
        }
        "std.test.SeededRandom.new" => {
            expect_args(name, args, &[int.clone()])?;
            random
        }
        "std.test.MemoryScheduler.new" => {
            expect_args(name, args, &[])?;
            scheduler
        }
        "std.test.ScriptedHost.new" => {
            expect_args(
                name,
                args,
                &[Ty::List(Box::new(provider_ty("HostResponse")))],
            )?;
            host
        }
        "console_text" => {
            expect_args(name, args, std::slice::from_ref(&console))?;
            text
        }
        "console_lines" | "remaining_input" => {
            expect_args(name, args, std::slice::from_ref(&console))?;
            list_text
        }
        "fs_put" => {
            expect_args(name, args, &[memfs.clone(), text.clone(), text.clone()])?;
            memfs
        }
        "fs_fault" => {
            expect_args(
                name,
                args,
                &[memfs.clone(), text.clone(), bool_ty, text.clone()],
            )?;
            memfs
        }
        "fs_read" => {
            expect_args(name, args, &[memfs.clone(), text.clone()])?;
            Ty::Option(Box::new(Ty::Text))
        }
        "fs_read_text" => {
            expect_args(name, args, &[memfs.clone(), text.clone()])?;
            text
        }
        "fs_list" | "fs_writes" => {
            expect_args(name, args, std::slice::from_ref(&memfs))?;
            list_text
        }
        "clock_now" => {
            expect_args(name, args, std::slice::from_ref(&clock))?;
            int
        }
        "clock_sleeps" => {
            expect_args(name, args, std::slice::from_ref(&clock))?;
            Ty::List(Box::new(Ty::Int(None, None)))
        }
        "random_draws" => {
            expect_args(name, args, std::slice::from_ref(&random))?;
            Ty::List(Box::new(Ty::Int(None, None)))
        }
        "scheduler_events" => {
            expect_args(name, args, std::slice::from_ref(&scheduler))?;
            list_text
        }
        "network_attempts" => {
            expect_args(name, args, std::slice::from_ref(&network))?;
            list_text
        }
        "network_remaining" | "network_idempotent_hits" => {
            expect_args(name, args, std::slice::from_ref(&network))?;
            int
        }
        "host_calls" => {
            expect_args(name, args, std::slice::from_ref(&host))?;
            Ty::List(Box::new(provider_ty("HostCall")))
        }
        "host_remaining" => {
            expect_args(name, args, std::slice::from_ref(&host))?;
            int
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}

// ---------------------------------------------------------------------------
// Values and concrete evaluator
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Default)]
struct OrderedMap {
    entries: Vec<(Val, Val)>,
}

impl PartialEq for OrderedMap {
    fn eq(&self, other: &Self) -> bool {
        self.entries.len() == other.entries.len()
            && self
                .entries
                .iter()
                .all(|(key, value)| other.get(key) == Some(value))
    }
}

struct OrderedMapIter<'a> {
    inner: std::slice::Iter<'a, (Val, Val)>,
}

impl<'a> Iterator for OrderedMapIter<'a> {
    type Item = (&'a Val, &'a Val);
    fn next(&mut self) -> Option<Self::Item> {
        self.inner.next().map(|(key, value)| (key, value))
    }
}

impl OrderedMap {
    fn new() -> Self {
        Self { entries: Vec::new() }
    }
    fn len(&self) -> usize {
        self.entries.len()
    }
    fn get(&self, key: &Val) -> Option<&Val> {
        self.entries
            .iter()
            .find(|(candidate, _)| candidate == key)
            .map(|(_, value)| value)
    }
    fn contains_key(&self, key: &Val) -> bool {
        self.get(key).is_some()
    }
    fn insert(&mut self, key: Val, value: Val) {
        if let Some((_, slot)) = self
            .entries
            .iter_mut()
            .find(|(candidate, _)| *candidate == key)
        {
            *slot = value;
        } else {
            self.entries.push((key, value));
        }
    }
    fn remove(&mut self, key: &Val) -> Option<Val> {
        let position = self
            .entries
            .iter()
            .position(|(candidate, _)| candidate == key)?;
        Some(self.entries.remove(position).1)
    }
    fn iter(&self) -> OrderedMapIter<'_> {
        OrderedMapIter {
            inner: self.entries.iter(),
        }
    }
}

impl<'a> IntoIterator for &'a OrderedMap {
    type Item = (&'a Val, &'a Val);
    type IntoIter = OrderedMapIter<'a>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[derive(Clone, Debug)]
enum Val {
    Int(N),
    Bool(bool),
    Text(String),
    Bytes(Vec<u8>),
    Enum(String, String, Vec<Val>),
    Record(String, Map<String, Val>),
    List(Vec<Val>),
    Map(OrderedMap),
    Set(Vec<Val>),
    Array(Rc<RefCell<Vec<Val>>>),
    Slice(Vec<Val>),
    Handle(usize),
}

impl PartialEq for Val {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Text(a), Self::Text(b)) => a == b,
            (Self::Bytes(a), Self::Bytes(b)) => a == b,
            (Self::Enum(a, b, c), Self::Enum(d, e, f)) => a == d && b == e && c == f,
            (Self::Record(a, b), Self::Record(c, d)) => a == c && b == d,
            (Self::List(a), Self::List(b)) => a == b,
            (Self::Map(a), Self::Map(b)) => a == b,
            (Self::Set(a), Self::Set(b)) => {
                a.len() == b.len() && a.iter().all(|item| b.contains(item))
            }
            (Self::Array(a), Self::Array(b)) => *a.borrow() == *b.borrow(),
            (Self::Slice(a), Self::Slice(b)) => a == b,
            (Self::Handle(a), Self::Handle(b)) => a == b,
            _ => false,
        }
    }
}

impl Val {
    fn none() -> Val {
        Val::Enum("Option".into(), "None".into(), vec![])
    }
    fn some(v: Val) -> Val {
        Val::Enum("Option".into(), "Some".into(), vec![v])
    }
    fn ok(v: Val) -> Val {
        Val::Enum("Result".into(), "Ok".into(), vec![v])
    }
    fn err(v: Val) -> Val {
        Val::Enum("Result".into(), "Err".into(), vec![v])
    }
    fn as_int(&self) -> Result<&N, Fault> {
        match self {
            Val::Int(n) => Ok(n),
            _ => Err(Fault::Internal("expected Integer".into())),
        }
    }
    fn as_bool(&self) -> Result<bool, Fault> {
        match self {
            Val::Bool(b) => Ok(*b),
            _ => Err(Fault::Internal("expected Bool".into())),
        }
    }
    fn as_text(&self) -> Result<&str, Fault> {
        match self {
            Val::Text(s) => Ok(s),
            _ => Err(Fault::Internal("expected Text".into())),
        }
    }
    fn as_bytes(&self) -> Result<&[u8], Fault> {
        match self {
            Val::Bytes(data) => Ok(data),
            _ => Err(Fault::Internal("expected Bytes".into())),
        }
    }
    fn as_handle(&self) -> Result<usize, Fault> {
        match self {
            Val::Handle(id) => Ok(*id),
            _ => Err(Fault::Internal("expected provider handle".into())),
        }
    }
}

fn val_record(name: &str, fields: Vec<(&str, Val)>) -> Val {
    let mut map = Map::new();
    for (key, value) in fields {
        map.insert(key.to_string(), value);
    }
    Val::Record(name.to_string(), map)
}

fn record_get<'a>(value: &'a Val, name: &str, field: &str) -> Result<&'a Val, Fault> {
    match value {
        Val::Record(record_name, fields) if record_name == name => fields
            .get(field)
            .ok_or_else(|| Fault::Internal(format!("{name} is missing field {field}"))),
        _ => Err(Fault::Internal(format!("expected {name} record"))),
    }
}

fn val_map_from_pairs(pairs: &[(String, String)]) -> Val {
    let mut map = OrderedMap::new();
    for (key, value) in pairs {
        map.insert(Val::Text(key.clone()), Val::Text(value.clone()));
    }
    Val::Map(map)
}

fn val_map_to_pairs(value: &Val) -> Result<Vec<(String, String)>, Fault> {
    let Val::Map(map) = value else {
        return Err(Fault::Internal("expected Map<Text, Text>".into()));
    };
    let mut pairs = Vec::with_capacity(map.len());
    for (key, value) in map {
        let Val::Text(key) = key else {
            return Err(Fault::Internal("expected Text map key".into()));
        };
        pairs.push((key.clone(), value.as_text()?.to_string()));
    }
    Ok(pairs)
}

fn val_from_url_parts(parts: crate::protocol_codec::UrlParts) -> Val {
    val_record(
        "Url",
        vec![
            ("scheme", Val::Text(parts.scheme)),
            ("host", Val::Text(parts.host)),
            ("port", Val::Int(N::from(parts.port))),
            ("path", Val::Text(parts.path)),
            ("query", Val::Text(parts.query)),
            ("fragment", Val::Text(parts.fragment)),
        ],
    )
}

fn url_parts_from_val(value: &Val) -> Result<crate::protocol_codec::UrlParts, Fault> {
    Ok(crate::protocol_codec::UrlParts {
        scheme: record_get(value, "Url", "scheme")?.as_text()?.to_string(),
        host: record_get(value, "Url", "host")?.as_text()?.to_string(),
        port: record_get(value, "Url", "port")?
            .as_int()?
            .to_str_radix(10)
            .parse::<i64>()
            .map_err(|_| Fault::Internal("invalid Url.port".into()))?,
        path: record_get(value, "Url", "path")?.as_text()?.to_string(),
        query: record_get(value, "Url", "query")?.as_text()?.to_string(),
        fragment: record_get(value, "Url", "fragment")?.as_text()?.to_string(),
    })
}

fn val_from_http_request(parts: crate::protocol_codec::HttpRequestParts) -> Val {
    val_record(
        "HttpRequest",
        vec![
            ("method", Val::Text(parts.method)),
            ("path", Val::Text(parts.path)),
            ("query", Val::Text(parts.query)),
            ("headers", val_map_from_pairs(&parts.headers)),
            ("body", Val::Bytes(parts.body)),
        ],
    )
}

fn http_request_from_val(
    value: &Val,
) -> Result<(String, String, String, Vec<(String, String)>, Vec<u8>), Fault> {
    Ok((
        record_get(value, "HttpRequest", "method")?
            .as_text()?
            .to_string(),
        record_get(value, "HttpRequest", "path")?
            .as_text()?
            .to_string(),
        record_get(value, "HttpRequest", "query")?
            .as_text()?
            .to_string(),
        val_map_to_pairs(record_get(value, "HttpRequest", "headers")?)?,
        record_get(value, "HttpRequest", "body")?
            .as_bytes()?
            .to_vec(),
    ))
}

fn val_from_http_response(parts: crate::protocol_codec::HttpResponseParts) -> Val {
    val_record(
        "HttpResponse",
        vec![
            ("status", Val::Int(N::from(parts.status))),
            ("headers", val_map_from_pairs(&parts.headers)),
            ("body", Val::Bytes(parts.body)),
        ],
    )
}

fn http_response_from_val(value: &Val) -> Result<(i64, Vec<(String, String)>, Vec<u8>), Fault> {
    Ok((
        record_get(value, "HttpResponse", "status")?
            .as_int()?
            .to_str_radix(10)
            .parse::<i64>()
            .map_err(|_| Fault::Internal("invalid HttpResponse.status".into()))?,
        val_map_to_pairs(record_get(value, "HttpResponse", "headers")?)?,
        record_get(value, "HttpResponse", "body")?
            .as_bytes()?
            .to_vec(),
    ))
}

#[derive(Clone, Debug)]
enum Fault {
    Assert(Span, String),
    Test(String),
    Precondition(String),
    Io(String),
    Budget(String),
    Internal(String),
}

impl Fault {
    fn message(&self) -> String {
        match self {
            Self::Assert(_, m)
            | Self::Test(m)
            | Self::Precondition(m)
            | Self::Io(m)
            | Self::Budget(m)
            | Self::Internal(m) => m.clone(),
        }
    }
}

#[derive(Clone, Debug)]
struct Response {
    op: String,
    outcome: ResponseOutcome,
}

#[derive(Clone, Debug)]
enum ResponseOutcome {
    Ok(Val),
    Err(String),
    Io,
}

#[derive(Clone, Debug)]
struct HostCallVal {
    op: String,
    args: Vec<String>,
    outcome: String,
}

#[derive(Clone, Debug, Default)]
struct SchedulerState {
    next_handle: i64,
    events: Map<i64, Map<i64, (i64, String)>>,
    log: Vec<String>,
}

#[derive(Clone, Debug, Default)]
struct NetworkState {
    script: VecDeque<Val>,
    attempts: Vec<String>,
    idempotent_hits: i64,
    cache: Map<String, Val>,
}

struct NetworkRequestData {
    method: String,
    url: String,
    headers: Vec<(String, String)>,
    body: String,
    timeout_ms: u64,
    idempotency_key: String,
}

#[derive(Clone, Debug)]
enum Provider {
    Console {
        input: VecDeque<String>,
        output: String,
    },
    MemFs {
        files: Map<String, String>,
        writes: Vec<String>,
        faults: Map<String, (bool, String)>,
    },
    Clock {
        now: N,
        sleeps: Vec<N>,
    },
    Random {
        state: u64,
        draws: Vec<N>,
    },
    Scheduler {
        state: SchedulerState,
    },
    Network {
        state: NetworkState,
    },
    Host {
        responses: VecDeque<Response>,
        calls: Vec<HostCallVal>,
    },
}

impl Provider {
    fn kind_name(&self) -> &'static str {
        match self {
            Self::Console { .. } => "CaptureConsole",
            Self::MemFs { .. } => "MemFs",
            Self::Clock { .. } => "FixedClock",
            Self::Random { .. } => "SeededRandom",
            Self::Scheduler { .. } => "MemoryScheduler",
            Self::Network { .. } => "Network",
            Self::Host { .. } => "ScriptedHost",
        }
    }
}

fn next_random(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn seed_u64(value: &N) -> u64 {
    let modulus = N::from(2u8).pow(64);
    let r = ((value % &modulus) + &modulus) % &modulus;
    r.to_str_radix(10).parse::<u64>().unwrap_or(0)
}

fn network_request_data(value: &Val) -> Result<NetworkRequestData, Fault> {
    let Val::Record(name, fields) = value else {
        return Err(Fault::Internal(
            "network operation expects a NetworkRequest record".into(),
        ));
    };
    if name != "NetworkRequest" {
        return Err(Fault::Internal(
            "network operation expects a NetworkRequest record".into(),
        ));
    }
    let field_text = |field: &str| -> Result<String, Fault> {
        fields
            .get(field)
            .ok_or_else(|| Fault::Internal(format!("NetworkRequest.{field} missing")))?
            .as_text()
            .map(str::to_string)
    };
    let method = field_text("method")?;
    let url = field_text("url")?;
    let body = field_text("body")?;
    let idempotency_key = field_text("idempotency_key")?;
    let timeout_ms = int_i64(
        fields
            .get("timeout_ms")
            .ok_or_else(|| Fault::Internal("NetworkRequest.timeout_ms missing".into()))?,
    )?;
    let Val::Map(map) = fields
        .get("headers")
        .ok_or_else(|| Fault::Internal("NetworkRequest.headers missing".into()))?
    else {
        return Err(Fault::Internal(
            "NetworkRequest.headers must be a Map".into(),
        ));
    };
    let mut headers = Vec::new();
    for (key, value) in map {
        let Val::Text(key) = key else {
            return Err(Fault::Internal(
                "NetworkRequest.headers keys must be Text".into(),
            ));
        };
        headers.push((key.clone(), value.as_text()?.to_string()));
    }
    if method.is_empty() || url.is_empty() || timeout_ms <= 0 {
        return Err(Fault::Precondition(
            "NetworkRequest invariant violated: method/url must be non-empty and timeout_ms > 0"
                .into(),
        ));
    }
    Ok(NetworkRequestData {
        method,
        url,
        headers,
        body,
        timeout_ms: timeout_ms as u64,
        idempotency_key,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NetworkScriptKind {
    Ok,
    Timeout,
    Unavailable,
    OtherError,
}

fn network_script_kind(entry: &Val) -> Result<NetworkScriptKind, Fault> {
    let Val::Enum(name, variant, payload) = entry else {
        return Err(Fault::Internal(
            "Network script entry must be Result<HttpResponse, NetworkError>".into(),
        ));
    };
    if name != "Result" {
        return Err(Fault::Internal(
            "Network script entry must be Result<HttpResponse, NetworkError>".into(),
        ));
    }
    match variant.as_str() {
        "Ok" => {
            let Some(Val::Record(record_name, fields)) = payload.first() else {
                return Err(Fault::Internal(
                    "Network script Ok entry must contain HttpResponse".into(),
                ));
            };
            if record_name != "HttpResponse" {
                return Err(Fault::Internal(
                    "Network script Ok entry must contain HttpResponse".into(),
                ));
            }
            let status = fields
                .get("status")
                .ok_or_else(|| Fault::Internal("HttpResponse.status missing".into()))?;
            let status = int_i64(status)?;
            if !(100..=599).contains(&status) {
                return Err(Fault::Precondition(
                    "HttpResponse invariant violated: status must be in 100..599".into(),
                ));
            }
            Ok(NetworkScriptKind::Ok)
        }
        "Err" => {
            let Some(Val::Enum(enum_name, variant, payload)) = payload.first() else {
                return Err(Fault::Internal(
                    "Network script Err entry must contain NetworkError".into(),
                ));
            };
            if enum_name != "NetworkError" {
                return Err(Fault::Internal(
                    "Network script Err entry must contain NetworkError".into(),
                ));
            }
            match variant.as_str() {
                "Timeout" => Ok(NetworkScriptKind::Timeout),
                "Unavailable" => Ok(NetworkScriptKind::Unavailable),
                "Protocol" | "LimitExceeded" => {
                    if variant == "Protocol" && payload.len() != 1 {
                        return Err(Fault::Internal(
                            "NetworkError::Protocol expects one Text payload".into(),
                        ));
                    }
                    Ok(NetworkScriptKind::OtherError)
                }
                other => Err(Fault::Internal(format!(
                    "unknown NetworkError variant {other}"
                ))),
            }
        }
        _ => Err(Fault::Internal(
            "Network script entry must be Result<HttpResponse, NetworkError>".into(),
        )),
    }
}

fn network_entry_label(entry: &Val) -> Result<String, Fault> {
    let kind = network_script_kind(entry)?;
    if kind == NetworkScriptKind::Ok
        && let Val::Enum(_, _, payload) = entry
        && let Some(Val::Record(_, fields)) = payload.first()
        && let Some(status) = fields.get("status")
    {
        return Ok(format!("ok:{}", status.as_int()?));
    }
    let label = match kind {
        NetworkScriptKind::Timeout => "timeout",
        NetworkScriptKind::Unavailable => "unavailable",
        NetworkScriptKind::Ok | NetworkScriptKind::OtherError => {
            if let Val::Enum(_, _, payload) = entry
                && let Some(Val::Enum(_, variant, _)) = payload.first()
            {
                match variant.as_str() {
                    "Protocol" => "protocol",
                    "LimitExceeded" => "limitexceeded",
                    _ => "error",
                }
            } else {
                "error"
            }
        }
    };
    Ok(format!("err:{label}"))
}

fn network_response_val(status: i64, headers: &[(String, String)], body: &str) -> Val {
    let mut header_map = OrderedMap::new();
    for (name, value) in headers {
        header_map.insert(Val::Text(name.clone()), Val::Text(value.clone()));
    }
    let mut fields = Map::new();
    fields.insert("status".into(), Val::Int(N::from(status)));
    fields.insert("headers".into(), Val::Map(header_map));
    fields.insert("body".into(), Val::Bytes(body.as_bytes().to_vec()));
    Val::Record("HttpResponse".into(), fields)
}

fn network_error_val(error: &netclient::NetError) -> Val {
    let (variant, payload) = match error {
        netclient::NetError::Timeout => ("Timeout", vec![]),
        netclient::NetError::Unavailable => ("Unavailable", vec![]),
        netclient::NetError::Protocol(message) => ("Protocol", vec![Val::Text(message.clone())]),
        netclient::NetError::LimitExceeded => ("LimitExceeded", vec![]),
    };
    Val::err(Val::Enum("NetworkError".into(), variant.into(), payload))
}

fn env_usize(name: &str, default: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|value| value.trim().parse::<usize>().ok())
        .unwrap_or(default)
}

fn real_network_request(
    request: &NetworkRequestData,
    attempts: i64,
    state: &mut NetworkState,
    requests_sent: &mut usize,
) -> Result<Val, Fault> {
    let key = request.idempotency_key.clone();
    if !key.is_empty()
        && let Some(cached) = state.cache.get(&key)
    {
        state.idempotent_hits += 1;
        return Ok(cached.clone());
    }
    let limits = netclient::env_limits();
    let max_requests = env_usize("AXIOM_NETWORK_MAX_REQUESTS", 100_000);
    let mut last_error = netclient::NetError::Unavailable;
    for attempt in 1..=attempts.max(1) {
        if *requests_sent >= max_requests {
            return Ok(network_error_val(&netclient::NetError::LimitExceeded));
        }
        *requests_sent += 1;
        match netclient::request(
            &request.method,
            &request.url,
            &request.headers,
            &request.body,
            request.timeout_ms,
            &limits,
        ) {
            Ok(response) => {
                state.attempts.push(format!(
                    "{} {} -> ok:{}",
                    request.method, request.url, response.status
                ));
                let value = Val::ok(network_response_val(
                    response.status,
                    &response.headers,
                    &response.body,
                ));
                if !key.is_empty() {
                    state.cache.insert(key.clone(), value.clone());
                }
                return Ok(value);
            }
            Err(error) => {
                let label = match &error {
                    netclient::NetError::Timeout => "err:timeout".to_string(),
                    netclient::NetError::Unavailable => "err:unavailable".to_string(),
                    netclient::NetError::Protocol(message) => {
                        format!("err:protocol:{message}")
                    }
                    netclient::NetError::LimitExceeded => "err:limitexceeded".to_string(),
                };
                state
                    .attempts
                    .push(format!("{} {} -> {label}", request.method, request.url));
                let retryable = matches!(
                    error,
                    netclient::NetError::Timeout | netclient::NetError::Unavailable
                );
                last_error = error;
                if !retryable || attempt == attempts.max(1) {
                    break;
                }
            }
        }
    }
    Ok(network_error_val(&last_error))
}

struct Eval {
    funs: Map<String, Fun>,
    procs: Map<String, Proc>,
    records: Map<String, RecordDecl>,
    enums: Map<String, EnumDecl>,
    providers: Vec<Provider>,
    bindings: Vec<Map<String, usize>>,
    used_providers: Map<String, String>,
    steps: usize,
    step_limit: usize,
    depth: usize,
    assertions: usize,
    real_random: u64,
    real_scheduler: SchedulerState,
    real_network: NetworkState,
    real_network_requests: usize,
    real_console: String,
    json_mode: bool,
}

impl Eval {
    fn new(module: &Module, step_limit: usize) -> Self {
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
        let records = all_records_map(module);
        let enums = builtin_enums_map(module);
        let seed = std::env::var("AXIOM_RANDOM_SEED")
            .ok()
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        Self {
            funs,
            procs,
            records,
            enums,
            providers: Vec::new(),
            bindings: Vec::new(),
            used_providers: Map::new(),
            steps: 0,
            step_limit,
            depth: 0,
            assertions: 0,
            real_random: seed,
            real_scheduler: SchedulerState::default(),
            real_network: NetworkState::default(),
            real_network_requests: 0,
            real_console: String::new(),
            json_mode: false,
        }
    }

    fn tick(&mut self) -> Result<(), Fault> {
        self.steps += 1;
        if self.steps > self.step_limit {
            return Err(Fault::Budget(
                "BUDGET_EXHAUSTED: evaluator steps; obligation remains unproved".into(),
            ));
        }
        budget::tick().map_err(|e| Fault::Budget(e.to_string()))?;
        Ok(())
    }

    fn bound_provider(&self, effect: &str) -> Option<usize> {
        for frame in self.bindings.iter().rev() {
            if let Some(&id) = frame.get(effect) {
                return Some(id);
            }
        }
        None
    }

    fn provider_mut(&mut self, id: usize) -> Result<&mut Provider, Fault> {
        self.providers
            .get_mut(id)
            .ok_or_else(|| Fault::Internal("invalid provider handle".into()))
    }

    fn record_provider_use(&mut self, effect: &str) {
        if self.used_providers.contains_key(effect) {
            return;
        }
        if self.bound_provider(effect).is_none() {
            self.used_providers
                .insert(effect.to_string(), "real".into());
        }
    }

    fn add_provider(&mut self, provider: Provider) -> Val {
        let id = self.providers.len();
        self.providers.push(provider);
        Val::Handle(id)
    }

    fn eval_expr(&mut self, x: &E, env: &Map<String, Val>) -> Result<Val, Fault> {
        self.tick()?;
        let (op, _) = split_node_id(x.0.as_str());
        if let Some(text) = op.strip_prefix('\u{1}') {
            return Ok(Val::Text(text.to_string()));
        }
        if op == "text_lit" {
            let text = x.1.first().map(|v| v.0.as_str()).unwrap_or("");
            return Ok(Val::Text(text.to_string()));
        }
        if let Some(encoded) = op.strip_prefix("@typed:") {
            let _ = encoded;
            let inner =
                x.1.first()
                    .ok_or_else(|| Fault::Internal("malformed typed expression".into()))?;
            return self.eval_expr(inner, env);
        }
        match (op, x.1.len()) {
            ("true", 0) => return Ok(Val::Bool(true)),
            ("false", 0) => return Ok(Val::Bool(false)),
            ("option_none", 0) if !env.contains_key(op) => return Ok(Val::none()),
            ("some", 1) => return Ok(Val::some(self.eval_expr(&x.1[0], env)?)),
            ("ok", 1) => return Ok(Val::ok(self.eval_expr(&x.1[0], env)?)),
            ("err", 1) => return Ok(Val::err(self.eval_expr(&x.1[0], env)?)),
            _ => {}
        }
        if x.1.is_empty()
            && !op.starts_with("record_new:")
            && !op.starts_with("enum_new:")
            && !op.starts_with('@')
        {
            if let Ok(n) = op.parse::<N>() {
                return Ok(Val::Int(n));
            }
            if let Some(v) = env.get(op) {
                return Ok(v.clone());
            }
            return Err(Fault::Internal(format!("unknown name {op}")));
        }
        if let Some(name) = op.strip_prefix('@') {
            let mut args = Vec::with_capacity(x.1.len());
            for arg in &x.1 {
                args.push(self.eval_expr(arg, env)?);
            }
            if is_test_builtin_name(name) {
                return self.eval_test_builtin(name, args);
            }
            if let Some(id) = registry::builtin_fn_id(name) {
                return self.eval_builtin_fn(id, args);
            }
            return self.call_function(name, args);
        }
        if is_index_op(op) {
            let base = self.eval_expr(&x.1[0], env)?;
            let idx = self.eval_expr(&x.1[1], env)?;
            let idx_n = idx.as_int()?.clone();
            let mut idx_i = idx_n
                .to_str_radix(10)
                .parse::<i128>()
                .map_err(|_| Fault::Internal("index out of range".into()))?;
            if idx_i < 0 {
                return Err(Fault::Internal("array index out of bounds".into()));
            }
            let i = idx_i as usize;
            idx_i = 0;
            let _ = idx_i;
            return match base {
                Val::List(items) => items
                    .get(i)
                    .cloned()
                    .ok_or_else(|| Fault::Internal("array index out of bounds".into())),
                Val::Slice(items) => items
                    .get(i)
                    .cloned()
                    .ok_or_else(|| Fault::Internal("array index out of bounds".into())),
                Val::Array(items) => items
                    .borrow()
                    .get(i)
                    .cloned()
                    .ok_or_else(|| Fault::Internal("array index out of bounds".into())),
                _ => Err(Fault::Internal("indexing expects an array or list".into())),
            };
        }
        if let Some(rest) = op.strip_prefix("record_new:") {
            let mut fields = Map::new();
            for pair in x.1.chunks(2) {
                if pair.len() != 2 {
                    return Err(Fault::Internal("malformed record constructor".into()));
                }
                let field = pair[0].0.clone();
                let value = self.eval_expr(&pair[1], env)?;
                fields.insert(field, value);
            }
            return Ok(Val::Record(rest.to_string(), fields));
        }
        if let Some(rest) = op.strip_prefix("enum_new:") {
            let (name, variant) = rest
                .split_once(':')
                .ok_or_else(|| Fault::Internal("malformed enum constructor".into()))?;
            let mut payload = Vec::with_capacity(x.1.len());
            for arg in &x.1 {
                payload.push(self.eval_expr(arg, env)?);
            }
            return Ok(Val::Enum(name.to_string(), variant.to_string(), payload));
        }
        match op {
            "neg" => {
                let v = self.eval_expr(&x.1[0], env)?;
                return Ok(Val::Int(-v.as_int()?.clone()));
            }
            "not" => {
                let v = self.eval_expr(&x.1[0], env)?;
                return Ok(Val::Bool(!v.as_bool()?));
            }
            "+" | "-" | "*" | "/" | "%" => {
                let a = self.eval_expr(&x.1[0], env)?;
                let b = self.eval_expr(&x.1[1], env)?;
                if op == "+" {
                    if let (Val::Text(a), Val::Text(b)) = (&a, &b) {
                        return Ok(Val::Text(format!("{a}{b}")));
                    }
                }
                let ai = a.as_int()?.clone();
                let bi = b.as_int()?.clone();
                let result = match op {
                    "+" => ai + bi,
                    "-" => ai - bi,
                    "*" => ai * bi,
                    "/" => {
                        if bi == N::from(0) {
                            return Err(Fault::Internal("division by zero".into()));
                        }
                        ai / bi
                    }
                    _ => {
                        if bi == N::from(0) {
                            return Err(Fault::Internal("division by zero".into()));
                        }
                        ai % bi
                    }
                };
                return Ok(Val::Int(result));
            }
            "and" | "or" => {
                let a = self.eval_expr(&x.1[0], env)?.as_bool()?;
                if op == "and" && !a {
                    return Ok(Val::Bool(false));
                }
                if op == "or" && a {
                    return Ok(Val::Bool(true));
                }
                return Ok(Val::Bool(self.eval_expr(&x.1[1], env)?.as_bool()?));
            }
            "==" | "!=" => {
                let a = self.eval_expr(&x.1[0], env)?;
                let b = self.eval_expr(&x.1[1], env)?;
                let eq = a == b;
                return Ok(Val::Bool(if op == "==" { eq } else { !eq }));
            }
            "<" | "<=" | ">" | ">=" => {
                let a = self.eval_expr(&x.1[0], env)?;
                let b = self.eval_expr(&x.1[1], env)?;
                let ord = match (&a, &b) {
                    (Val::Int(a), Val::Int(b)) => a.cmp(b),
                    (Val::Text(a), Val::Text(b)) => a.cmp(b),
                    _ => return Err(Fault::Internal("comparison expects scalars".into())),
                };
                let res = match op {
                    "<" => ord.is_lt(),
                    "<=" => ord.is_le(),
                    ">" => ord.is_gt(),
                    _ => ord.is_ge(),
                };
                return Ok(Val::Bool(res));
            }
            "if" => {
                let cond = self.eval_expr(&x.1[0], env)?.as_bool()?;
                return self.eval_expr(if cond { &x.1[1] } else { &x.1[2] }, env);
            }
            "field" => {
                let base = self.eval_expr(&x.1[0], env)?;
                let field = x.1[1].0.as_str();
                return match base {
                    Val::Record(_, fields) => fields
                        .get(field)
                        .cloned()
                        .ok_or_else(|| Fault::Internal(format!("unknown field {field}"))),
                    _ => Err(Fault::Internal("field access expects a record".into())),
                };
            }
            "record_update" => {
                let base = self.eval_expr(&x.1[0], env)?;
                let Val::Record(name, mut fields) = base else {
                    return Err(Fault::Internal("record update expects a record".into()));
                };
                for pair in x.1[1..].chunks(2) {
                    let field = pair[0].0.clone();
                    let value = self.eval_expr(&pair[1], env)?;
                    fields.insert(field, value);
                }
                return Ok(Val::Record(name, fields));
            }
            "match" => {
                let scrutinee = self.eval_expr(&x.1[0], env)?;
                let Val::Enum(_, variant, payload) = scrutinee else {
                    return Err(Fault::Internal("match expects an enum value".into()));
                };
                for arm in &x.1[1..] {
                    let rest = arm.0.strip_prefix("arm:").unwrap_or("");
                    let (variant_name, pats_text) = rest
                        .split_once(':')
                        .ok_or_else(|| Fault::Internal("malformed match arm".into()))?;
                    if variant_name != "_" && variant_name != variant {
                        continue;
                    }
                    let mut inner = env.clone();
                    if variant_name != "_" && !pats_text.is_empty() {
                        let pats: Vec<&str> = pats_text.split(',').collect();
                        if pats.len() != payload.len() {
                            return Err(Fault::Internal("match pattern arity mismatch".into()));
                        }
                        for (pat, value) in pats.iter().zip(&payload) {
                            if *pat != "_" {
                                inner.insert((*pat).to_string(), value.clone());
                            }
                        }
                    }
                    return self.eval_expr(&arm.1[0], &inner);
                }
                return Err(Fault::Internal(format!(
                    "non-exhaustive match on {variant}"
                )));
            }
            "forall_b" | "exists_b" => {
                let var = x.1[0].0.clone();
                let lo = self.eval_expr(&x.1[1], env)?.as_int()?.clone();
                let hi = self.eval_expr(&x.1[2], env)?.as_int()?.clone();
                let mut cur = lo;
                let is_forall = op == "forall_b";
                while cur <= hi {
                    self.tick()?;
                    let mut inner = env.clone();
                    inner.insert(var.clone(), Val::Int(cur.clone()));
                    let value = self.eval_expr(&x.1[3], &inner)?.as_bool()?;
                    if is_forall && !value {
                        return Ok(Val::Bool(false));
                    }
                    if !is_forall && value {
                        return Ok(Val::Bool(true));
                    }
                    cur += 1;
                }
                return Ok(Val::Bool(is_forall));
            }
            "forall_u" | "exists_u" => {
                return Err(Fault::Internal(
                    "unbounded quantifier cannot be evaluated concretely".into(),
                ));
            }
            _ => return Err(Fault::Internal(format!("unsupported expression {op}"))),
        }
    }

    fn eval_builtin_fn(&mut self, id: registry::BuiltinFn, args: Vec<Val>) -> Result<Val, Fault> {
        use registry::BuiltinFn as B;
        match id {
            B::Old | B::ToOwned => Ok(args
                .into_iter()
                .next()
                .ok_or_else(|| Fault::Internal("old/to_owned expects one argument".into()))?),
            B::Length => match args.first() {
                Some(Val::Text(text)) => Ok(Val::Int(N::from(text.chars().count()))),
                Some(Val::Bytes(data)) => Ok(Val::Int(N::from(data.len()))),
                Some(Val::List(items)) => Ok(Val::Int(N::from(items.len()))),
                Some(Val::Array(items)) => Ok(Val::Int(N::from(items.borrow().len()))),
                Some(Val::Slice(items)) => Ok(Val::Int(N::from(items.len()))),
                _ => Err(Fault::Internal("length expects Text or collection".into())),
            },
            B::Slice => {
                if args.len() != 3 {
                    return Err(Fault::Internal("slice expects three arguments".into()));
                }
                let start = args[1]
                    .as_int()?
                    .to_str_radix(10)
                    .parse::<i64>()
                    .map_err(|_| Fault::Internal("slice index out of range".into()))?;
                let end = args[2]
                    .as_int()?
                    .to_str_radix(10)
                    .parse::<i64>()
                    .map_err(|_| Fault::Internal("slice index out of range".into()))?;
                if start < 0 || end < start {
                    return Err(Fault::Internal("invalid slice bounds".into()));
                }
                let s = start as usize;
                let e = end as usize;
                match &args[0] {
                    Val::Text(text) => {
                        let chars: Vec<char> = text.chars().collect();
                        if e > chars.len() {
                            return Err(Fault::Internal("slice index out of bounds".into()));
                        }
                        Ok(Val::Text(chars[s..e].iter().collect()))
                    }
                    Val::Bytes(data) => {
                        if e > data.len() {
                            return Err(Fault::Internal("slice index out of bounds".into()));
                        }
                        Ok(Val::Bytes(data[s..e].to_vec()))
                    }
                    Val::List(items) => {
                        if e > items.len() {
                            return Err(Fault::Internal("slice index out of bounds".into()));
                        }
                        Ok(Val::Slice(items[s..e].to_vec()))
                    }
                    Val::Slice(items) => {
                        if e > items.len() {
                            return Err(Fault::Internal("slice index out of bounds".into()));
                        }
                        Ok(Val::Slice(items[s..e].to_vec()))
                    }
                    Val::Array(items) => {
                        let items = items.borrow();
                        if e > items.len() {
                            return Err(Fault::Internal("slice index out of bounds".into()));
                        }
                        Ok(Val::Slice(items[s..e].to_vec()))
                    }
                    _ => Err(Fault::Internal("slice expects Text or array".into())),
                }
            }
            B::StartsWith | B::EndsWith => {
                let a = args[0].as_text()?;
                let b = args[1].as_text()?;
                Ok(Val::Bool(if id == B::StartsWith {
                    a.starts_with(b)
                } else {
                    a.ends_with(b)
                }))
            }
            B::TextIndexOf => {
                let hay = args[0].as_text()?;
                let needle = args[1].as_text()?;
                let pos = if needle.is_empty() {
                    if hay.is_empty() { -1 } else { 0 }
                } else if let Some(byte) = hay.find(needle) {
                    hay[..byte].chars().count() as i64
                } else {
                    -1
                };
                Ok(Val::Int(N::from(pos)))
            }
            B::Split => {
                let text = args[0].as_text()?;
                let sep = args[1].as_text()?;
                let parts: Vec<Val> = if sep.is_empty() {
                    vec![Val::Text(text.to_string())]
                } else {
                    text.split(sep).map(|p| Val::Text(p.to_string())).collect()
                };
                Ok(Val::List(parts))
            }
            B::Join => {
                let Val::List(items) = &args[0] else {
                    return Err(Fault::Internal("join expects List<Text>".into()));
                };
                let sep = args[1].as_text()?;
                let mut parts = Vec::with_capacity(items.len());
                for item in items {
                    parts.push(item.as_text()?.to_string());
                }
                Ok(Val::Text(parts.join(sep)))
            }
            B::Concat => match (&args[0], &args[1]) {
                (Val::Text(a), Val::Text(b)) => Ok(Val::Text(format!("{a}{b}"))),
                (Val::Bytes(a), Val::Bytes(b)) => {
                    let mut out = a.clone();
                    out.extend_from_slice(b);
                    Ok(Val::Bytes(out))
                }
                _ => Err(Fault::Internal(
                    "concat expects two Text or two Bytes".into(),
                )),
            },
            B::Trim => Ok(Val::Text(args[0].as_text()?.trim().to_string())),
            B::IntToText => Ok(Val::Text(args[0].as_int()?.to_string())),
            B::ParseInt => {
                let text = args[0].as_text()?;
                match text.parse::<N>() {
                    Ok(n) => Ok(Val::ok(Val::Int(n))),
                    Err(_) => Ok(Val::err(Val::Text(format!("invalid integer {text}")))),
                }
            }
            B::ParseBool => {
                let text = args[0].as_text()?;
                match text {
                    "true" => Ok(Val::ok(Val::Bool(true))),
                    "false" => Ok(Val::ok(Val::Bool(false))),
                    _ => Ok(Val::err(Val::Text(format!("invalid bool {text}")))),
                }
            }
            B::ListEmpty => Ok(Val::List(vec![])),
            B::ListSingleton => Ok(Val::List(vec![args[0].clone()])),
            B::ListPrepend => {
                let Val::List(items) = args[1].clone() else {
                    return Err(Fault::Internal("list_prepend expects List".into()));
                };
                let mut out = Vec::with_capacity(items.len() + 1);
                out.push(args[0].clone());
                out.extend(items);
                Ok(Val::List(out))
            }
            B::ListAppend => {
                let (Val::List(a), Val::List(b)) = (&args[0], &args[1]) else {
                    return Err(Fault::Internal("list_append expects List".into()));
                };
                let mut out = a.clone();
                out.extend(b.clone());
                Ok(Val::List(out))
            }
            B::ListHead => {
                let Some(Val::List(items)) = args.first() else {
                    return Err(Fault::Internal("list_head expects List".into()));
                };
                Ok(match items.first() {
                    Some(first) => Val::some(first.clone()),
                    None => Val::none(),
                })
            }
            B::ListTail => {
                let Some(Val::List(items)) = args.first() else {
                    return Err(Fault::Internal("list_tail expects List".into()));
                };
                Ok(Val::List(if items.len() <= 1 {
                    vec![]
                } else {
                    items[1..].to_vec()
                }))
            }
            B::ListReverse => {
                let Some(Val::List(items)) = args.first() else {
                    return Err(Fault::Internal("list_reverse expects List".into()));
                };
                let mut reversed = items.clone();
                reversed.reverse();
                Ok(Val::List(reversed))
            }
            B::ListSlice => {
                let Some(Val::List(items)) = args.first() else {
                    return Err(Fault::Internal("list_slice expects List".into()));
                };
                let lo = args[1]
                    .as_int()?
                    .to_str_radix(10)
                    .parse::<usize>()
                    .map_err(|_| Fault::Internal("invalid list slice bounds".into()))?;
                let hi = args[2]
                    .as_int()?
                    .to_str_radix(10)
                    .parse::<usize>()
                    .map_err(|_| Fault::Internal("invalid list slice bounds".into()))?;
                if lo > hi || hi > items.len() {
                    return Err(Fault::Internal("list slice out of bounds".into()));
                }
                Ok(Val::List(items[lo..hi].to_vec()))
            }
            B::ListContains => {
                let Some(Val::List(items)) = args.first() else {
                    return Err(Fault::Internal("list_contains expects List".into()));
                };
                Ok(Val::Bool(items.contains(&args[1])))
            }
            B::ListIndexOf => {
                let Some(Val::List(items)) = args.first() else {
                    return Err(Fault::Internal("list_index_of expects List".into()));
                };
                let position = items
                    .iter()
                    .position(|item| item == &args[1])
                    .map(|i| i as i64)
                    .unwrap_or(-1);
                Ok(Val::Int(N::from(position)))
            }
            B::ListInsert => {
                let Some(Val::List(items)) = args.first() else {
                    return Err(Fault::Internal("list_insert expects List".into()));
                };
                let index = match args[1].as_int()?.to_str_radix(10).parse::<usize>() {
                    Ok(index) => index,
                    Err(_) => return Ok(Val::none()),
                };
                if index > items.len() {
                    return Ok(Val::none());
                }
                let mut out = items.clone();
                out.insert(index, args[2].clone());
                Ok(Val::some(Val::List(out)))
            }
            B::ListRemove => {
                let Some(Val::List(items)) = args.first() else {
                    return Err(Fault::Internal("list_remove expects List".into()));
                };
                let index = match args[1].as_int()?.to_str_radix(10).parse::<usize>() {
                    Ok(index) => index,
                    Err(_) => return Ok(Val::none()),
                };
                if index >= items.len() {
                    return Ok(Val::none());
                }
                let mut out = items.clone();
                out.remove(index);
                Ok(Val::some(Val::List(out)))
            }
            B::ListSort => {
                let Some(Val::List(items)) = args.first() else {
                    return Err(Fault::Internal("list_sort expects List".into()));
                };
                let mut sorted = items.clone();
                let mut fault = None;
                sorted.sort_by(|a, b| match (a, b) {
                    (Val::Int(x), Val::Int(y)) => x.cmp(y),
                    (Val::Text(x), Val::Text(y)) => x.cmp(y),
                    _ => {
                        fault = Some(Fault::Internal(
                            "list_sort expects Integer or Text elements".into(),
                        ));
                        std::cmp::Ordering::Equal
                    }
                });
                if let Some(error) = fault {
                    return Err(error);
                }
                Ok(Val::List(sorted))
            }
            B::ArrayToList => match args.first() {
                Some(Val::Array(items)) => Ok(Val::List(items.borrow().clone())),
                Some(Val::Slice(items)) => Ok(Val::List(items.clone())),
                _ => Err(Fault::Internal("array_to_list expects Array or Slice".into())),
            },
            B::ListToArray => {
                let Some(Val::List(items)) = args.first() else {
                    return Err(Fault::Internal("list_to_array expects List".into()));
                };
                Ok(Val::Array(Rc::new(RefCell::new(items.clone()))))
            }
            B::MapEmpty => Ok(Val::Map(OrderedMap::new())),
            B::MapPut => {
                let Val::Map(mut m) = args[0].clone() else {
                    return Err(Fault::Internal("map_put expects Map".into()));
                };
                m.insert(args[1].clone(), args[2].clone());
                Ok(Val::Map(m))
            }
            B::MapGet => {
                let Val::Map(m) = args[0].clone() else {
                    return Err(Fault::Internal("map_get expects Map".into()));
                };
                Ok(match m.get(&args[1]) {
                    Some(v) => Val::some(v.clone()),
                    None => Val::none(),
                })
            }
            B::MapContains => {
                let Val::Map(m) = args[0].clone() else {
                    return Err(Fault::Internal("map_contains expects Map".into()));
                };
                Ok(Val::Bool(m.contains_key(&args[1])))
            }
            B::MapSize => match &args[0] {
                Val::Map(m) => Ok(Val::Int(N::from(m.len()))),
                _ => Err(Fault::Internal("map_size expects Map".into())),
            },
            B::MapRemove => {
                let Val::Map(mut m) = args[0].clone() else {
                    return Err(Fault::Internal("map_remove expects Map".into()));
                };
                m.remove(&args[1]);
                Ok(Val::Map(m))
            }
            B::MapKeys => match &args[0] {
                Val::Map(m) => Ok(Val::List(m.iter().map(|(k, _)| k.clone()).collect())),
                _ => Err(Fault::Internal("map_keys expects Map".into())),
            },
            B::MapValues => match &args[0] {
                Val::Map(m) => Ok(Val::List(m.iter().map(|(_, v)| v.clone()).collect())),
                _ => Err(Fault::Internal("map_values expects Map".into())),
            },
            B::MapMerge => {
                let (Val::Map(left), Val::Map(right)) = (&args[0], &args[1]) else {
                    return Err(Fault::Internal("map_merge expects Maps".into()));
                };
                let mut merged = left.clone();
                for (key, value) in right {
                    merged.insert(key.clone(), value.clone());
                }
                Ok(Val::Map(merged))
            }
            B::SetEmpty => Ok(Val::Set(Vec::new())),
            B::SetInsert => {
                let Val::Set(mut s) = args[0].clone() else {
                    return Err(Fault::Internal("set_insert expects Set".into()));
                };
                if !s.contains(&args[1]) {
                    s.push(args[1].clone());
                }
                Ok(Val::Set(s))
            }
            B::SetRemove => {
                let Val::Set(mut s) = args[0].clone() else {
                    return Err(Fault::Internal("set_remove expects Set".into()));
                };
                s.retain(|item| item != &args[1]);
                Ok(Val::Set(s))
            }
            B::SetContains => {
                let Val::Set(s) = &args[0] else {
                    return Err(Fault::Internal("set_contains expects Set".into()));
                };
                Ok(Val::Bool(s.contains(&args[1])))
            }
            B::SetSize => match &args[0] {
                Val::Set(s) => Ok(Val::Int(N::from(s.len()))),
                _ => Err(Fault::Internal("set_size expects Set".into())),
            },
            B::JsonParse => {
                let text = args[0].as_text()?;
                match Json::parse(text) {
                    Ok(json) => match cache_json_to_val(&json) {
                        Ok(value) => Ok(Val::ok(value)),
                        Err(message) => Ok(Val::err(Val::Text(message))),
                    },
                    Err(error) => Ok(Val::err(Val::Text(error.to_string()))),
                }
            }
            B::JsonEncode => match val_to_cache_json(&args[0]) {
                Ok(json) => Ok(Val::Text(json.to_json())),
                Err(message) => Err(Fault::Internal(message)),
            },
            B::JsonDecimal => {
                let text = args[0].as_text()?;
                match crate::protocol_codec::normalize_json_decimal(text) {
                    Ok(canonical) => Ok(Val::ok(json_decimal_val(canonical))),
                    Err(message) => Ok(Val::err(Val::Text(message))),
                }
            }
            B::JsonDecimalText => match &args[0] {
                Val::Enum(name, variant, payload) if name == "Json" && variant == "Decimal" => {
                    let text = match payload.first() {
                        Some(Val::Text(text)) => text.clone(),
                        _ => {
                            return Err(Fault::Internal(
                                "Json::Decimal expects a Text payload".into(),
                            ));
                        }
                    };
                    match crate::protocol_codec::normalize_json_decimal(&text) {
                        Ok(canonical) => Ok(Val::ok(Val::Text(canonical))),
                        Err(message) => Ok(Val::err(Val::Text(message))),
                    }
                }
                _ => Ok(Val::err(Val::Text("expected Json::Decimal".into()))),
            },
            B::TextToBytes => Ok(Val::Bytes(args[0].as_text()?.as_bytes().to_vec())),
            B::BytesToText => match String::from_utf8(args[0].as_bytes()?.to_vec()) {
                Ok(text) => Ok(Val::ok(Val::Text(text))),
                Err(error) => Ok(Val::err(Val::Text(format!(
                    "invalid UTF-8 at byte {}",
                    error.utf8_error().valid_up_to()
                )))),
            },
            B::BytesToHex => Ok(Val::Text(crate::protocol_codec::hex_encode(
                args[0].as_bytes()?,
            ))),
            B::BytesFromHex => match crate::protocol_codec::hex_decode(args[0].as_text()?) {
                Ok(bytes) => Ok(Val::ok(Val::Bytes(bytes))),
                Err(message) => Ok(Val::err(Val::Text(message))),
            },
            B::BytesToBase64 => Ok(Val::Text(crate::protocol_codec::base64_encode(
                args[0].as_bytes()?,
            ))),
            B::BytesFromBase64 => match crate::protocol_codec::base64_decode(args[0].as_text()?) {
                Ok(bytes) => Ok(Val::ok(Val::Bytes(bytes))),
                Err(message) => Ok(Val::err(Val::Text(message))),
            },
            B::PercentEncode => Ok(Val::Text(crate::protocol_codec::percent_encode(
                args[0].as_text()?,
            ))),
            B::PercentDecode => match crate::protocol_codec::percent_decode(args[0].as_text()?) {
                Ok(text) => Ok(Val::ok(Val::Text(text))),
                Err(message) => Ok(Val::err(Val::Text(message))),
            },
            B::UrlParse => match crate::protocol_codec::url_parse(args[0].as_text()?) {
                Ok(parts) => Ok(Val::ok(val_from_url_parts(parts))),
                Err(message) => Ok(Val::err(Val::Text(message))),
            },
            B::UrlFormat => {
                let parts = url_parts_from_val(&args[0])?;
                Ok(Val::Text(crate::protocol_codec::url_format(&parts)))
            }
            B::UrlParseQuery => match crate::protocol_codec::query_parse(args[0].as_text()?) {
                Ok(pairs) => Ok(Val::ok(val_map_from_pairs(&pairs))),
                Err(message) => Ok(Val::err(Val::Text(message))),
            },
            B::UrlFormatQuery => {
                let pairs = val_map_to_pairs(&args[0])?;
                match crate::protocol_codec::query_format(&pairs) {
                    Ok(text) => Ok(Val::ok(Val::Text(text))),
                    Err(message) => Ok(Val::err(Val::Text(message))),
                }
            }
            B::HttpParseRequest => {
                match crate::protocol_codec::http_parse_request(args[0].as_bytes()?) {
                    Ok(parts) => Ok(Val::ok(val_from_http_request(parts))),
                    Err(message) => Ok(Val::err(Val::Text(message))),
                }
            }
            B::HttpFormatRequest => {
                let (method, path, query, headers, body) = http_request_from_val(&args[0])?;
                match crate::protocol_codec::http_format_request(
                    &method, &path, &query, &headers, &body,
                ) {
                    Ok(wire) => Ok(Val::ok(Val::Bytes(wire))),
                    Err(message) => Ok(Val::err(Val::Text(message))),
                }
            }
            B::HttpParseResponse => {
                match crate::protocol_codec::http_parse_response(args[0].as_bytes()?) {
                    Ok(parts) => Ok(Val::ok(val_from_http_response(parts))),
                    Err(message) => Ok(Val::err(Val::Text(message))),
                }
            }
            B::HttpFormatResponse => {
                let (status, headers, body) = http_response_from_val(&args[0])?;
                match crate::protocol_codec::http_format_response(status, &headers, &body) {
                    Ok(wire) => Ok(Val::ok(Val::Bytes(wire))),
                    Err(message) => Ok(Val::err(Val::Text(message))),
                }
            }
            B::HttpHeaderGet => {
                let pairs = val_map_to_pairs(&args[0])?;
                let name = args[1].as_text()?;
                match crate::protocol_codec::header_get(&pairs, name) {
                    Some(value) => Ok(Val::some(Val::Text(value))),
                    None => Ok(Val::none()),
                }
            }
            B::HttpHeaderPut => {
                let pairs = val_map_to_pairs(&args[0])?;
                let name = args[1].as_text()?;
                let value = args[2].as_text()?;
                Ok(val_map_from_pairs(
                    &crate::protocol_codec::header_put_pairs(&pairs, name, value),
                ))
            }
            B::HttpHeaderRemove => {
                let pairs = val_map_to_pairs(&args[0])?;
                let name = args[1].as_text()?;
                Ok(val_map_from_pairs(
                    &crate::protocol_codec::header_remove_pairs(&pairs, name),
                ))
            }
        }
    }

    fn call_function(&mut self, name: &str, args: Vec<Val>) -> Result<Val, Fault> {
        let f = self
            .funs
            .get(name)
            .cloned()
            .ok_or_else(|| Fault::Internal(format!("unknown function {name}")))?;
        if self.depth > 128 {
            return Err(Fault::Internal("evaluation depth exceeded".into()));
        }
        let body = f
            .body
            .as_ref()
            .ok_or_else(|| Fault::Internal(format!("function {name} has no body")))?;
        let mut env = Map::new();
        for ((arg_name, _), value) in f.args.iter().zip(args) {
            env.insert(arg_name.clone(), value);
        }
        self.depth += 1;
        let result = self.eval_expr(body, &env);
        self.depth -= 1;
        result
    }

    fn call_proc(&mut self, name: &str, args: Vec<Val>) -> Result<Option<Val>, Fault> {
        let p = self
            .procs
            .get(name)
            .cloned()
            .ok_or_else(|| Fault::Internal(format!("unknown procedure {name}")))?;
        if self.depth > 128 {
            return Err(Fault::Internal("evaluation depth exceeded".into()));
        }
        if p.external {
            let result = self.call_external(&p, &args)?;
            return Ok(Some(result));
        }
        let mut env = Map::new();
        for ((arg_name, _), value) in p.args.iter().zip(args) {
            env.insert(arg_name.clone(), value);
        }
        self.depth += 1;
        let control = self.eval_stmts(&p.body, &mut env);
        self.depth -= 1;
        match control? {
            Control::Return(value) => Ok(value),
            _ => Ok(None),
        }
    }

    fn eval_stmts(&mut self, stmts: &[Stmt], env: &mut Map<String, Val>) -> Result<Control, Fault> {
        for stmt in stmts {
            self.tick()?;
            match stmt {
                Stmt::Let { name, init, .. } => {
                    let value = self.eval_expr(init, env)?;
                    env.insert(name.clone(), value);
                }
                Stmt::Assign { name, value } => {
                    let v = self.eval_expr(value, env)?;
                    env.insert(name.clone(), v);
                }
                Stmt::IndexAssign {
                    array,
                    index,
                    value,
                    ..
                } => {
                    let idx = self.eval_expr(index, env)?.as_int()?.clone();
                    let value = self.eval_expr(value, env)?;
                    let i = idx
                        .to_str_radix(10)
                        .parse::<usize>()
                        .map_err(|_| Fault::Internal("array index out of bounds".into()))?;
                    let Some(Val::Array(items)) = env.get(array) else {
                        return Err(Fault::Internal(format!("{array} is not an array")));
                    };
                    let mut items = items.borrow_mut();
                    if i >= items.len() {
                        return Err(Fault::Internal("array index out of bounds".into()));
                    }
                    items[i] = value;
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let c = self.eval_expr(cond, env)?.as_bool()?;
                    let branch = if c { then_body } else { else_body };
                    let mut inner = env.clone();
                    let control = self.eval_stmts(branch, &mut inner)?;
                    merge_outer(env, &inner);
                    if !matches!(control, Control::Normal) {
                        return Ok(control);
                    }
                }
                Stmt::While { cond, body, .. } => loop {
                    self.tick()?;
                    if !self.eval_expr(cond, env)?.as_bool()? {
                        break;
                    }
                    let mut inner = env.clone();
                    let control = self.eval_stmts(body, &mut inner)?;
                    merge_outer(env, &inner);
                    match control {
                        Control::Normal | Control::Continue => {}
                        Control::Break => break,
                        Control::Return(v) => return Ok(Control::Return(v)),
                    }
                },
                Stmt::Assert(cond, span, _) => {
                    let ok = self.eval_expr(cond, env)?.as_bool()?;
                    self.assertions += 1;
                    if !ok {
                        return Err(Fault::Assert(*span, "assertion failed".into()));
                    }
                }
                Stmt::Return(value) => {
                    let v = match value {
                        Some(expr) => Some(self.eval_expr(expr, env)?),
                        None => None,
                    };
                    return Ok(Control::Return(v));
                }
                Stmt::Block(body) => {
                    let mut inner = env.clone();
                    let control = self.eval_stmts(body, &mut inner)?;
                    merge_outer(env, &inner);
                    if !matches!(control, Control::Normal) {
                        return Ok(control);
                    }
                }
                Stmt::Break => return Ok(Control::Break),
                Stmt::Continue => return Ok(Control::Continue),
                Stmt::Provide { bindings, body } => {
                    let mut frame = Map::new();
                    for (effect, expr) in bindings {
                        let handle = self.eval_expr(expr, env)?.as_handle()?;
                        let name = self
                            .providers
                            .get(handle)
                            .map(|p| p.kind_name().to_string())
                            .unwrap_or_else(|| "unknown".into());
                        self.used_providers.insert(effect.clone(), name);
                        frame.insert(effect.clone(), handle);
                    }
                    self.bindings.push(frame);
                    let mut inner = env.clone();
                    let result = self.eval_stmts(body, &mut inner);
                    self.bindings.pop();
                    merge_outer(env, &inner);
                    let control = result?;
                    if !matches!(control, Control::Normal) {
                        return Ok(control);
                    }
                }
                Stmt::Spawn { .. } => {
                    return Err(Fault::Internal(
                        "spawn is not supported by the interpreter test runner; compile the program natively"
                            .into(),
                    ));
                }
                Stmt::Call { proc, args, mode } => {
                    let mut values = Vec::with_capacity(args.len());
                    for arg in args {
                        values.push(self.eval_expr(arg, env)?);
                    }
                    let result = if registry::is_builtin_proc(proc) {
                        self.call_builtin_proc(proc, values)?
                    } else {
                        self.call_proc(proc, values)?
                    };
                    match mode {
                        CallMode::Discard => {}
                        CallMode::Bind { name, .. } => {
                            let v = result.ok_or_else(|| {
                                Fault::Internal(format!("procedure {proc} has no result"))
                            })?;
                            env.insert(name.clone(), v);
                        }
                        CallMode::Assign { name } => {
                            let v = result.ok_or_else(|| {
                                Fault::Internal(format!("procedure {proc} has no result"))
                            })?;
                            env.insert(name.clone(), v);
                        }
                    }
                }
            }
        }
        Ok(Control::Normal)
    }

    fn call_builtin_proc(&mut self, proc: &str, args: Vec<Val>) -> Result<Option<Val>, Fault> {
        use registry::BuiltinProc as P;
        let id = registry::builtin_proc_id(proc)
            .ok_or_else(|| Fault::Internal(format!("unknown procedure {proc}")))?;
        let effect = match id {
            P::ReadLine | P::Print | P::Println | P::PrintlnInt | P::PrintlnBool => "console",
            P::ReadFile | P::WriteFile => "file",
            P::NowMs | P::SleepMs => "clock",
            P::RandomBounded => "random",
            P::SchedulerNew
            | P::SchedulerSchedule
            | P::SchedulerCancel
            | P::SchedulerNextDue
            | P::SchedulerTake => "scheduler",
            P::NetworkRequest | P::NetworkRetry => "network",
            P::ChannelNew
            | P::ChannelSend
            | P::ChannelRecv
            | P::ChannelTryRecv
            | P::ChannelClose
            | P::ChannelIsClosed
            | P::SelectRecv
            | P::Await
            | P::AwaitTimeout
            | P::Cancel
            | P::TaskCancelled => "async",
        };
        self.record_provider_use(effect);
        let bound = self.bound_provider(effect);
        match id {
            P::ChannelNew
            | P::ChannelSend
            | P::ChannelRecv
            | P::ChannelTryRecv
            | P::ChannelClose
            | P::ChannelIsClosed
            | P::SelectRecv
            | P::Await
            | P::AwaitTimeout
            | P::Cancel
            | P::TaskCancelled => {
                return Err(Fault::Internal(
                    "async builtins are not supported by the interpreter test runner".into(),
                ));
            }
            P::ReadLine => {
                if let Some(pid) = bound {
                    let Provider::Console { input, .. } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("console provider expected".into()));
                    };
                    Ok(Some(match input.pop_front() {
                        Some(line) => Val::some(Val::Text(line)),
                        None => Val::none(),
                    }))
                } else {
                    let mut line = String::new();
                    let n = std::io::stdin()
                        .lock()
                        .read_line(&mut line)
                        .map_err(|e| Fault::Io(e.to_string()))?;
                    if n == 0 {
                        Ok(Some(Val::none()))
                    } else {
                        while line.ends_with('\n') || line.ends_with('\r') {
                            line.pop();
                        }
                        Ok(Some(Val::some(Val::Text(line))))
                    }
                }
            }
            P::Print | P::Println | P::PrintlnInt | P::PrintlnBool => {
                let rendered = match id {
                    P::Print | P::Println => args[0].as_text()?.to_string(),
                    P::PrintlnInt => args[0].as_int()?.to_string(),
                    _ => args[0].as_bool()?.to_string(),
                };
                let with_newline = id != P::Print;
                if let Some(pid) = bound {
                    let Provider::Console { output, .. } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("console provider expected".into()));
                    };
                    output.push_str(&rendered);
                    if with_newline {
                        output.push('\n');
                    }
                } else if self.json_mode {
                    self.real_console.push_str(&rendered);
                    if with_newline {
                        self.real_console.push('\n');
                    }
                } else {
                    let mut out = std::io::stdout();
                    let _ = out.write_all(rendered.as_bytes());
                    if with_newline {
                        let _ = out.write_all(b"\n");
                    }
                }
                Ok(None)
            }
            P::ReadFile => {
                let path = args[0].as_text()?.to_string();
                if let Some(pid) = bound {
                    let Provider::MemFs { files, faults, .. } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("file provider expected".into()));
                    };
                    if let Some((on_write, kind)) = faults.get(&path)
                        && !*on_write
                    {
                        return Err(Fault::Io(format!("file read fault {kind}: {path}")));
                    }
                    Ok(Some(files.get(&path).cloned().map(Val::Text).ok_or_else(
                        || Fault::Io(format!("file not found: {path}")),
                    )?))
                } else {
                    Ok(Some(
                        std::fs::read_to_string(&path)
                            .map(Val::Text)
                            .map_err(|e| Fault::Io(e.to_string()))?,
                    ))
                }
            }
            P::WriteFile => {
                let path = args[0].as_text()?.to_string();
                let text = args[1].as_text()?.to_string();
                if let Some(pid) = bound {
                    let Provider::MemFs {
                        files,
                        writes,
                        faults,
                    } = self.provider_mut(pid)?
                    else {
                        return Err(Fault::Internal("file provider expected".into()));
                    };
                    if let Some((on_write, kind)) = faults.get(&path)
                        && *on_write
                    {
                        return Err(Fault::Io(format!("file write fault {kind}: {path}")));
                    }
                    files.insert(path.clone(), text);
                    writes.push(path);
                } else {
                    std::fs::write(&path, text).map_err(|e| Fault::Io(e.to_string()))?;
                }
                Ok(None)
            }
            P::NowMs => {
                if let Some(pid) = bound {
                    let Provider::Clock { now, .. } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("clock provider expected".into()));
                    };
                    Ok(Some(Val::Int(now.clone())))
                } else {
                    let ms = SystemTime::now()
                        .duration_since(UNIX_EPOCH)
                        .map(|d| d.as_millis())
                        .unwrap_or(0);
                    let n = N::from(ms);
                    Ok(Some(Val::Int(n)))
                }
            }
            P::SleepMs => {
                let ms = args[0].as_int()?.clone();
                if ms < N::from(0) {
                    return Err(Fault::Precondition("sleep_ms requires ms >= 0".into()));
                }
                if let Some(pid) = bound {
                    let Provider::Clock { now, sleeps } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("clock provider expected".into()));
                    };
                    *now += &ms;
                    sleeps.push(ms);
                } else if let Ok(v) = ms.to_str_radix(10).parse::<u64>() {
                    std::thread::sleep(std::time::Duration::from_millis(v.min(1000)));
                }
                Ok(None)
            }
            P::RandomBounded => {
                let bound_n = args[0].as_int()?.clone();
                if bound_n <= N::from(0) {
                    return Err(Fault::Precondition(
                        "random_bounded requires bound > 0".into(),
                    ));
                }
                if let Some(pid) = bound {
                    let Provider::Random { state, draws } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("random provider expected".into()));
                    };
                    let value = N::from(next_random(state)) % &bound_n;
                    draws.push(value.clone());
                    Ok(Some(Val::Int(value)))
                } else {
                    let value = N::from(next_random(&mut self.real_random)) % &bound_n;
                    Ok(Some(Val::Int(value)))
                }
            }
            P::SchedulerNew => {
                let state = if let Some(pid) = bound {
                    let Provider::Scheduler { state } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("scheduler provider expected".into()));
                    };
                    state
                } else {
                    &mut self.real_scheduler
                };
                state.next_handle += 1;
                Ok(Some(Val::Int(N::from(state.next_handle))))
            }
            P::SchedulerSchedule => {
                let handle = int_i64(&args[0])?;
                let event_id = int_i64(&args[1])?;
                let due = int_i64(&args[2])?;
                let payload = args[3].as_text()?.to_string();
                if handle <= 0 || event_id <= 0 || due < 0 {
                    return Err(Fault::Precondition(
                        "scheduler_schedule precondition violated".into(),
                    ));
                }
                let state = if let Some(pid) = bound {
                    let Provider::Scheduler { state } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("scheduler provider expected".into()));
                    };
                    state
                } else {
                    &mut self.real_scheduler
                };
                let events = state.events.entry(handle).or_default();
                if events.contains_key(&event_id) {
                    Ok(Some(Val::Bool(false)))
                } else {
                    events.insert(event_id, (due, payload));
                    Ok(Some(Val::Bool(true)))
                }
            }
            P::SchedulerCancel => {
                let handle = int_i64(&args[0])?;
                let event_id = int_i64(&args[1])?;
                if handle <= 0 || event_id <= 0 {
                    return Err(Fault::Precondition(
                        "scheduler_cancel precondition violated".into(),
                    ));
                }
                let state = if let Some(pid) = bound {
                    let Provider::Scheduler { state } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("scheduler provider expected".into()));
                    };
                    state
                } else {
                    &mut self.real_scheduler
                };
                let removed = state
                    .events
                    .get_mut(&handle)
                    .is_some_and(|events| events.remove(&event_id).is_some());
                if removed {
                    state.log.push(event_id.to_string());
                }
                Ok(Some(Val::Bool(removed)))
            }
            P::SchedulerNextDue => {
                let handle = int_i64(&args[0])?;
                let now = int_i64(&args[1])?;
                if handle <= 0 || now < 0 {
                    return Err(Fault::Precondition(
                        "scheduler_next_due precondition violated".into(),
                    ));
                }
                let state = if let Some(pid) = bound {
                    let Provider::Scheduler { state } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("scheduler provider expected".into()));
                    };
                    state
                } else {
                    &mut self.real_scheduler
                };
                let next = state.events.get(&handle).and_then(|events| {
                    events
                        .iter()
                        .filter(|(_, (due, _))| *due <= now)
                        .min_by_key(|entry| (entry.1.0, *entry.0))
                        .map(|(id, _)| *id)
                });
                Ok(Some(match next {
                    Some(id) => Val::some(Val::Int(N::from(id))),
                    None => Val::none(),
                }))
            }
            P::SchedulerTake => {
                let handle = int_i64(&args[0])?;
                let event_id = int_i64(&args[1])?;
                if handle <= 0 || event_id <= 0 {
                    return Err(Fault::Precondition(
                        "scheduler_take precondition violated".into(),
                    ));
                }
                let state = if let Some(pid) = bound {
                    let Provider::Scheduler { state } = self.provider_mut(pid)? else {
                        return Err(Fault::Internal("scheduler provider expected".into()));
                    };
                    state
                } else {
                    &mut self.real_scheduler
                };
                let taken = state
                    .events
                    .get_mut(&handle)
                    .and_then(|events| events.remove(&event_id));
                Ok(Some(match taken {
                    Some((_, payload)) => {
                        state.log.push(event_id.to_string());
                        Val::some(Val::Text(payload))
                    }
                    None => Val::none(),
                }))
            }
            P::NetworkRequest | P::NetworkRetry => {
                let request = network_request_data(&args[0])?;
                let attempts = if id == P::NetworkRetry {
                    let max_attempts = int_i64(&args[1])?;
                    if max_attempts < 1 {
                        return Err(Fault::Precondition(
                            "network_retry requires max_attempts >= 1".into(),
                        ));
                    }
                    if request.idempotency_key.is_empty() {
                        return Err(Fault::Precondition(
                            "network_retry requires a non-empty idempotency_key".into(),
                        ));
                    }
                    max_attempts
                } else {
                    1
                };
                if let Some(pid) = bound {
                    let key = request.idempotency_key.clone();
                    if !key.is_empty() {
                        let mut hit = None;
                        {
                            let Provider::Network { state } = self.provider_mut(pid)? else {
                                return Err(Fault::Internal("network provider expected".into()));
                            };
                            if let Some(cached) = state.cache.get(&key).cloned() {
                                state.idempotent_hits += 1;
                                hit = Some(cached);
                            }
                        }
                        if let Some(cached) = hit {
                            return Ok(Some(cached));
                        }
                    }
                    let mut last = None;
                    for _attempt in 0..attempts {
                        let entry = {
                            let Provider::Network { state } = self.provider_mut(pid)? else {
                                return Err(Fault::Internal("network provider expected".into()));
                            };
                            let Some(entry) = state.script.pop_front() else {
                                return Err(Fault::Test(format!(
                                    "std.test.Network script exhausted for {} {}",
                                    request.method, request.url
                                )));
                            };
                            let label = network_entry_label(&entry)?;
                            state
                                .attempts
                                .push(format!("{} {} -> {label}", request.method, request.url));
                            entry
                        };
                        let kind = network_script_kind(&entry)?;
                        if kind == NetworkScriptKind::Ok {
                            if !key.is_empty() {
                                let Provider::Network { state } = self.provider_mut(pid)? else {
                                    return Err(Fault::Internal(
                                        "network provider expected".into(),
                                    ));
                                };
                                state.cache.insert(key, entry.clone());
                            }
                            return Ok(Some(entry));
                        }
                        let retryable = matches!(
                            kind,
                            NetworkScriptKind::Timeout | NetworkScriptKind::Unavailable
                        );
                        last = Some(entry);
                        if !retryable {
                            break;
                        }
                    }
                    return Ok(last);
                }
                let result = real_network_request(
                    &request,
                    attempts,
                    &mut self.real_network,
                    &mut self.real_network_requests,
                )?;
                Ok(Some(result))
            }
        }
    }

    fn call_external(&mut self, callee: &Proc, args: &[Val]) -> Result<Val, Fault> {
        let effect = callee
            .effects
            .first()
            .cloned()
            .ok_or_else(|| Fault::Internal("extern proc must declare an effect".into()))?;
        self.record_provider_use(&effect);
        let Some(pid) = self.bound_provider(&effect) else {
            return Err(Fault::Io(format!(
                "external effect host is not configured for {}",
                callee.name
            )));
        };
        let mut rendered_args = Vec::with_capacity(args.len());
        for arg in args {
            rendered_args.push(val_to_text(arg));
        }
        let (response, outcome_label) = {
            let Provider::Host { responses, .. } = self.provider_mut(pid)? else {
                return Err(Fault::Internal("host provider expected".into()));
            };
            let Some(response) = responses.pop_front() else {
                return Err(Fault::Test(format!(
                    "ScriptedHost has no scripted response for operation {}",
                    callee.name
                )));
            };
            if response.op != callee.name {
                return Err(Fault::Test(format!(
                    "ScriptedHost expected operation {}, got {}",
                    response.op, callee.name
                )));
            }
            let label = match &response.outcome {
                ResponseOutcome::Ok(_) => "Ok".to_string(),
                ResponseOutcome::Err(text) => format!("Err:{text}"),
                ResponseOutcome::Io => "IoError".into(),
            };
            (response, label)
        };
        if let Some(Provider::Host { calls, .. }) = self.providers.get_mut(pid) {
            calls.push(HostCallVal {
                op: callee.name.clone(),
                args: rendered_args,
                outcome: outcome_label.clone(),
            });
        }
        let out_ty = callee.out.as_ref();
        match response.outcome {
            ResponseOutcome::Io => Err(Fault::Io(format!(
                "external effect {} failed: scripted I/O error",
                callee.name
            ))),
            ResponseOutcome::Err(text) => match out_ty {
                Some(Ty::Result(_, _)) => Ok(Val::err(Val::Text(text))),
                Some(Ty::Option(_)) => Err(Fault::Test(format!(
                    "ScriptedHost Err outcome cannot satisfy Option for {}",
                    callee.name
                ))),
                _ => Err(Fault::Test(format!(
                    "ScriptedHost Err outcome requires Result return type for {}",
                    callee.name
                ))),
            },
            ResponseOutcome::Ok(json) => match out_ty {
                Some(Ty::Result(ok, _)) => {
                    Ok(Val::ok(decode_json_typed(&json, ok, &self.records)?))
                }
                Some(Ty::Option(inner)) => {
                    if matches!(&json, Val::Enum(name, variant, _) if name == "Json" && variant == "Null")
                    {
                        Ok(Val::none())
                    } else {
                        Ok(Val::some(decode_json_typed(&json, inner, &self.records)?))
                    }
                }
                Some(ty) => decode_json_typed(&json, ty, &self.records),
                None => Err(Fault::Test(format!(
                    "ScriptedHost Ok outcome for procedure without result: {}",
                    callee.name
                ))),
            },
        }
    }

    fn eval_test_builtin(&mut self, name: &str, args: Vec<Val>) -> Result<Val, Fault> {
        let name = canonical_test_builtin(name);
        match name {
            "std.test.CaptureConsole.new" => {
                let Val::List(items) = &args[0] else {
                    return Err(Fault::Internal(
                        "CaptureConsole.new expects List<Text>".into(),
                    ));
                };
                let mut input = VecDeque::new();
                for item in items {
                    input.push_back(item.as_text()?.to_string());
                }
                Ok(self.add_provider(Provider::Console {
                    input,
                    output: String::new(),
                }))
            }
            "std.test.MemFs.new" => Ok(self.add_provider(Provider::MemFs {
                files: Map::new(),
                writes: Vec::new(),
                faults: Map::new(),
            })),
            "std.test.FixedClock.new" => {
                let start = args[0].as_int()?.clone();
                if start < N::from(0) {
                    return Err(Fault::Precondition(
                        "FixedClock.new requires start_ms >= 0".into(),
                    ));
                }
                Ok(self.add_provider(Provider::Clock {
                    now: start,
                    sleeps: Vec::new(),
                }))
            }
            "std.test.SeededRandom.new" => {
                let seed = seed_u64(args[0].as_int()?);
                Ok(self.add_provider(Provider::Random {
                    state: seed,
                    draws: Vec::new(),
                }))
            }
            "std.test.MemoryScheduler.new" => Ok(self.add_provider(Provider::Scheduler {
                state: SchedulerState::default(),
            })),
            "std.test.Network.new" => {
                let Val::List(items) = &args[0] else {
                    return Err(Fault::Internal(
                        "Network.new expects List<Result<HttpResponse, NetworkError>>".into(),
                    ));
                };
                let mut script = VecDeque::new();
                for item in items {
                    let _ = network_script_kind(item).map_err(|error| match error {
                        Fault::Internal(message) => Fault::Test(message),
                        other => other,
                    })?;
                    script.push_back(item.clone());
                }
                Ok(self.add_provider(Provider::Network {
                    state: NetworkState {
                        script,
                        ..Default::default()
                    },
                }))
            }
            "std.test.ScriptedHost.new" => {
                let Val::List(items) = &args[0] else {
                    return Err(Fault::Internal(
                        "ScriptedHost.new expects List<HostResponse>".into(),
                    ));
                };
                let mut responses = VecDeque::new();
                for item in items {
                    let Val::Record(_, fields) = item else {
                        return Err(Fault::Internal("HostResponse must be a record".into()));
                    };
                    let op = fields
                        .get("op")
                        .ok_or_else(|| Fault::Internal("HostResponse.op missing".into()))?
                        .as_text()?
                        .to_string();
                    let Val::Enum(_, variant, payload) = fields
                        .get("outcome")
                        .ok_or_else(|| Fault::Internal("HostResponse.outcome missing".into()))?
                    else {
                        return Err(Fault::Internal(
                            "HostResponse.outcome must be HostOutcome".into(),
                        ));
                    };
                    let outcome = match variant.as_str() {
                        "Ok" => ResponseOutcome::Ok(payload.first().cloned().ok_or_else(|| {
                            Fault::Internal("HostOutcome::Ok expects Json".into())
                        })?),
                        "Err" => ResponseOutcome::Err(
                            payload
                                .first()
                                .ok_or_else(|| {
                                    Fault::Internal("HostOutcome::Err expects Text".into())
                                })?
                                .as_text()?
                                .to_string(),
                        ),
                        "IoError" => ResponseOutcome::Io,
                        other => {
                            return Err(Fault::Internal(format!(
                                "unknown HostOutcome variant {other}"
                            )));
                        }
                    };
                    responses.push_back(Response { op, outcome });
                }
                Ok(self.add_provider(Provider::Host {
                    responses,
                    calls: Vec::new(),
                }))
            }
            "console_text" => {
                let id = args[0].as_handle()?;
                let Provider::Console { output, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("console provider expected".into()));
                };
                Ok(Val::Text(output.clone()))
            }
            "console_lines" => {
                let id = args[0].as_handle()?;
                let Provider::Console { output, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("console provider expected".into()));
                };
                let mut lines: Vec<&str> = output.split('\n').collect();
                if output.ends_with('\n') {
                    lines.pop();
                }
                Ok(Val::List(
                    lines
                        .into_iter()
                        .map(|line| Val::Text(line.strip_suffix('\r').unwrap_or(line).to_string()))
                        .collect(),
                ))
            }
            "remaining_input" => {
                let id = args[0].as_handle()?;
                let Provider::Console { input, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("console provider expected".into()));
                };
                Ok(Val::List(
                    input.iter().map(|line| Val::Text(line.clone())).collect(),
                ))
            }
            "fs_put" => {
                let id = args[0].as_handle()?;
                let path = args[1].as_text()?.to_string();
                let text = args[2].as_text()?.to_string();
                let Provider::MemFs { files, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("file provider expected".into()));
                };
                files.insert(path, text);
                Ok(Val::Handle(id))
            }
            "fs_fault" => {
                let id = args[0].as_handle()?;
                let path = args[1].as_text()?.to_string();
                let on_write = args[2].as_bool()?;
                let kind = args[3].as_text()?.to_string();
                let Provider::MemFs { faults, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("file provider expected".into()));
                };
                faults.insert(path, (on_write, kind));
                Ok(Val::Handle(id))
            }
            "fs_read" => {
                let id = args[0].as_handle()?;
                let path = args[1].as_text()?.to_string();
                let Provider::MemFs { files, faults, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("file provider expected".into()));
                };
                if let Some((on_write, _)) = faults.get(&path)
                    && !*on_write
                {
                    return Ok(Val::none());
                }
                Ok(match files.get(&path) {
                    Some(text) => Val::some(Val::Text(text.clone())),
                    None => Val::none(),
                })
            }
            "fs_read_text" => {
                let id = args[0].as_handle()?;
                let path = args[1].as_text()?.to_string();
                let Provider::MemFs { files, faults, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("file provider expected".into()));
                };
                if let Some((on_write, _)) = faults.get(&path)
                    && !*on_write
                {
                    return Err(Fault::Test(format!("fs_read_text fault on {path}")));
                }
                files
                    .get(&path)
                    .cloned()
                    .map(Val::Text)
                    .ok_or_else(|| Fault::Test(format!("fs_read_text: file not found {path}")))
            }
            "fs_list" => {
                let id = args[0].as_handle()?;
                let Provider::MemFs { files, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("file provider expected".into()));
                };
                Ok(Val::List(
                    files.keys().map(|k| Val::Text(k.clone())).collect(),
                ))
            }
            "fs_writes" => {
                let id = args[0].as_handle()?;
                let Provider::MemFs { writes, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("file provider expected".into()));
                };
                Ok(Val::List(
                    writes.iter().map(|w| Val::Text(w.clone())).collect(),
                ))
            }
            "clock_now" => {
                let id = args[0].as_handle()?;
                let Provider::Clock { now, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("clock provider expected".into()));
                };
                Ok(Val::Int(now.clone()))
            }
            "clock_sleeps" => {
                let id = args[0].as_handle()?;
                let Provider::Clock { sleeps, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("clock provider expected".into()));
                };
                Ok(Val::List(sleeps.iter().cloned().map(Val::Int).collect()))
            }
            "random_draws" => {
                let id = args[0].as_handle()?;
                let Provider::Random { draws, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("random provider expected".into()));
                };
                Ok(Val::List(draws.iter().cloned().map(Val::Int).collect()))
            }
            "scheduler_events" => {
                let id = args[0].as_handle()?;
                let Provider::Scheduler { state } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("scheduler provider expected".into()));
                };
                Ok(Val::List(
                    state.log.iter().map(|e| Val::Text(e.clone())).collect(),
                ))
            }
            "network_attempts" => {
                let id = args[0].as_handle()?;
                let Provider::Network { state } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("network provider expected".into()));
                };
                Ok(Val::List(
                    state
                        .attempts
                        .iter()
                        .map(|entry| Val::Text(entry.clone()))
                        .collect(),
                ))
            }
            "network_remaining" => {
                let id = args[0].as_handle()?;
                let Provider::Network { state } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("network provider expected".into()));
                };
                Ok(Val::Int(N::from(state.script.len())))
            }
            "network_idempotent_hits" => {
                let id = args[0].as_handle()?;
                let Provider::Network { state } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("network provider expected".into()));
                };
                Ok(Val::Int(N::from(state.idempotent_hits)))
            }
            "host_calls" => {
                let id = args[0].as_handle()?;
                let Provider::Host { calls, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("host provider expected".into()));
                };
                let mut out = Vec::with_capacity(calls.len());
                for call in calls.iter() {
                    let mut fields = Map::new();
                    fields.insert("op".into(), Val::Text(call.op.clone()));
                    fields.insert(
                        "args".into(),
                        Val::List(call.args.iter().map(|a| Val::Text(a.clone())).collect()),
                    );
                    fields.insert("outcome".into(), Val::Text(call.outcome.clone()));
                    out.push(Val::Record("HostCall".into(), fields));
                }
                Ok(Val::List(out))
            }
            "host_remaining" => {
                let id = args[0].as_handle()?;
                let Provider::Host { responses, .. } = self.provider_mut(id)? else {
                    return Err(Fault::Internal("host provider expected".into()));
                };
                Ok(Val::Int(N::from(responses.len())))
            }
            _ => Err(Fault::Internal(format!("unknown test builtin {name}"))),
        }
    }
}

enum Control {
    Normal,
    Return(Option<Val>),
    Break,
    Continue,
}

fn merge_outer(outer: &mut Map<String, Val>, inner: &Map<String, Val>) {
    for key in outer.keys().cloned().collect::<Vec<_>>() {
        if let Some(value) = inner.get(&key) {
            outer.insert(key, value.clone());
        }
    }
}

fn int_i64(value: &Val) -> Result<i64, Fault> {
    value
        .as_int()?
        .to_str_radix(10)
        .parse::<i64>()
        .map_err(|_| Fault::Internal("integer out of range".into()))
}

fn decode_json_typed(
    value: &Val,
    ty: &Ty,
    records: &Map<String, RecordDecl>,
) -> Result<Val, Fault> {
    let json = match value {
        Val::Enum(name, variant, payload) if name == "Json" => {
            Some((variant.as_str(), payload.as_slice()))
        }
        _ => None,
    };
    match ty {
        Ty::View(inner) => decode_json_typed(value, inner, records),
        Ty::Bool => match json {
            Some(("Bool", [Val::Bool(b)])) => Ok(Val::Bool(*b)),
            _ => Ok(Val::Bool(value.as_bool()?)),
        },
        Ty::Int(..) => match json {
            Some(("Int", [Val::Int(n)])) => Ok(Val::Int(n.clone())),
            _ => Ok(Val::Int(value.as_int()?.clone())),
        },
        Ty::Text => match json {
            Some(("Text", [Val::Text(text)])) => Ok(Val::Text(text.clone())),
            _ => Ok(Val::Text(value.as_text()?.to_string())),
        },
        Ty::Bytes => match value {
            Val::Bytes(data) => Ok(Val::Bytes(data.clone())),
            Val::Text(text) => crate::protocol_codec::base64_decode(text)
                .map(Val::Bytes)
                .map_err(|message| Fault::Internal(format!("invalid Bytes base64: {message}"))),
            _ => match json {
                Some(("Text", [Val::Text(text)])) => crate::protocol_codec::base64_decode(text)
                    .map(Val::Bytes)
                    .map_err(|message| Fault::Internal(format!("invalid Bytes base64: {message}"))),
                _ => Err(Fault::Internal(
                    "external effect expects Bytes base64 string".into(),
                )),
            },
        },
        Ty::Record(name) => {
            let (fields_json, map) = match json {
                Some(("Object", [Val::Map(map)])) => (Some(map), None),
                _ => match value {
                    Val::Record(_, fields) => (None, Some(fields)),
                    _ => {
                        return Err(Fault::Internal(
                            "external effect expects a record object".into(),
                        ));
                    }
                },
            };
            let decl = records
                .get(name)
                .ok_or_else(|| Fault::Internal(format!("unknown record {name}")))?;
            let mut fields = Map::new();
            for (field, field_ty) in &decl.fields {
                let raw = if let Some(map) = fields_json {
                    match map.get(&Val::Text(field.clone())) {
                        Some(v) => v,
                        None => {
                            return Err(Fault::Internal(format!(
                                "external effect record {name} is missing field {field}"
                            )));
                        }
                    }
                } else {
                    map.as_ref()
                        .and_then(|m| m.get(field))
                        .ok_or_else(|| Fault::Internal(format!("missing field {field}")))?
                };
                fields.insert(field.clone(), decode_json_typed(raw, field_ty, records)?);
            }
            Ok(Val::Record(name.clone(), fields))
        }
        Ty::Enum(name) => {
            if let Some(("Object", [Val::Map(map)])) = json {
                if map.len() == 1 {
                    let (key, payload) = map.iter().next().expect("one variant");
                    let Val::Text(variant) = key else {
                        return Err(Fault::Internal("enum variant name must be Text".into()));
                    };
                    let values = match payload {
                        Val::Enum(n, v, p) if n == "Json" && v == "Array" => match p.first() {
                            Some(Val::List(items)) => {
                                items.iter().map(decode_json_untyped).collect()
                            }
                            _ => vec![],
                        },
                        other => vec![decode_json_untyped(other)],
                    };
                    return Ok(Val::Enum(name.clone(), variant.clone(), values));
                }
            }
            match value {
                Val::Enum(enum_name, variant, payload) if enum_name != "Json" => {
                    Ok(Val::Enum(name.clone(), variant.clone(), payload.clone()))
                }
                _ => Err(Fault::Internal(format!(
                    "external effect expects enum {name}"
                ))),
            }
        }
        Ty::Option(inner) => match json {
            Some(("Null", [])) => Ok(Val::none()),
            _ => Ok(Val::some(decode_json_typed(value, inner, records)?)),
        },
        Ty::Result(ok, err) => match json {
            Some(("Object", [Val::Map(map)])) if map.len() == 1 => {
                let (key, payload) = map.iter().next().expect("one result variant");
                let Val::Text(variant) = key else {
                    return Err(Fault::Internal("Result variant must be Text".into()));
                };
                match variant.as_str() {
                    "Ok" => Ok(Val::ok(decode_json_typed(payload, ok, records)?)),
                    "Err" => Ok(Val::err(decode_json_typed(payload, err, records)?)),
                    _ => Err(Fault::Internal("Result variant must be Ok or Err".into())),
                }
            }
            _ => match value {
                Val::Enum(_, variant, payload) if variant == "Ok" => {
                    Ok(Val::ok(decode_json_typed(
                        payload
                            .first()
                            .ok_or_else(|| Fault::Internal("Ok payload missing".into()))?,
                        ok,
                        records,
                    )?))
                }
                Val::Enum(_, variant, payload) if variant == "Err" => {
                    Ok(Val::err(decode_json_typed(
                        payload
                            .first()
                            .ok_or_else(|| Fault::Internal("Err payload missing".into()))?,
                        err,
                        records,
                    )?))
                }
                _ => Err(Fault::Internal(
                    "external effect expects Result object".into(),
                )),
            },
        },
        Ty::List(inner) | Ty::Slice(inner) | Ty::Array(inner) => {
            let items: Vec<Val> = match json {
                Some(("Array", [Val::List(items)])) => items.clone(),
                _ => match value {
                    Val::List(items) | Val::Slice(items) => items.clone(),
                    Val::Array(items) => items.borrow().clone(),
                    _ => return Err(Fault::Internal("external effect expects an array".into())),
                },
            };
            let decoded = items
                .iter()
                .map(|item| decode_json_typed(item, inner, records))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(match ty {
                Ty::Array(_) => Val::Array(Rc::new(RefCell::new(decoded))),
                Ty::Slice(_) => Val::Slice(decoded),
                _ => Val::List(decoded),
            })
        }
        Ty::Map(_, _) => match json {
            Some(("Object", [Val::Map(map)])) => Ok(Val::Map(map.clone())),
            _ => match value {
                Val::Map(map) => Ok(Val::Map(map.clone())),
                _ => Err(Fault::Internal(
                    "external effect expects a Map object".into(),
                )),
            },
        },
        Ty::Set(inner) => {
            let items: Vec<Val> = match json {
                Some(("Array", [Val::List(items)])) => items.clone(),
                _ => match value {
                    Val::Set(s) => s.clone(),
                    _ => {
                        return Err(Fault::Internal(
                            "external effect expects a set array".into(),
                        ));
                    }
                },
            };
            let mut s: Vec<Val> = Vec::new();
            for item in &items {
                let decoded = decode_json_typed(item, inner, records)?;
                if !s.contains(&decoded) {
                    s.push(decoded);
                }
            }
            Ok(Val::Set(s))
        }
        Ty::Task(_) | Ty::Channel(_) => Err(Fault::Internal(
            "task and channel handles are not supported by the interpreter test runner".into(),
        )),
    }
}

fn decode_json_untyped(value: &Val) -> Val {
    match value {
        Val::Enum(name, variant, payload) if name == "Json" => match variant.as_str() {
            "Null" => Val::none(),
            "Bool" => payload.first().cloned().unwrap_or(Val::Bool(false)),
            "Int" => payload.first().cloned().unwrap_or(Val::Int(N::from(0))),
            "Text" => payload.first().cloned().unwrap_or(Val::Text(String::new())),
            "Array" => match payload.first() {
                Some(Val::List(items)) => {
                    Val::List(items.iter().map(decode_json_untyped).collect())
                }
                _ => Val::List(vec![]),
            },
            "Object" => match payload.first() {
                Some(Val::Map(map)) => Val::Map(map.clone()),
                _ => Val::Map(OrderedMap::new()),
            },
            _ => value.clone(),
        },
        other => other.clone(),
    }
}

fn val_to_text(value: &Val) -> String {
    match value {
        Val::Int(n) => n.to_string(),
        Val::Bool(b) => b.to_string(),
        Val::Text(s) => s.clone(),
        Val::Bytes(data) => crate::protocol_codec::hex_encode(data),
        Val::Enum(name, variant, payload) => {
            if payload.is_empty() {
                format!("{name}::{variant}")
            } else {
                let parts: Vec<String> = payload.iter().map(val_to_text).collect();
                format!("{name}::{variant}({})", parts.join(", "))
            }
        }
        Val::Record(name, fields) => {
            let parts: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{k}: {}", val_to_text(v)))
                .collect();
            format!("{name} {{ {} }}", parts.join(", "))
        }
        Val::List(items) | Val::Slice(items) => {
            let parts: Vec<String> = items.iter().map(val_to_text).collect();
            format!("[{}]", parts.join(", "))
        }
        Val::Map(map) => {
            let parts: Vec<String> = map
                .iter()
                .map(|(k, v)| format!("{}: {}", val_to_text(k), val_to_text(v)))
                .collect();
            format!("{{{}}}", parts.join(", "))
        }
        Val::Array(items) => {
            let parts: Vec<String> = items.borrow().iter().map(val_to_text).collect();
            format!("[{}]", parts.join(", "))
        }
        Val::Set(set) => {
            let parts: Vec<String> = set.iter().map(val_to_text).collect();
            format!("{{{}}}", parts.join(", "))
        }
        Val::Handle(id) => format!("<provider:{id}>"),
    }
}

fn json_decimal_val(text: String) -> Val {
    Val::Enum("Json".into(), "Decimal".into(), vec![Val::Text(text)])
}

fn cache_json_to_val(json: &Json) -> Result<Val, String> {
    match json {
        Json::Null => Ok(Val::Enum("Json".into(), "Null".into(), vec![])),
        Json::Bool(b) => Ok(Val::Enum("Json".into(), "Bool".into(), vec![Val::Bool(*b)])),
        Json::Number(text) => {
            if text.contains('.') || text.contains('e') || text.contains('E') {
                let canonical = crate::protocol_codec::normalize_json_decimal(text)?;
                Ok(json_decimal_val(canonical))
            } else {
                let n = text
                    .parse::<N>()
                    .map_err(|_| format!("invalid JSON integer {text}"))?;
                Ok(Val::Enum("Json".into(), "Int".into(), vec![Val::Int(n)]))
            }
        }
        Json::String(text) => Ok(Val::Enum(
            "Json".into(),
            "Text".into(),
            vec![Val::Text(text.clone())],
        )),
        Json::Array(items) => Ok(Val::Enum(
            "Json".into(),
            "Array".into(),
            vec![Val::List(
                items
                    .iter()
                    .map(cache_json_to_val)
                    .collect::<Result<Vec<_>, _>>()?,
            )],
        )),
        Json::Object(fields) => {
            let mut map = OrderedMap::new();
            for (key, value) in fields {
                map.insert(Val::Text(key.clone()), cache_json_to_val(value)?);
            }
            Ok(Val::Enum(
                "Json".into(),
                "Object".into(),
                vec![Val::Map(map)],
            ))
        }
    }
}

fn val_to_cache_json(value: &Val) -> Result<Json, String> {
    match value {
        Val::Enum(name, variant, payload) if name == "Json" => match variant.as_str() {
            "Null" => Ok(Json::Null),
            "Bool" => Ok(Json::Bool(
                payload
                    .first()
                    .ok_or("Json::Bool expects argument")?
                    .as_bool()
                    .map_err(|e| e.message())?,
            )),
            "Int" => Ok(Json::Number(
                payload
                    .first()
                    .ok_or("Json::Int expects argument")?
                    .as_int()
                    .map_err(|e| e.message())?
                    .to_string(),
            )),
            "Decimal" => {
                let text = match payload.first().map(|v| v.as_text()) {
                    Some(Ok(text)) => text,
                    _ => return Err("Json::Decimal expects Text".into()),
                };
                let canonical = crate::protocol_codec::normalize_json_decimal(text)?;
                Ok(Json::Number(canonical))
            }
            "Text" => Ok(Json::String(
                payload
                    .first()
                    .ok_or("Json::Text expects argument")?
                    .as_text()
                    .map_err(|e| e.message())?
                    .to_string(),
            )),
            "Array" => {
                let Val::List(items) = payload.first().ok_or("Json::Array expects argument")?
                else {
                    return Err("Json::Array expects List<Json>".into());
                };
                let items = items
                    .iter()
                    .map(val_to_cache_json)
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Json::Array(items))
            }
            "Object" => {
                let Val::Map(map) = payload.first().ok_or("Json::Object expects argument")? else {
                    return Err("Json::Object expects Map<Text, Json>".into());
                };
                let mut fields = Map::new();
                for (key, value) in map {
                    let Val::Text(key) = key else {
                        return Err("Json::Object key must be Text".into());
                    };
                    fields.insert(key.clone(), val_to_cache_json(value)?);
                }
                Ok(Json::Object(fields))
            }
            other => Err(format!("unknown Json variant {other}")),
        },
        _ => Err("expected a Json value".into()),
    }
}

// ---------------------------------------------------------------------------
// Contract inputs, shrinking, replay and reports
// ---------------------------------------------------------------------------

struct InputGen {
    state: u64,
}

impl InputGen {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }
    fn next_u64(&mut self) -> u64 {
        next_random(&mut self.state)
    }
    fn next_bool(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }
    fn next_below(&mut self, upper: u64) -> u64 {
        if upper == 0 {
            0
        } else {
            self.next_u64() % upper
        }
    }
    fn gen_value(&mut self, ty: &Ty, eval: &mut Eval, module: &Module) -> Result<Val, Fault> {
        match ty {
            Ty::View(inner) => self.gen_value(inner, eval, module),
            Ty::Bool => Ok(Val::Bool(self.next_bool())),
            Ty::Int(lo, hi) => {
                let bits = self.next_u64();
                match (lo, hi) {
                    (Some(l), Some(h)) => {
                        let span = h - l;
                        let max_span = N::from(1_000_000u64);
                        if span <= max_span {
                            let span_u = span
                                .to_str_radix(10)
                                .parse::<u64>()
                                .unwrap_or(0)
                                .saturating_add(1);
                            Ok(Val::Int(l + N::from(self.next_below(span_u))))
                        } else {
                            let r = N::from(bits);
                            Ok(Val::Int(l + r % (&span + 1)))
                        }
                    }
                    (Some(l), None) => {
                        let span = if bits % 4 == 0 {
                            // Exercise large values without an artificial business ceiling.
                            N::from(self.next_u64()) * N::from(1_000_000u64)
                        } else {
                            N::from(self.next_u64() % 1000)
                        };
                        Ok(Val::Int(l + span))
                    }
                    (None, Some(h)) => {
                        let span = if bits % 4 == 0 {
                            N::from(self.next_u64()) * N::from(1_000_000u64)
                        } else {
                            N::from(self.next_u64() % 1000)
                        };
                        Ok(Val::Int(h - span))
                    }
                    (None, None) => {
                        let magnitude = if bits % 8 == 0 {
                            N::from(self.next_u64()) * N::from(1_000_000u64)
                        } else {
                            N::from(self.next_u64() % 1000)
                        };
                        let value = if bits & 1 == 0 { magnitude } else { -magnitude };
                        Ok(Val::Int(value))
                    }
                }
            }
            Ty::Text => {
                let alphabet = ['a', 'b', 'c', '0', '1', ' ', '_'];
                let len = self.next_below(9) as usize;
                let mut text = String::new();
                for _ in 0..len {
                    text.push(alphabet[self.next_below(alphabet.len() as u64) as usize]);
                }
                Ok(Val::Text(text))
            }
            Ty::Bytes => {
                let len = self.next_below(8) as usize;
                let data = (0..len).map(|_| (self.next_u64() & 0xff) as u8).collect();
                Ok(Val::Bytes(data))
            }
            Ty::Enum(name) => {
                let decl = eval
                    .enums
                    .get(name)
                    .cloned()
                    .ok_or_else(|| Fault::Internal(format!("unknown enum {name}")))?;
                let index = self.next_below(decl.variants.len() as u64) as usize;
                let (variant, payload) = &decl.variants[index];
                let mut values = Vec::with_capacity(payload.len());
                for field_ty in payload {
                    values.push(self.gen_value(field_ty, eval, module)?);
                }
                Ok(Val::Enum(name.clone(), variant.clone(), values))
            }
            Ty::Option(inner) => {
                if self.next_bool() {
                    Ok(Val::some(self.gen_value(inner, eval, module)?))
                } else {
                    Ok(Val::none())
                }
            }
            Ty::Result(ok, err) => {
                if self.next_bool() {
                    Ok(Val::ok(self.gen_value(ok, eval, module)?))
                } else {
                    Ok(Val::err(self.gen_value(err, eval, module)?))
                }
            }
            Ty::Record(name) => {
                let decl = eval
                    .records
                    .get(name)
                    .cloned()
                    .ok_or_else(|| Fault::Internal(format!("unknown record {name}")))?;
                let mut fields = Map::new();
                for (field, field_ty) in &decl.fields {
                    fields.insert(field.clone(), self.gen_value(field_ty, eval, module)?);
                }
                Ok(Val::Record(name.clone(), fields))
            }
            Ty::List(inner) => {
                let len = self.next_below(4) as usize;
                let mut items = Vec::with_capacity(len);
                for _ in 0..len {
                    items.push(self.gen_value(inner, eval, module)?);
                }
                Ok(Val::List(items))
            }
            Ty::Array(inner) => {
                let len = self.next_below(4) as usize;
                let mut items = Vec::with_capacity(len);
                for _ in 0..len {
                    items.push(self.gen_value(inner, eval, module)?);
                }
                Ok(Val::Array(Rc::new(RefCell::new(items))))
            }
            Ty::Slice(inner) => {
                let len = self.next_below(4) as usize;
                let mut items = Vec::with_capacity(len);
                for _ in 0..len {
                    items.push(self.gen_value(inner, eval, module)?);
                }
                Ok(Val::Slice(items))
            }
            Ty::Map(key, value) => {
                let len = self.next_below(4) as usize;
                let mut map = OrderedMap::new();
                for _ in 0..len {
                    let k = self.gen_value(key, eval, module)?;
                    let v = self.gen_value(value, eval, module)?;
                    map.insert(k, v);
                }
                Ok(Val::Map(map))
            }
            Ty::Set(inner) => {
                let len = self.next_below(4) as usize;
                let mut set: Vec<Val> = Vec::new();
                for _ in 0..len {
                    let k = self.gen_value(inner, eval, module)?;
                    if !set.contains(&k) {
                        set.push(k);
                    }
                }
                Ok(Val::Set(set))
            }
            Ty::Task(_) | Ty::Channel(_) => Err(Fault::Internal(
                "task and channel values are not generated".into(),
            )),
        }
    }
}

fn typed_input_json(ty: &Ty, value: &Val) -> Json {
    match ty {
        Ty::Int(..) => Json::String(value.as_int().map(|n| n.to_string()).unwrap_or_default()),
        Ty::Bool => Json::String(value.as_bool().map(|b| b.to_string()).unwrap_or_default()),
        Ty::Text => Json::String(val_to_text(value)),
        Ty::Bytes => Json::String(
            value
                .as_bytes()
                .map(crate::protocol_codec::hex_encode)
                .unwrap_or_default(),
        ),
        _ => val_to_generic_json(value),
    }
}

fn val_to_generic_json(value: &Val) -> Json {
    match value {
        Val::Int(n) => Json::String(n.to_string()),
        Val::Bool(b) => Json::String(b.to_string()),
        Val::Text(s) => Json::String(s.clone()),
        Val::Bytes(data) => Json::String(crate::protocol_codec::hex_encode(data)),
        Val::Enum(_, variant, payload) => {
            if payload.len() == 1 {
                Json::object([(variant.as_str(), val_to_generic_json(&payload[0]))])
            } else if payload.is_empty() {
                Json::String(variant.clone())
            } else {
                let items = payload.iter().map(val_to_generic_json).collect();
                Json::object([(variant.as_str(), Json::Array(items))])
            }
        }
        Val::Record(_, fields) => Json::Object(
            fields
                .iter()
                .map(|(k, v)| (k.clone(), val_to_generic_json(v)))
                .collect(),
        ),
        Val::List(items) | Val::Slice(items) => {
            Json::Array(items.iter().map(val_to_generic_json).collect())
        }
        Val::Array(items) => Json::Array(items.borrow().iter().map(val_to_generic_json).collect()),
        Val::Map(map) => Json::Array(
            map.iter()
                .map(|(k, v)| Json::Array(vec![val_to_generic_json(k), val_to_generic_json(v)]))
                .collect(),
        ),
        Val::Set(set) => Json::Array(set.iter().map(val_to_generic_json).collect()),
        Val::Handle(id) => Json::String(format!("<provider:{id}>")),
    }
}

fn json_to_typed_input(
    ty: &Ty,
    json: &Json,
    records: Option<&Map<String, RecordDecl>>,
) -> Result<Val, String> {
    match ty {
        Ty::View(inner) => json_to_typed_input(inner, json, records),
        Ty::Int(lo, hi) => {
            let text = match json {
                Json::String(s) => s.clone(),
                Json::Number(s) => s.clone(),
                _ => return Err("integer input must be a decimal string".into()),
            };
            let n = text
                .parse::<N>()
                .map_err(|_| format!("invalid integer input {text}"))?;
            if let Some(l) = lo
                && &n < l
            {
                return Err(format!("input {n} below domain minimum {l}"));
            }
            if let Some(h) = hi
                && &n > h
            {
                return Err(format!("input {n} above domain maximum {h}"));
            }
            Ok(Val::Int(n))
        }
        Ty::Bool => match json {
            Json::Bool(b) => Ok(Val::Bool(*b)),
            Json::String(s) if s == "true" => Ok(Val::Bool(true)),
            Json::String(s) if s == "false" => Ok(Val::Bool(false)),
            _ => Err("boolean input must be true or false".into()),
        },
        Ty::Text => match json {
            Json::String(s) => Ok(Val::Text(s.clone())),
            _ => Err("text input must be a JSON string".into()),
        },
        Ty::Bytes => match json {
            Json::String(s) => crate::protocol_codec::hex_decode(s)
                .map(Val::Bytes)
                .map_err(|message| format!("invalid hex Bytes input: {message}")),
            _ => Err("bytes input must be a hex string".into()),
        },
        Ty::Option(inner) => match json {
            Json::Null => Ok(Val::none()),
            Json::String(s) if s == "None" => Ok(Val::none()),
            Json::Object(map) => {
                if let Some(some) = map.get("Some") {
                    return Ok(Val::some(json_to_typed_input(inner, some, records)?));
                }
                if let Some(none) = map.get("None") {
                    let _ = none;
                    return Ok(Val::none());
                }
                Err("Option input must be None or Some".into())
            }
            other => Ok(Val::some(json_to_typed_input(inner, other, records)?)),
        },
        Ty::Result(ok, err) => match json {
            Json::Object(map) => {
                if let Some(value) = map.get("Ok") {
                    return Ok(Val::ok(json_to_typed_input(ok, value, records)?));
                }
                if let Some(value) = map.get("Err") {
                    return Ok(Val::err(json_to_typed_input(err, value, records)?));
                }
                Err("Result input must contain Ok or Err".into())
            }
            _ => Err("Result input must be an object".into()),
        },
        Ty::Enum(name) => match json {
            Json::String(variant) => Ok(Val::Enum(name.clone(), variant.clone(), vec![])),
            Json::Object(map) if map.len() == 1 => {
                let (variant, payload) = map.iter().next().expect("one variant");
                let values = match payload {
                    Json::Array(items) => items.clone(),
                    other => vec![other.clone()],
                };
                Ok(Val::Enum(
                    name.clone(),
                    variant.clone(),
                    values.iter().map(val_from_generic_json).collect(),
                ))
            }
            _ => Err(format!("enum input for {name} must be a variant object")),
        },
        Ty::Record(name) => match json {
            Json::Object(map) => {
                let mut fields = Map::new();
                if let Some(records) = records
                    && let Some(decl) = records.get(name)
                {
                    for (field, field_ty) in &decl.fields {
                        let raw = map
                            .get(field)
                            .ok_or_else(|| format!("missing field {field} in {name}"))?;
                        fields.insert(
                            field.clone(),
                            json_to_typed_input(field_ty, raw, Some(records))?,
                        );
                    }
                } else {
                    for (k, v) in map {
                        fields.insert(k.clone(), val_from_generic_json(v));
                    }
                }
                Ok(Val::Record(name.clone(), fields))
            }
            _ => Err(format!("record input for {name} must be an object")),
        },
        Ty::List(inner) | Ty::Slice(inner) | Ty::Array(inner) => match json {
            Json::Array(items) => {
                let values = items
                    .iter()
                    .map(|item| json_to_typed_input(inner, item, records))
                    .collect::<Result<Vec<_>, _>>()?;
                match ty {
                    Ty::Array(_) => Ok(Val::Array(Rc::new(RefCell::new(values)))),
                    Ty::Slice(_) => Ok(Val::Slice(values)),
                    _ => Ok(Val::List(values)),
                }
            }
            _ => Err("collection input must be a JSON array".into()),
        },
        Ty::Map(_, _) => match json {
            Json::Array(pairs) => {
                let mut map = OrderedMap::new();
                for pair in pairs {
                    let Json::Array(kv) = pair else {
                        return Err("Map input entry must be a [key, value] pair".into());
                    };
                    if kv.len() != 2 {
                        return Err("Map input entry must be a [key, value] pair".into());
                    }
                    let key = val_from_generic_json(&kv[0]);
                    map.insert(key, val_from_generic_json(&kv[1]));
                }
                Ok(Val::Map(map))
            }
            _ => Err("Map input must be a JSON array of pairs".into()),
        },
        Ty::Set(inner) => match json {
            Json::Array(items) => {
                let mut set: Vec<Val> = Vec::new();
                for item in items {
                    let value = json_to_typed_input(inner, item, records)?;
                    if !set.contains(&value) {
                        set.push(value);
                    }
                }
                Ok(Val::Set(set))
            }
            _ => Err("Set input must be a JSON array".into()),
        },
        Ty::Task(_) | Ty::Channel(_) => {
            Err("task and channel inputs are not supported".into())
        }
    }
}

fn val_from_generic_json(json: &Json) -> Val {
    match json {
        Json::Null => Val::none(),
        Json::Bool(b) => Val::Bool(*b),
        Json::Number(s) => s
            .parse::<N>()
            .map(Val::Int)
            .unwrap_or_else(|_| Val::Text(s.clone())),
        Json::String(s) => {
            if s == "true" {
                Val::Bool(true)
            } else if s == "false" {
                Val::Bool(false)
            } else if let Ok(n) = s.parse::<N>() {
                Val::Int(n)
            } else {
                Val::Text(s.clone())
            }
        }
        Json::Array(items) => Val::List(items.iter().map(val_from_generic_json).collect()),
        Json::Object(fields) => Val::Record(
            "anonymous".into(),
            fields
                .iter()
                .map(|(k, v)| (k.clone(), val_from_generic_json(v)))
                .collect(),
        ),
    }
}

fn check_invariants(
    eval: &mut Eval,
    ty: &Ty,
    value: &Val,
    env: Option<&Map<String, Val>>,
) -> Result<bool, Fault> {
    match ty {
        Ty::Record(name) => {
            let Some(decl) = eval.records.get(name).cloned() else {
                return Ok(false);
            };
            let Val::Record(_, fields) = value else {
                return Ok(false);
            };
            if fields.len() != decl.fields.len() {
                return Ok(false);
            }
            for (field, field_ty) in &decl.fields {
                let Some(v) = fields.get(field) else {
                    return Ok(false);
                };
                if !check_invariants(eval, field_ty, v, None)? {
                    return Ok(false);
                }
            }
            for inv in &decl.invariants {
                if !eval.eval_expr(inv, fields)?.as_bool()? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Ty::Option(inner) => match value {
            Val::Enum(_, variant, payload) if variant == "None" => Ok(payload.is_empty()),
            Val::Enum(_, variant, payload) if variant == "Some" && payload.len() == 1 => {
                check_invariants(eval, inner, &payload[0], env)
            }
            _ => Ok(true),
        },
        Ty::Result(ok, err) => match value {
            Val::Enum(_, variant, payload) if variant == "Ok" && payload.len() == 1 => {
                check_invariants(eval, ok, &payload[0], env)
            }
            Val::Enum(_, variant, payload) if variant == "Err" && payload.len() == 1 => {
                check_invariants(eval, err, &payload[0], env)
            }
            _ => Ok(true),
        },
        Ty::List(inner) | Ty::Array(inner) | Ty::Slice(inner) => match value {
            Val::List(items) | Val::Slice(items) => {
                for item in items {
                    if !check_invariants(eval, inner, item, None)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Val::Array(items) => {
                for item in items.borrow().iter() {
                    if !check_invariants(eval, inner, item, None)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(true),
        },
        _ => Ok(true),
    }
}

fn input_env(f: &Fun, values: &[Val]) -> Map<String, Val> {
    let mut env = Map::new();
    for ((name, _), value) in f.args.iter().zip(values) {
        env.insert(name.clone(), value.clone());
    }
    env
}

struct CheckOutcome {
    verdict: &'static str,
    outputs: Vec<(String, Val)>,
    error: Option<String>,
}

fn check_function_input(
    eval: &mut Eval,
    f: &Fun,
    values: &[Val],
    obligation: &str,
) -> Result<CheckOutcome, Fault> {
    let env = input_env(f, values);
    for ((_, ty), value) in f.args.iter().zip(values) {
        if !check_invariants(eval, ty, value, None)? {
            return Ok(CheckOutcome {
                verdict: "invalid",
                outputs: vec![],
                error: Some("typed input fails domain/invariants".into()),
            });
        }
    }
    if !eval.eval_expr(&f.p, &env)?.as_bool()? {
        return Ok(CheckOutcome {
            verdict: "invalid",
            outputs: vec![],
            error: Some("input violates requires".into()),
        });
    }
    if obligation == "Precondition" {
        return Ok(CheckOutcome {
            verdict: "held",
            outputs: vec![],
            error: None,
        });
    }
    let body = f
        .body
        .as_ref()
        .ok_or_else(|| Fault::Internal(format!("function {} has no body", f.name)))?;
    let result = eval.eval_expr(body, &env)?;
    let mut qenv = env.clone();
    qenv.insert("result".into(), result.clone());
    let holds = eval.eval_expr(&f.q, &qenv)?.as_bool()?;
    Ok(CheckOutcome {
        verdict: if holds { "held" } else { "refuted" },
        outputs: vec![("result".into(), result)],
        error: None,
    })
}

fn verify_input(
    module: &Module,
    step_limit: usize,
    f: &Fun,
    values: &[Val],
    obligation: &str,
) -> Result<CheckOutcome, Fault> {
    let mut eval = Eval::new(module, step_limit);
    let first = check_function_input(&mut eval, f, values, obligation)?;
    if first.verdict != "refuted" {
        return Ok(first);
    }
    // Independent second pass from fresh state before declaring a counterexample.
    let mut eval2 = Eval::new(module, step_limit);
    let second = check_function_input(&mut eval2, f, values, obligation)?;
    if second.verdict == "refuted" {
        Ok(second)
    } else {
        Err(Fault::Internal(
            "semantic evaluator disagreement on repeated confirmation".into(),
        ))
    }
}

const SEMANTIC_CONFIRM_STEP_LIMIT: usize = 1_000_000;

fn scalar_input_values(f: &Fun, inputs: &Map<String, N>) -> Option<Vec<Val>> {
    if inputs.len() != f.args.len() {
        return None;
    }
    let mut values = Vec::with_capacity(f.args.len());
    for (name, ty) in &f.args {
        let n = inputs.get(name)?;
        match ty {
            Ty::Int(lo, hi) => {
                if lo.as_ref().is_some_and(|bound| n < bound)
                    || hi.as_ref().is_some_and(|bound| n > bound)
                {
                    return None;
                }
                values.push(Val::Int(n.clone()));
            }
            Ty::Bool => values.push(Val::Bool(n != &N::from(0))),
            _ => return None,
        }
    }
    Some(values)
}

/// T1 semantic recheck of a concrete SMT model for a pure function's
/// postcondition. Returns the typed cache witness only after two independent
/// evaluator passes refute the same obligation.
pub(super) fn confirm_postcondition_counterexample(
    module: &Module,
    symbol: &str,
    smt_inputs: &Map<String, N>,
) -> Option<Json> {
    let f = find_fn(module, symbol)?;
    let values = scalar_input_values(f, smt_inputs)?;
    let outcome = verify_input(
        module,
        SEMANTIC_CONFIRM_STEP_LIMIT,
        f,
        &values,
        "Postcondition",
    )
    .ok()?;
    if outcome.verdict != "refuted" {
        return None;
    }
    Some(Json::object([
        ("inputs", inputs_to_json(f, &values)),
        ("outputs", outputs_to_json(&outcome.outputs)),
    ]))
}

fn witness_input_env(module: &Module, symbol: &str, witness: &Json) -> Option<Map<String, N>> {
    let f = find_fn(module, symbol)?;
    let Json::Object(fields) = witness else {
        return None;
    };
    let Json::Object(inputs) = fields.get("inputs")? else {
        return None;
    };
    if inputs.len() != f.args.len() {
        return None;
    }
    let mut env = Map::new();
    for (name, ty) in &f.args {
        let Json::String(text) = inputs.get(name)? else {
            return None;
        };
        let n = match ty {
            Ty::Int(lo, hi) => {
                let n: N = text.parse().ok()?;
                if lo.as_ref().is_some_and(|bound| &n < bound)
                    || hi.as_ref().is_some_and(|bound| &n > bound)
                {
                    return None;
                }
                n
            }
            Ty::Bool => match text.as_str() {
                "true" | "1" => N::from(1),
                "false" | "0" => N::from(0),
                _ => return None,
            },
            _ => return None,
        };
        env.insert(name.clone(), n);
    }
    Some(env)
}

/// Validates a cached `sat` witness against the current module and returns the
/// concrete inputs for the diagnostic. A structurally or semantically invalid
/// witness is never reused as a refutation.
pub(super) fn confirm_cached_postcondition(
    module: &Module,
    symbol: &str,
    witness: &Json,
) -> Option<Map<String, N>> {
    let inputs = witness_input_env(module, symbol, witness)?;
    let canonical = confirm_postcondition_counterexample(module, symbol, &inputs)?;
    if canonical != *witness {
        return None;
    }
    Some(inputs)
}

fn enum_variant_index(module: &Module, name: &str, variant: &str) -> u64 {
    match name {
        "Option" => u64::from(variant == "Some"),
        "Result" => u64::from(variant == "Err"),
        _ => module
            .enums
            .iter()
            .find(|e| e.name == name)
            .and_then(|e| e.variants.iter().position(|(v, _)| v == variant))
            .unwrap_or(0) as u64,
    }
}

fn metric_value(module: &Module, ty: &Ty, value: &Val) -> (N, N, N) {
    let zero = N::from(0);
    match (ty, value) {
        (Ty::Int(..), Val::Int(v)) => {
            let distance = if v < &zero { -v.clone() } else { v.clone() };
            (distance, zero.clone(), zero)
        }
        (Ty::Bool, Val::Bool(b)) => (N::from(u64::from(*b)), zero.clone(), zero),
        (Ty::Text, Val::Text(text)) => (zero.clone(), N::from(text.chars().count()), zero),
        (Ty::Enum(name), Val::Enum(_, variant, payload)) => {
            let mut p = zero.clone();
            let mut s = zero.clone();
            let mut t = N::from(enum_variant_index(module, name, variant));
            for item in payload {
                let (ip, is, it) = metric_value(module, &Ty::Int(None, None), item);
                p += ip;
                s += is;
                t += it;
            }
            (p, s, t)
        }
        (Ty::Option(inner), Val::Enum(_, variant, payload)) => {
            let order = u64::from(variant == "Some");
            let mut p = zero.clone();
            let mut s = zero.clone();
            let mut t = N::from(order);
            if let Some(item) = payload.first() {
                let (ip, is, it) = metric_value(module, inner, item);
                p += ip;
                s += is;
                t += it;
            }
            (p, s, t)
        }
        (Ty::Result(ok, err), Val::Enum(_, variant, payload)) => {
            let order = u64::from(variant == "Err");
            let mut p = zero.clone();
            let mut s = zero.clone();
            let mut t = N::from(order);
            if let Some(item) = payload.first() {
                let inner = if variant == "Err" { err } else { ok };
                let (ip, is, it) = metric_value(module, inner, item);
                p += ip;
                s += is;
                t += it;
            }
            (p, s, t)
        }
        (Ty::Record(name), Val::Record(_, fields)) => {
            let mut p = zero.clone();
            let mut s = zero.clone();
            let mut t = zero.clone();
            if let Some(decl) = module.records.iter().find(|r| r.name == *name) {
                for (field, field_ty) in &decl.fields {
                    if let Some(v) = fields.get(field) {
                        let (fp, fs, ft) = metric_value(module, field_ty, v);
                        p += fp;
                        s += fs;
                        t += ft;
                    }
                }
            }
            (p, s, t)
        }
        (Ty::List(inner), Val::List(items)) | (Ty::Slice(inner), Val::Slice(items)) => {
            let mut p = zero.clone();
            let mut s = N::from(items.len());
            let mut t = zero.clone();
            for item in items {
                let (ip, is, it) = metric_value(module, inner, item);
                p += ip;
                s += is;
                t += it;
            }
            (p, s, t)
        }
        (Ty::Array(inner), Val::Array(items)) => {
            let items = items.borrow();
            let mut p = zero.clone();
            let mut s = N::from(items.len());
            let mut t = zero.clone();
            for item in items.iter() {
                let (ip, is, it) = metric_value(module, inner, item);
                p += ip;
                s += is;
                t += it;
            }
            (p, s, t)
        }
        (Ty::Set(inner), Val::Set(set)) => {
            let mut p = zero.clone();
            let mut s = N::from(set.len());
            let mut t = zero.clone();
            for key in set {
                let (ip, is, it) = metric_value(module, inner, key);
                p += ip;
                s += is;
                t += it;
            }
            (p, s, t)
        }
        _ => (zero.clone(), zero.clone(), zero),
    }
}

fn metric_of(module: &Module, f: &Fun, values: &[Val]) -> N {
    let mut primary = N::from(0);
    let mut secondary = N::from(0);
    let mut tertiary = N::from(0);
    for ((_, ty), value) in f.args.iter().zip(values) {
        let (p, s, t) = metric_value(module, ty, value);
        primary += p;
        secondary += s;
        tertiary += t;
    }
    let base = N::from(1_000_000_000_000_000_000u64);
    primary * &base * &base + secondary * &base + tertiary
}

fn candidate_values(ty: &Ty, value: &Val, eval: &mut Eval) -> Vec<Val> {
    let mut out = Vec::new();
    match (ty, value) {
        (Ty::Int(lo, hi), Val::Int(v)) => {
            let mut push = |n: N| {
                let nv = Val::Int(n);
                if &nv != value {
                    out.push(nv);
                }
            };
            let zero = N::from(0);
            if lo.as_ref().is_none_or(|l| &zero >= l) && hi.as_ref().is_none_or(|h| &zero <= h) {
                push(zero.clone());
            }
            if lo.as_ref().is_none_or(|l| l <= &N::from(1))
                && hi.as_ref().is_none_or(|h| h >= &N::from(1))
            {
                push(N::from(1));
            }
            if lo.as_ref().is_none_or(|l| l <= &N::from(-1))
                && hi.as_ref().is_none_or(|h| h >= &N::from(-1))
            {
                push(N::from(-1));
            }
            if let Some(l) = lo {
                push(l.clone());
            }
            if let Some(h) = hi {
                push(h.clone());
            }
            if v > &N::from(0) {
                let half = v / 2;
                push(half);
                push(v - 1);
            } else if v < &N::from(0) {
                let half = v / 2;
                push(half);
                push(v + 1);
            }
        }
        (Ty::Bool, Val::Bool(b)) => {
            out.push(Val::Bool(!*b));
        }
        (Ty::Text, Val::Text(text)) => {
            let chars: Vec<char> = text.chars().collect();
            out.push(Val::Text(String::new()));
            for len in 1..chars.len() {
                out.push(Val::Text(chars[..len].iter().collect()));
                out.push(Val::Text(chars[len..].iter().collect()));
            }
        }
        (Ty::Enum(name), Val::Enum(_, variant, _)) => {
            let decl = eval.enums.get(name).cloned();
            if let Some(decl) = decl {
                let current = decl
                    .variants
                    .iter()
                    .position(|(v, _)| v == variant)
                    .unwrap_or(0);
                for (v, payload) in decl.variants.iter().take(current) {
                    let args = payload
                        .iter()
                        .map(|pty| default_value_for(pty, eval))
                        .collect();
                    out.push(Val::Enum(name.clone(), v.clone(), args));
                }
            }
        }
        (Ty::Option(inner), Val::Enum(_, variant, payload)) => {
            if variant == "Some" {
                out.push(Val::none());
                if let Some(item) = payload.first() {
                    for c in candidate_values(inner, item, eval) {
                        out.push(Val::some(c));
                    }
                }
            } else {
                out.push(Val::some(default_value(inner)));
            }
        }
        (Ty::Result(ok, err), Val::Enum(_, variant, payload)) => {
            if variant == "Ok" {
                if let Some(item) = payload.first() {
                    for c in candidate_values(ok, item, eval) {
                        out.push(Val::ok(c));
                    }
                }
                out.push(Val::err(default_value(err)));
            } else if let Some(item) = payload.first() {
                for c in candidate_values(err, item, eval) {
                    out.push(Val::err(c));
                }
                out.push(Val::ok(default_value(ok)));
            }
        }
        (Ty::Record(name), Val::Record(_, fields)) => {
            if let Some(decl) = eval.records.get(name).cloned() {
                for (field, field_ty) in &decl.fields {
                    if let Some(v) = fields.get(field) {
                        for c in candidate_values(field_ty, v, eval) {
                            let mut nf = fields.clone();
                            nf.insert(field.clone(), c);
                            out.push(Val::Record(name.clone(), nf));
                        }
                    }
                }
            }
        }
        (Ty::List(inner), Val::List(items)) => {
            if !items.is_empty() {
                out.push(Val::List(vec![]));
                for index in 0..items.len() {
                    for c in candidate_values(inner, &items[index], eval) {
                        let mut trial = items.clone();
                        trial[index] = c;
                        out.push(Val::List(trial));
                    }
                }
                for len in 1..items.len() {
                    out.push(Val::List(items[..len].to_vec()));
                }
            }
        }
        (Ty::Set(inner), Val::Set(set)) => {
            if !set.is_empty() {
                out.push(Val::Set(Vec::new()));
                for key in set {
                    let trial: Vec<Val> = set.iter().filter(|x| *x != key).cloned().collect();
                    if trial != *set {
                        out.push(Val::Set(trial.clone()));
                    }
                    for c in candidate_values(inner, key, eval) {
                        if !trial.contains(&c) {
                            let mut trial2 = trial.clone();
                            trial2.push(c);
                            out.push(Val::Set(trial2));
                        }
                    }
                }
            }
        }
        _ => {}
    }
    out
}

fn default_value_for(ty: &Ty, eval: &Eval) -> Val {
    match ty {
        Ty::Enum(name) => eval
            .enums
            .get(name)
            .and_then(|decl| decl.variants.first())
            .map(|(variant, payload)| {
                Val::Enum(
                    name.clone(),
                    variant.clone(),
                    payload.iter().map(|p| default_value_for(p, eval)).collect(),
                )
            })
            .unwrap_or_else(|| Val::Enum(name.clone(), "".into(), vec![])),
        Ty::Record(name) => eval
            .records
            .get(name)
            .map(|decl| {
                let fields = decl
                    .fields
                    .iter()
                    .map(|(field, fty)| (field.clone(), default_value_for(fty, eval)))
                    .collect();
                Val::Record(name.clone(), fields)
            })
            .unwrap_or_else(|| Val::Record(name.clone(), Map::new())),
        Ty::Option(_) => Val::none(),
        Ty::Result(ok, _) => Val::ok(default_value_for(ok, eval)),
        _ => default_value(ty),
    }
}

fn default_value(ty: &Ty) -> Val {
    match ty {
        Ty::View(inner) => default_value(inner),
        Ty::Bool => Val::Bool(false),
        Ty::Int(lo, _) => Val::Int(lo.clone().unwrap_or_else(|| N::from(0))),
        Ty::Text => Val::Text(String::new()),
        Ty::Bytes => Val::Bytes(Vec::new()),
        Ty::Option(_) => Val::none(),
        Ty::Result(ok, _) => Val::ok(default_value(ok)),
        Ty::Enum(name) => Val::Enum(name.clone(), "".into(), vec![]),
        Ty::Record(name) => Val::Record(name.clone(), Map::new()),
        Ty::List(_) | Ty::Slice(_) | Ty::Array(_) => Val::List(vec![]),
        Ty::Map(_, _) => Val::Map(OrderedMap::new()),
        Ty::Set(_) => Val::Set(Vec::new()),
        Ty::Task(_) | Ty::Channel(_) => Val::none(),
    }
}

fn shrink_input(
    module: &Module,
    step_limit: usize,
    f: &Fun,
    obligation: &str,
    original: Vec<Val>,
    probes: usize,
) -> (Vec<Val>, bool, usize) {
    let mut current = original;
    let mut current_metric = metric_of(module, f, &current);
    let mut used = 0usize;
    let mut changed = true;
    let mut budget_exhausted = false;
    while changed && used < probes {
        changed = false;
        for index in 0..current.len() {
            if used >= probes {
                budget_exhausted = true;
                break;
            }
            let ty = &f.args[index].1;
            let mut eval = Eval::new(module, step_limit);
            let mut candidates = candidate_values(ty, &current[index], &mut eval);
            candidates.sort_by_key(|candidate| {
                metric_of(module, f, &{
                    let mut trial = current.clone();
                    trial[index] = candidate.clone();
                    trial
                })
            });
            for candidate in candidates {
                if used >= probes {
                    budget_exhausted = true;
                    break;
                }
                let mut trial = current.clone();
                trial[index] = candidate;
                if metric_of(module, f, &trial) >= current_metric {
                    continue;
                }
                used += 1;
                match verify_input(module, step_limit, f, &trial, obligation) {
                    Ok(outcome) if outcome.verdict == "refuted" => {
                        current = trial;
                        current_metric = metric_of(module, f, &current);
                        changed = true;
                        break;
                    }
                    _ => {}
                }
            }
        }
    }
    (current, !budget_exhausted, used)
}

// ---------------------------------------------------------------------------
// Replay tokens and JSON helpers
// ---------------------------------------------------------------------------

fn base64url_encode(bytes: &[u8]) -> String {
    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
    let mut out = String::new();
    let mut i = 0;
    while i < bytes.len() {
        let b0 = bytes[i] as u32;
        let b1 = if i + 1 < bytes.len() {
            bytes[i + 1] as u32
        } else {
            0
        };
        let b2 = if i + 2 < bytes.len() {
            bytes[i + 2] as u32
        } else {
            0
        };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        let remaining = bytes.len() - i;
        out.push(ALPHABET[((triple >> 18) & 63) as usize] as char);
        out.push(ALPHABET[((triple >> 12) & 63) as usize] as char);
        if remaining > 1 {
            out.push(ALPHABET[((triple >> 6) & 63) as usize] as char);
        }
        if remaining > 2 {
            out.push(ALPHABET[(triple & 63) as usize] as char);
        }
        i += 3;
    }
    out
}

fn base64url_decode(text: &str) -> Result<Vec<u8>, String> {
    let mut values = Vec::new();
    for ch in text.chars() {
        let v = match ch {
            'A'..='Z' => ch as u8 - b'A',
            'a'..='z' => ch as u8 - b'a' + 26,
            '0'..='9' => ch as u8 - b'0' + 52,
            '-' => 62,
            '_' => 63,
            _ => return Err("invalid base64url character in replay token".into()),
        };
        values.push(v);
    }
    if values.len() % 4 == 1 {
        return Err("invalid base64url length in replay token".into());
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < values.len() {
        let remaining = values.len() - i;
        let v0 = values[i] as u32;
        let v1 = values.get(i + 1).copied().unwrap_or(0) as u32;
        let v2 = values.get(i + 2).copied().unwrap_or(0) as u32;
        let v3 = values.get(i + 3).copied().unwrap_or(0) as u32;
        let triple = (v0 << 18) | (v1 << 12) | (v2 << 6) | v3;
        out.push(((triple >> 16) & 0xff) as u8);
        if remaining > 2 {
            out.push(((triple >> 8) & 0xff) as u8);
        }
        if remaining > 3 {
            out.push((triple & 0xff) as u8);
        }
        i += 4;
    }
    Ok(out)
}

fn inputs_to_json(f: &Fun, values: &[Val]) -> Json {
    let mut map = Map::new();
    for ((name, ty), value) in f.args.iter().zip(values) {
        map.insert(name.clone(), typed_input_json(ty, value));
    }
    Json::Object(map)
}

fn outputs_to_json(outputs: &[(String, Val)]) -> Json {
    let mut map = Map::new();
    for (name, value) in outputs {
        map.insert(name.clone(), Json::String(val_to_text(value)));
    }
    Json::Object(map)
}

fn replay_payload(
    module: &Module,
    f: &Fun,
    obligation: &str,
    values: &[Val],
    seed: u64,
    trial: Option<usize>,
    shrunk_from: Option<&Json>,
) -> Json {
    let mut fields = Map::new();
    fields.insert("schema".into(), Json::String("axiom.replay.v1".into()));
    fields.insert("module".into(), Json::String("program".into()));
    fields.insert("symbol".into(), Json::String(f.name.clone()));
    fields.insert("obligation".into(), Json::String(obligation.into()));
    fields.insert("inputs".into(), inputs_to_json(f, values));
    let signature = f
        .args
        .iter()
        .map(|(name, ty)| {
            Json::object([
                ("name", Json::String(name.clone())),
                ("type", Json::String(registry::format_ty(ty))),
            ])
        })
        .collect();
    fields.insert("signature".into(), Json::Array(signature));
    fields.insert("seed".into(), Json::String(seed.to_string()));
    if let Some(trial) = trial {
        fields.insert("trial".into(), Json::String(trial.to_string()));
    }
    if let Some(shrunk) = shrunk_from {
        fields.insert("shrunk_from".into(), shrunk.clone());
    }
    let _ = module;
    Json::Object(fields)
}

fn encode_replay(payload: &Json) -> String {
    format!("axr1.{}", base64url_encode(payload.to_json().as_bytes()))
}

fn decode_replay(token: &str) -> Result<Json, String> {
    let Some(body) = token.strip_prefix("axr1.") else {
        return Err("replay token must start with axr1.".into());
    };
    let bytes = base64url_decode(body)?;
    let text = String::from_utf8(bytes).map_err(|_| "replay token is not UTF-8".to_string())?;
    let parsed = Json::parse(&text).map_err(|e| format!("invalid replay payload: {e}"))?;
    if parsed.to_json() != text {
        return Err("replay payload is not canonical JSON".into());
    }
    Ok(parsed)
}

fn find_fn<'a>(module: &'a Module, symbol: &str) -> Option<&'a Fun> {
    module.funs.iter().find(|f| f.name == symbol).or_else(|| {
        module
            .funs
            .iter()
            .find(|f| f.name.rsplit('$').next().unwrap_or(&f.name) == symbol)
    })
}

fn parse_inputs_from_json(module: &Module, f: &Fun, inputs: &Json) -> Result<Vec<Val>, String> {
    let Json::Object(map) = inputs else {
        return Err("inputs must be a JSON object".into());
    };
    if map.len() != f.args.len() {
        return Err(format!(
            "signature mismatch: {} expects {} input(s), got {}",
            f.name,
            f.args.len(),
            map.len()
        ));
    }
    let records = all_records_map(module);
    let mut values = Vec::with_capacity(f.args.len());
    for (name, ty) in &f.args {
        let value = map
            .get(name)
            .ok_or_else(|| format!("signature mismatch: missing input {name}"))?;
        values.push(json_to_typed_input(ty, value, Some(&records))?);
    }
    Ok(values)
}

// ---------------------------------------------------------------------------
// CLI implementation
// ---------------------------------------------------------------------------

struct TestOptions {
    path: String,
    seed: Option<u64>,
    trials: usize,
    shrink_probes: usize,
    replay: Option<String>,
    replay_inputs: Option<String>,
    format_json: bool,
    filter: Option<String>,
    stats: bool,
    changed: bool,
    list: bool,
    cache: Option<String>,
    no_cache: bool,
    refresh: bool,
    z3: Option<String>,
    limits: budget::Limits,
    step_limit: usize,
}

fn parse_test_options(args: &[String]) -> R<TestOptions> {
    let mut iter = args.iter();
    let _command = iter.next();
    let mut path: Option<String> = None;
    let mut opts = TestOptions {
        path: String::new(),
        seed: None,
        trials: 100,
        shrink_probes: 128,
        replay: None,
        replay_inputs: None,
        format_json: false,
        filter: None,
        stats: false,
        changed: false,
        list: false,
        cache: None,
        no_cache: false,
        refresh: false,
        z3: None,
        limits: budget::Limits::default(),
        step_limit: 1_000_000,
    };
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--seed" => {
                let value = iter.next().ok_or("--seed requires a value")?;
                opts.seed = Some(value.parse::<u64>().map_err(|_| "invalid --seed")?);
            }
            "--trials" => {
                let value = iter.next().ok_or("--trials requires a value")?;
                opts.trials = value.parse::<usize>().map_err(|_| "invalid --trials")?;
            }
            "--shrink-probes" => {
                let value = iter.next().ok_or("--shrink-probes requires a value")?;
                opts.shrink_probes = value
                    .parse::<usize>()
                    .map_err(|_| "invalid --shrink-probes")?;
            }
            "--changed" => opts.changed = true,
            "--list" => opts.list = true,
            "--cache" => {
                opts.cache = Some(iter.next().ok_or("--cache requires a directory")?.clone());
            }
            "--no-cache" => opts.no_cache = true,
            "--refresh" => opts.refresh = true,
            "--replay" => {
                opts.replay = Some(iter.next().ok_or("--replay requires a token")?.clone());
            }
            "--replay-inputs" => {
                opts.replay_inputs = Some(
                    iter.next()
                        .ok_or("--replay-inputs requires a JSON value")?
                        .clone(),
                );
            }
            "--filter" => {
                opts.filter = Some(iter.next().ok_or("--filter requires text")?.clone());
            }
            "--format=json" => opts.format_json = true,
            "--format=text" => opts.format_json = false,
            "--format" => {
                let value = iter.next().ok_or("--format requires a value")?;
                opts.format_json = match value.as_str() {
                    "json" => true,
                    "text" => false,
                    _ => return Err("unknown format; expected text or json".into()),
                };
            }
            "--stats" => opts.stats = true,
            "--z3" => opts.z3 = Some(iter.next().ok_or("--z3 requires a path")?.clone()),
            "--time-ms" | "--memory-mb" | "--candidates" | "--steps" | "--nodes" => {
                let value = iter
                    .next()
                    .ok_or_else(|| format!("{arg} requires a value"))?
                    .parse::<usize>()
                    .map_err(|_| format!("invalid value for {arg}"))?;
                match arg.as_str() {
                    "--time-ms" => opts.limits.millis = value as u64,
                    "--memory-mb" => {
                        if value == 0 || value > 65536 {
                            return Err("memory limit must be 1..65536 MiB".into());
                        }
                        opts.limits.memory_mb = value;
                    }
                    "--candidates" => opts.limits.candidates = value,
                    "--steps" => {
                        opts.limits.steps = value;
                        opts.step_limit = value;
                    }
                    _ => opts.limits.nodes = value,
                }
            }
            "--no-synth" => {}
            value if value.starts_with("--") => {
                return Err(format!("unknown option {value}").into());
            }
            value => {
                if path.is_some() {
                    return Err("unexpected positional argument".into());
                }
                path = Some(value.to_string());
            }
        }
    }
    opts.path = path.ok_or("test requires FILE")?;
    Ok(opts)
}

pub(super) fn main(args: Vec<String>) -> i32 {
    let format_json = args
        .iter()
        .any(|a| a == "--format=json" || (a == "--format" && false))
        || args
            .windows(2)
            .any(|w| w[0] == "--format" && w[1] == "json");
    let opts = match parse_test_options(&args) {
        Ok(opts) => opts,
        Err(error) => {
            if format_json {
                let document = outcome::document(
                    "rejected",
                    &[Diagnostic::new(Kind::TestInput, error.to_string())],
                    None,
                );
                write_stdout_json(&document);
            } else {
                eprintln!("error: {error}");
            }
            return 2;
        }
    };
    let _scope = budget::Scope::new(opts.limits.clone());
    match run_test_command(&opts) {
        Ok(code) => code,
        Err(error) => {
            if opts.format_json {
                let budget = opts.stats.then(|| budget::stats().json());
                let document = outcome::document("rejected", &[error.clone()], budget.as_deref());
                write_stdout_json(&document);
            } else {
                eprintln!("error: {error}");
            }
            exit_code_for_diagnostic(&error)
        }
    }
}

fn exit_code_for_diagnostic(error: &Diagnostic) -> i32 {
    match error.kind {
        Kind::TestInput | Kind::Type | Kind::Syntax | Kind::Lex | Kind::Module => 2,
        Kind::Refuted(_) => 1,
        Kind::Budget | Kind::Internal | Kind::Unknown | Kind::NotApplicable => 4,
        _ => 2,
    }
}

fn run_test_command(opts: &TestOptions) -> R<i32> {
    let loaded = modules::load_program(&opts.path, opts.limits.source_bytes)
        .map_err(|e| modules::annotate_root_error(e, &opts.path))?;
    let linked =
        modules::link_program(&loaded).map_err(|e| modules::annotate_program_error(e, &loaded))?;
    let module = linked.module;
    imp::typecheck_module(&module).map_err(|e| modules::annotate_diagnostic(e, &linked.modules))?;
    let seed = opts.seed.unwrap_or_else(|| {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos() as u64)
            .unwrap_or(0)
            ^ ((std::process::id() as u64) << 32)
    });
    if opts.replay.is_some() || opts.replay_inputs.is_some() {
        return run_replay(&loaded, &module, opts, seed);
    }
    let cache_config =
        axiom::cache::CacheConfig::resolve(opts.cache.as_deref(), opts.no_cache, opts.refresh);
    let baseline_dir = cache_config.enabled().then_some(cache_config.dir.as_path());
    let analysis = incremental::analyze(&module);
    let snapshot = modules::snapshot_sha256(&loaded);
    let plan = if opts.changed || opts.list {
        Some(incremental::plan_tests(
            &module,
            &analysis,
            &opts.path,
            baseline_dir,
            opts.changed,
            opts.list,
        ))
    } else {
        None
    };
    let code = if !module.tests.is_empty() {
        run_tests(&module, opts, seed, plan.as_ref())?
    } else {
        run_contracts(&loaded, &module, opts, seed, plan.as_ref())?
    };
    if !opts.list && code == 0 {
        incremental::record_test_baseline(baseline_dir, &opts.path, &analysis, &snapshot);
    }
    Ok(code)
}

fn selection_json(plan: &incremental::TestPlan) -> Json {
    Json::object([
        ("changed_only", Json::Bool(plan.changed_only)),
        (
            "baseline",
            plan.baseline
                .as_ref()
                .map(|value| Json::String(value.clone()))
                .unwrap_or(Json::Null),
        ),
        (
            "selected",
            Json::Array(
                plan.selected
                    .iter()
                    .map(|name| Json::String(name.clone()))
                    .collect(),
            ),
        ),
        (
            "skipped_unchanged",
            Json::Number(plan.skipped_unchanged.to_string()),
        ),
    ])
}

fn selection_text(plan: &incremental::TestPlan) -> String {
    format!(
        "selection: selected={} skipped_unchanged={}",
        plan.selected.len(),
        plan.skipped_unchanged
    )
}

fn run_tests(
    module: &Module,
    opts: &TestOptions,
    seed: u64,
    plan: Option<&incremental::TestPlan>,
) -> R<i32> {
    let _ = seed;
    let selection_empty = plan.is_some_and(|plan| plan.selected.is_empty());
    if opts.list || selection_empty {
        let names: Vec<String> = if opts.list {
            let mut names = if let Some(plan) = plan {
                plan.selected.clone()
            } else {
                module.tests.iter().map(|test| test.name.clone()).collect()
            };
            if let Some(filter) = &opts.filter {
                names.retain(|name| name.contains(filter));
            }
            names
        } else {
            Vec::new()
        };
        let status = if names.is_empty() {
            "no-changed-tests"
        } else {
            "listed"
        };
        let tests_json: Vec<Json> = names
            .iter()
            .map(|name| {
                Json::object([
                    ("name", Json::String(name.clone())),
                    ("status", Json::String("selected".into())),
                ])
            })
            .collect();
        let mut document_fields = Map::new();
        document_fields.insert("schema".into(), Json::String("axiom.test.v1".into()));
        document_fields.insert("status".into(), Json::String(status.into()));
        if opts.seed.is_some() {
            document_fields.insert("seed".into(), Json::String(seed.to_string()));
        }
        if let Some(plan) = plan
            && plan.report_selection
        {
            document_fields.insert("selection".into(), selection_json(plan));
        }
        document_fields.insert("tests".into(), Json::Array(tests_json));
        document_fields.insert(
            "budget".into(),
            Json::object([
                ("elapsed_ms", Json::String("0".into())),
                ("tests", Json::String("0".into())),
                ("assertions", Json::String("0".into())),
                ("steps", Json::String("0".into())),
            ]),
        );
        let document = Json::Object(document_fields);
        if opts.format_json {
            write_stdout_json(&document.to_json());
        } else {
            if names.is_empty() {
                println!("no-changed-tests");
            } else {
                for name in &names {
                    println!("test \"{name}\"");
                }
            }
            if let Some(plan) = plan
                && plan.report_selection
            {
                println!("{}", selection_text(plan));
            }
        }
        return Ok(0);
    }
    let mut tests_json = Vec::new();
    let mut text_lines = Vec::new();
    let mut worst_exit = 0;
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut total_steps = 0usize;
    let mut total_assertions = 0usize;
    for test in &module.tests {
        if let Some(plan) = plan
            && let Some(filter) = &plan.filter
            && !filter.contains(&test.name)
        {
            continue;
        }
        if let Some(filter) = &opts.filter
            && !test.name.contains(filter)
        {
            continue;
        }
        let mut eval = Eval::new(module, opts.step_limit);
        eval.json_mode = opts.format_json;
        let mut env = Map::new();
        let result = eval.eval_stmts(&test.body, &mut env);
        total_steps += eval.steps;
        total_assertions += eval.assertions;
        let mut provided = Map::new();
        for effect in &test.effects {
            let name = eval
                .used_providers
                .get(effect)
                .cloned()
                .unwrap_or_else(|| "real".into());
            provided.insert(effect.clone(), Json::String(name));
        }
        let observed = observed_json(&eval);
        match result {
            Ok(Control::Normal) | Ok(Control::Return(None)) => {
                passed += 1;
                let entry = Json::object([
                    ("name", Json::String(test.name.clone())),
                    ("status", Json::String("passed".into())),
                    ("assertions", Json::String(eval.assertions.to_string())),
                    ("provided", Json::Object(provided)),
                    ("observed", observed),
                    ("diagnostics", Json::Array(vec![])),
                ]);
                tests_json.push(entry);
                text_lines.push(format!(
                    "test \"{}\" ... ok ({} assertions)",
                    test.name, eval.assertions
                ));
            }
            Ok(Control::Return(Some(_))) => {
                failed += 1;
                worst_exit = worst_exit.max(3);
                let diagnostic =
                    Diagnostic::new(Kind::TestInput, "test body must not return a value")
                        .with_origin("", "");
                tests_json.push(Json::object([
                    ("name", Json::String(test.name.clone())),
                    ("status", Json::String("error".into())),
                    ("assertions", Json::String(eval.assertions.to_string())),
                    ("provided", Json::Object(provided)),
                    ("observed", observed),
                    (
                        "diagnostics",
                        Json::Array(vec![json_diagnostic(&diagnostic)]),
                    ),
                ]));
                text_lines.push(format!(
                    "test \"{}\" ... error: return value in test body",
                    test.name
                ));
            }
            Ok(Control::Break) | Ok(Control::Continue) => {
                failed += 1;
                worst_exit = worst_exit.max(2);
            }
            Err(fault) => {
                failed += 1;
                let (status, code, diagnostic) = fault_to_test_result(&fault, test, module);
                worst_exit = worst_exit.max(code);
                let _ = status;
                tests_json.push(Json::object([
                    ("name", Json::String(test.name.clone())),
                    ("status", Json::String("failed".into())),
                    ("assertions", Json::String(eval.assertions.to_string())),
                    ("provided", Json::Object(provided)),
                    ("observed", observed),
                    (
                        "diagnostics",
                        Json::Array(vec![json_diagnostic(&diagnostic)]),
                    ),
                ]));
                match &fault {
                    Fault::Assert(span, message) => {
                        text_lines.push(format!(
                            "test \"{}\" ... FAILED at {}:{}:{}: {}",
                            test.name, test.loc.file, span.start.line, span.start.column, message
                        ));
                    }
                    _ => {
                        text_lines.push(format!(
                            "test \"{}\" ... FAILED: {}",
                            test.name,
                            fault.message()
                        ));
                    }
                }
            }
        }
    }
    let status = if worst_exit == 0 { "passed" } else { "failed" };
    let elapsed = if opts.stats {
        Json::String(budget::stats().elapsed_ms.to_string())
    } else {
        Json::String("0".into())
    };
    let budget_json = Json::object([
        ("elapsed_ms", elapsed),
        ("tests", Json::String((passed + failed).to_string())),
        ("assertions", Json::String(total_assertions.to_string())),
        ("steps", Json::String(total_steps.to_string())),
    ]);
    let mut document_fields = Map::new();
    document_fields.insert("schema".into(), Json::String("axiom.test.v1".into()));
    document_fields.insert("status".into(), Json::String(status.into()));
    if opts.seed.is_some() {
        document_fields.insert("seed".into(), Json::String(seed.to_string()));
    }
    if let Some(plan) = plan
        && plan.report_selection
    {
        document_fields.insert("selection".into(), selection_json(plan));
    }
    document_fields.insert("tests".into(), Json::Array(tests_json));
    document_fields.insert("budget".into(), budget_json);
    let document = Json::Object(document_fields);
    if opts.format_json {
        write_stdout_json(&document.to_json());
    } else {
        for line in text_lines {
            println!("{line}");
        }
        if let Some(plan) = plan
            && plan.report_selection
        {
            println!("{}", selection_text(plan));
        }
        if failed > 0 {
            println!("{passed} passed, {failed} failed");
        } else {
            println!("{passed} passed");
        }
        if opts.stats {
            eprintln!(
                "stats: tests={} assertions={} steps={} elapsed_ms={}",
                passed + failed,
                total_assertions,
                total_steps,
                budget::stats().elapsed_ms
            );
        }
    }
    Ok(worst_exit)
}

fn json_diagnostic(diagnostic: &Diagnostic) -> Json {
    Json::parse(&diagnostic.json()).unwrap_or(Json::Null)
}

fn fault_to_test_result(
    fault: &Fault,
    test: &TestDecl,
    _module: &Module,
) -> (&'static str, i32, Diagnostic) {
    match fault {
        Fault::Assert(span, message) => {
            let mut d = Diagnostic::new(
                Kind::Refuted(Box::new(outcome::Counterexample {
                    obligation: outcome::Obligation::Assertion,
                    inputs: Map::new(),
                    outputs: vec![],
                })),
                format!("test assertion failed: {message}"),
            );
            d = d.with_span(*span);
            d = d.with_symbol(test.name.clone());
            if !test.loc.file.is_empty() {
                d = d.with_origin(test.loc.file.clone(), test.loc.module.clone());
            }
            ("failed", 1, d)
        }
        Fault::Test(message) => {
            let mut d = Diagnostic::new(
                Kind::Refuted(Box::new(outcome::Counterexample {
                    obligation: outcome::Obligation::Assertion,
                    inputs: Map::new(),
                    outputs: vec![],
                })),
                message.clone(),
            );
            d = d.with_symbol(test.name.clone());
            if !test.loc.file.is_empty() {
                d = d.with_origin(test.loc.file.clone(), test.loc.module.clone());
            }
            ("failed", 1, d)
        }
        Fault::Precondition(message) => {
            let d =
                Diagnostic::new(Kind::InvalidInput, message.clone()).with_symbol(test.name.clone());
            ("failed", 3, d)
        }
        Fault::Io(message) => {
            let d = Diagnostic::new(Kind::Internal, message.clone()).with_symbol(test.name.clone());
            ("failed", 4, d)
        }
        Fault::Budget(message) => {
            let d = Diagnostic::new(Kind::Budget, message.clone()).with_symbol(test.name.clone());
            ("failed", 4, d)
        }
        Fault::Internal(message) => {
            let d = Diagnostic::new(Kind::Internal, message.clone()).with_symbol(test.name.clone());
            ("failed", 4, d)
        }
    }
}

fn observed_json(eval: &Eval) -> Json {
    let mut console = String::new();
    let mut files = Map::new();
    let mut writes = Vec::new();
    let mut host_calls = Vec::new();
    let mut host_remaining = 0usize;
    let mut clock_now: Option<String> = None;
    let mut clock_sleeps = Vec::new();
    let mut random_draws = Vec::new();
    let mut scheduler_events = Vec::new();
    let mut network_attempts = Vec::new();
    let mut network_remaining = 0usize;
    let mut network_idempotent_hits = 0i64;
    for provider in &eval.providers {
        match provider {
            Provider::Console { output, .. } => console = output.clone(),
            Provider::MemFs {
                files: fs,
                writes: w,
                ..
            } => {
                for (k, v) in fs {
                    files.insert(k.clone(), Json::String(v.clone()));
                }
                writes = w.iter().map(|path| Json::String(path.clone())).collect();
            }
            Provider::Clock { now, sleeps } => {
                clock_now = Some(now.to_string());
                clock_sleeps = sleeps.iter().map(|v| Json::String(v.to_string())).collect();
            }
            Provider::Random { draws, .. } => {
                random_draws = draws.iter().map(|v| Json::String(v.to_string())).collect();
            }
            Provider::Scheduler { state } => {
                scheduler_events = state.log.iter().map(|v| Json::String(v.clone())).collect();
            }
            Provider::Network { state } => {
                network_attempts = state
                    .attempts
                    .iter()
                    .map(|v| Json::String(v.clone()))
                    .collect();
                network_remaining = state.script.len();
                network_idempotent_hits = state.idempotent_hits;
            }
            Provider::Host { calls, responses } => {
                host_remaining = responses.len();
                for call in calls {
                    let mut fields = Map::new();
                    fields.insert("op".into(), Json::String(call.op.clone()));
                    fields.insert(
                        "args".into(),
                        Json::Array(call.args.iter().map(|a| Json::String(a.clone())).collect()),
                    );
                    fields.insert("outcome".into(), Json::String(call.outcome.clone()));
                    host_calls.push(Json::Object(fields));
                }
            }
        }
    }
    if !eval.real_console.is_empty() {
        console = format!("{}{}", eval.real_console, console);
    }
    Json::object([
        ("console", Json::String(console)),
        ("files", Json::Object(files)),
        ("host_calls", Json::Array(host_calls)),
        ("host_remaining", Json::String(host_remaining.to_string())),
        ("writes", Json::Array(writes)),
        (
            "clock_now",
            clock_now.map(Json::String).unwrap_or(Json::Null),
        ),
        ("clock_sleeps", Json::Array(clock_sleeps)),
        ("random_draws", Json::Array(random_draws)),
        ("scheduler_events", Json::Array(scheduler_events)),
        ("network_attempts", Json::Array(network_attempts)),
        (
            "network_remaining",
            Json::String(network_remaining.to_string()),
        ),
        (
            "network_idempotent_hits",
            Json::String(network_idempotent_hits.to_string()),
        ),
    ])
}

fn input_report_json(f: &Fun, values: &[Val]) -> Json {
    inputs_to_json(f, values)
}

fn run_replay(
    loaded: &modules::LoadedProgram,
    module: &Module,
    opts: &TestOptions,
    seed: u64,
) -> R<i32> {
    let (symbol, obligation, values, replay_token) = if let Some(input_json) = &opts.replay_inputs {
        let parsed = Json::parse(input_json).map_err(|e| {
            Diagnostic::new(
                Kind::TestInput,
                format!("invalid --replay-inputs JSON: {e}"),
            )
        })?;
        let Json::Object(map) = parsed else {
            return Err(Diagnostic::new(
                Kind::TestInput,
                "--replay-inputs must be a JSON object",
            ));
        };
        let symbol = map
            .get("symbol")
            .and_then(|v| v.as_str().ok())
            .map(str::to_string)
            .or_else(|| {
                if module.funs.len() == 1 {
                    Some(module.funs[0].name.clone())
                } else {
                    None
                }
            })
            .ok_or_else(|| Diagnostic::new(Kind::TestInput, "--replay-inputs requires symbol"))?;
        let f = find_fn(module, &symbol).ok_or_else(|| {
            Diagnostic::new(
                Kind::TestInput,
                format!("unknown symbol {symbol} in --replay-inputs (AX5201)"),
            )
        })?;
        let obligation = map
            .get("obligation")
            .and_then(|v| v.as_str().ok())
            .map(str::to_string)
            .unwrap_or_else(|| "Postcondition".into());
        let inputs_json = map.get("inputs").cloned().unwrap_or_else(|| {
            let mut inner = Map::new();
            for (k, v) in &map {
                if !matches!(k.as_str(), "symbol" | "obligation" | "module") {
                    inner.insert(k.clone(), v.clone());
                }
            }
            Json::Object(inner)
        });
        let values = parse_inputs_from_json(module, f, &inputs_json)
            .map_err(|e| Diagnostic::new(Kind::TestInput, format!("{e} (AX5201)")))?;
        (f.name.clone(), obligation, values, None)
    } else {
        let token = opts.replay.as_ref().expect("replay token");
        let payload = decode_replay(token)
            .map_err(|e| Diagnostic::new(Kind::TestInput, format!("{e} (AX5201)")))?;
        let Json::Object(map) = payload else {
            return Err(Diagnostic::new(
                Kind::TestInput,
                "replay payload must be a JSON object (AX5201)",
            ));
        };
        let schema = map
            .get("schema")
            .and_then(|v| v.as_str().ok())
            .unwrap_or("");
        if schema != "axiom.replay.v1" {
            return Err(Diagnostic::new(
                Kind::TestInput,
                format!("unknown replay schema {schema} (AX5201)"),
            ));
        }
        let symbol = map
            .get("symbol")
            .and_then(|v| v.as_str().ok())
            .ok_or_else(|| {
                Diagnostic::new(Kind::TestInput, "replay token missing symbol (AX5201)")
            })?;
        let f = find_fn(module, symbol).ok_or_else(|| {
            Diagnostic::new(
                Kind::TestInput,
                format!("unknown symbol {symbol} in replay token (AX5201)"),
            )
        })?;
        let obligation = map
            .get("obligation")
            .and_then(|v| v.as_str().ok())
            .unwrap_or("Postcondition")
            .to_string();
        if let Some(signature) = map.get("signature") {
            let Json::Array(items) = signature else {
                return Err(Diagnostic::new(
                    Kind::TestInput,
                    "replay token signature must be an array (AX5201)",
                ));
            };
            if items.len() != f.args.len() {
                return Err(Diagnostic::new(
                    Kind::TestInput,
                    format!("signature mismatch for {} (AX5201)", f.name),
                ));
            }
            for (item, (name, ty)) in items.iter().zip(&f.args) {
                let Json::Object(entry) = item else {
                    return Err(Diagnostic::new(
                        Kind::TestInput,
                        "malformed replay signature entry (AX5201)",
                    ));
                };
                let token_name = entry.get("name").and_then(|v| v.as_str().ok());
                let token_ty = entry.get("type").and_then(|v| v.as_str().ok());
                if token_name != Some(name.as_str())
                    || token_ty != Some(registry::format_ty(ty).as_str())
                {
                    return Err(Diagnostic::new(
                        Kind::TestInput,
                        format!(
                            "signature mismatch for {}: expected {} {} (AX5201)",
                            f.name,
                            name,
                            registry::format_ty(ty)
                        ),
                    ));
                }
            }
        }
        let inputs = map.get("inputs").ok_or_else(|| {
            Diagnostic::new(Kind::TestInput, "replay token missing inputs (AX5201)")
        })?;
        let values = parse_inputs_from_json(module, f, inputs)
            .map_err(|e| Diagnostic::new(Kind::TestInput, format!("{e} (AX5201)")))?;
        (f.name.clone(), obligation, values, Some(token.clone()))
    };
    let f = find_fn(module, &symbol).ok_or_else(|| {
        Diagnostic::new(Kind::TestInput, format!("unknown symbol {symbol} (AX5201)"))
    })?;
    let lenient_obligation = obligation.clone();
    let result = match verify_input(module, opts.limits.steps, f, &values, &obligation) {
        Ok(outcome) => outcome,
        Err(fault) => {
            let diagnostic = fault_to_contract_diagnostic(&fault, f);
            output_contract_results(
                loaded,
                opts,
                seed,
                vec![],
                Some(diagnostic),
                &["Postcondition"],
                f,
                &values,
                &lenient_obligation,
            )?;
            return Ok(exit_code_for_fault(&fault));
        }
    };
    let mut diagnostic_error = None;
    let mut invalid_exit = 2;
    if result.verdict == "invalid" {
        let detail = result.error.clone().unwrap_or_else(|| "invalid".into());
        if detail.contains("requires") {
            invalid_exit = 3;
            diagnostic_error = Some(Diagnostic::new(
                Kind::InvalidInput,
                format!("precondition violated for {}: {detail}", f.name),
            ));
        } else {
            diagnostic_error = Some(Diagnostic::new(
                Kind::TestInput,
                format!("invalid replay input for {}: {} (AX5201)", f.name, detail),
            ));
        }
    }
    // SMT consistency check when a solver is configured and available.
    if diagnostic_error.is_none() {
        if let Some(z3) = resolve_z3(opts.z3.as_deref()) {
            if let Some(error) = smt_consistency_check(
                module,
                f,
                &values,
                &obligation,
                &result,
                &z3,
                opts.limits.steps,
            ) {
                diagnostic_error = Some(error);
            }
        }
    }
    if let Some(error) = diagnostic_error {
        if matches!(error.kind, Kind::Internal) {
            return Err(error);
        }
        let mut code = exit_code_for_diagnostic(&error);
        if invalid_exit == 3 && code == 2 {
            code = 3;
        }
        output_contract_results(
            loaded,
            opts,
            seed,
            vec![],
            Some(error),
            &[result.verdict],
            f,
            &values,
            &obligation,
        )?;
        return Ok(if code == 0 { 2 } else { code });
    }
    let exit = match result.verdict {
        "held" => 0,
        "refuted" => 1,
        "invalid" => 2,
        _ => 4,
    };
    let token = replay_token.or_else(|| {
        Some(encode_replay(&replay_payload(
            module,
            f,
            &obligation,
            &values,
            seed,
            None,
            None,
        )))
    });
    output_contract_results_full(
        loaded,
        opts,
        seed,
        vec![],
        result,
        f,
        &values,
        &obligation,
        token,
        "replay",
        true,
        None,
    )?;
    Ok(exit)
}

fn exit_code_for_fault(fault: &Fault) -> i32 {
    match fault {
        Fault::Assert(_, _) | Fault::Test(_) => 1,
        Fault::Precondition(_) => 3,
        Fault::Io(_) | Fault::Budget(_) | Fault::Internal(_) => 4,
    }
}

fn fault_to_contract_diagnostic(fault: &Fault, f: &Fun) -> Diagnostic {
    match fault {
        Fault::Precondition(message) => {
            Diagnostic::new(Kind::InvalidInput, message.clone()).with_symbol(f.name.clone())
        }
        Fault::Budget(message) => {
            Diagnostic::new(Kind::Budget, message.clone()).with_symbol(f.name.clone())
        }
        Fault::Internal(message) | Fault::Io(message) => {
            Diagnostic::new(Kind::Internal, message.clone()).with_symbol(f.name.clone())
        }
        Fault::Assert(_, message) | Fault::Test(message) => Diagnostic::new(
            Kind::Refuted(Box::new(outcome::Counterexample {
                obligation: outcome::Obligation::Postcondition,
                inputs: Map::new(),
                outputs: vec![],
            })),
            message.clone(),
        )
        .with_symbol(f.name.clone()),
    }
}

#[allow(clippy::too_many_arguments)]
fn output_contract_results(
    loaded: &modules::LoadedProgram,
    opts: &TestOptions,
    seed: u64,
    mut results: Vec<Json>,
    error: Option<Diagnostic>,
    verdicts: &[&str],
    f: &Fun,
    values: &[Val],
    obligation: &str,
) -> R<()> {
    if let Some(error) = error {
        let verdict = verdicts.first().copied().unwrap_or("error");
        let result_verdict = if verdict == "invalid" && !error.message.contains("precondition") {
            "invalid"
        } else if verdict == "invalid" {
            "invalid"
        } else {
            "error"
        };
        let mut fields = Map::new();
        fields.insert("symbol".into(), Json::String(f.name.clone()));
        fields.insert("obligation".into(), Json::String(obligation.to_string()));
        fields.insert("input".into(), input_report_json(f, values));
        fields.insert("outputs".into(), Json::Object(Map::new()));
        fields.insert("verdict".into(), Json::String(result_verdict.into()));
        fields.insert("confirmed".into(), Json::Bool(false));
        fields.insert("source".into(), Json::String("replay".into()));
        fields.insert("error".into(), Json::String(error.to_string()));
        results.push(Json::Object(fields));
        let budget_json = Json::object([
            (
                "elapsed_ms",
                Json::String(if opts.stats {
                    budget::stats().elapsed_ms.to_string()
                } else {
                    "0".into()
                }),
            ),
            ("trials", Json::String("0".into())),
            ("shrink_probes", Json::String("0".into())),
            ("steps", Json::String(budget::stats().steps.to_string())),
        ]);
        let document = Json::object([
            ("schema", Json::String("axiom.test-inputs.v1".into())),
            ("status", Json::String("invalid".into())),
            ("seed", Json::String(seed.to_string())),
            ("results", Json::Array(results)),
            ("budget", budget_json),
        ]);
        let _ = loaded;
        if opts.format_json {
            write_stdout_json(&document.to_json());
        } else {
            eprintln!("error: {error}");
        }
        return Ok(());
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn output_contract_results_full(
    loaded: &modules::LoadedProgram,
    opts: &TestOptions,
    seed: u64,
    mut results: Vec<Json>,
    outcome: CheckOutcome,
    f: &Fun,
    values: &[Val],
    obligation: &str,
    replay_token: Option<String>,
    source: &str,
    shrink_enabled: bool,
    shrunk_from: Option<&Json>,
) -> R<i32> {
    let _ = shrink_enabled;
    let mut fields = Map::new();
    fields.insert("symbol".into(), Json::String(f.name.clone()));
    fields.insert("obligation".into(), Json::String(obligation.to_string()));
    fields.insert("input".into(), input_report_json(f, values));
    fields.insert("outputs".into(), outputs_to_json(&outcome.outputs));
    fields.insert("verdict".into(), Json::String(outcome.verdict.to_string()));
    fields.insert(
        "confirmed".into(),
        Json::Bool(outcome.verdict == "refuted" && outcome.error.is_none()),
    );
    fields.insert("source".into(), Json::String(source.to_string()));
    if let Some(token) = replay_token {
        fields.insert("replay".into(), Json::String(token));
    }
    if let Some(shrunk) = shrunk_from {
        fields.insert("shrunk_from".into(), shrunk.clone());
    }
    if let Some(error) = &outcome.error {
        fields.insert("error".into(), Json::String(error.clone()));
    }
    results.push(Json::Object(fields));
    let status = match outcome.verdict {
        "refuted" => "failed",
        "invalid" | "error" => "invalid",
        _ => "passed",
    };
    write_contract_document(
        loaded,
        opts,
        seed,
        status,
        results,
        &[outcome.verdict],
        0,
        0,
        0,
    );
    Ok(match outcome.verdict {
        "held" => 0,
        "refuted" => 1,
        "invalid" => 2,
        _ => 4,
    })
}

fn write_contract_document(
    _loaded: &modules::LoadedProgram,
    opts: &TestOptions,
    seed: u64,
    status: &str,
    results: Vec<Json>,
    _verdicts: &[&str],
    trials: usize,
    shrink_probes: usize,
    total_steps: usize,
) {
    let _ = (trials, shrink_probes, total_steps);
    let document = Json::object([
        ("schema", Json::String("axiom.test-inputs.v1".into())),
        ("status", Json::String(status.into())),
        ("seed", Json::String(seed.to_string())),
        ("results", Json::Array(results)),
        (
            "budget",
            Json::object([
                (
                    "elapsed_ms",
                    Json::String(if opts.stats {
                        budget::stats().elapsed_ms.to_string()
                    } else {
                        "0".into()
                    }),
                ),
                ("trials", Json::String(trials.to_string())),
                ("shrink_probes", Json::String(shrink_probes.to_string())),
                ("steps", Json::String(budget::stats().steps.to_string())),
            ]),
        ),
    ]);
    if opts.format_json {
        write_stdout_json(&document.to_json());
    } else {
        println!("seed: {seed}");
        if let Json::Array(items) = document_as_results(&document) {
            for item in items {
                println!("{}", item.to_json());
            }
        }
    }
}

fn document_as_results(document: &Json) -> Json {
    let Json::Object(map) = document else {
        return Json::Array(vec![]);
    };
    map.get("results").cloned().unwrap_or(Json::Array(vec![]))
}

fn resolve_z3(cli: Option<&str>) -> Option<String> {
    if let Some(path) = cli {
        return Some(path.to_string());
    }
    if let Ok(path) = std::env::var("AXIOM_Z3")
        && !path.is_empty()
    {
        return Some(path);
    }
    let local = std::path::Path::new(".tools/bin/z3.exe");
    if local.exists() {
        return Some(local.to_string_lossy().into_owned());
    }
    None
}

fn verify_no_cache(module: Module, z3: &str) -> Result<imp::VerifiedModule, Vec<Diagnostic>> {
    let mut cache = axiom::cache::CacheSession::new(
        axiom::cache::CacheConfig {
            mode: axiom::cache::CacheMode::Disabled,
            dir: std::path::PathBuf::new(),
        },
        false,
    );
    imp::verify_module(module, Some(z3), false, false, &mut cache, None)
}

fn smt_consistency_check(
    module: &Module,
    f: &Fun,
    _values: &[Val],
    obligation: &str,
    result: &CheckOutcome,
    z3: &str,
    step_limit: usize,
) -> Option<Diagnostic> {
    // Only run SMT consistency for pure contract files without tests.
    if !module.tests.is_empty() {
        return None;
    }
    let smt = verify_no_cache(module.clone(), z3);
    match smt {
        Ok(_) => {
            if result.verdict == "refuted" {
                Some(Diagnostic::new(
                    Kind::Internal,
                    format!(
                        "SMT proved {} {} but semantic evaluator refuted input (AX5000)",
                        f.name, obligation
                    ),
                ))
            } else {
                None
            }
        }
        Err(errors) => {
            let error = errors.first()?;
            match &error.kind {
                Kind::Refuted(counterexample) => {
                    // Compare verdicts on the concrete integer/bool witness reported by SMT.
                    if error.symbol() != Some(f.name.as_str()) {
                        return None;
                    }
                    let mut values = Vec::with_capacity(f.args.len());
                    for (name, ty) in &f.args {
                        let Some(n) = counterexample.inputs.get(name) else {
                            return None;
                        };
                        match ty {
                            Ty::Int(..) => values.push(Val::Int(n.clone())),
                            Ty::Bool => values.push(Val::Bool(n != &N::from(0))),
                            _ => return None,
                        }
                    }
                    match verify_input(module, step_limit, f, &values, obligation) {
                        Ok(outcome) if outcome.verdict == "held" => Some(Diagnostic::new(
                            Kind::Internal,
                            format!(
                                "SMT counterexample for {} {} holds in semantic evaluator (AX5000)",
                                f.name, obligation
                            ),
                        )),
                        Ok(_) | Err(_) => None,
                    }
                }
                _ => None,
            }
        }
    }
}

fn smt_module_consistency(module: &Module, z3: &str, step_limit: usize) -> Option<Diagnostic> {
    if !module.tests.is_empty() {
        return None;
    }
    match verify_no_cache(module.clone(), z3) {
        Ok(_) => None,
        Err(errors) => {
            let error = errors.first()?;
            let Kind::Refuted(counterexample) = &error.kind else {
                return None;
            };
            let symbol = error.symbol()?;
            let f = find_fn(module, symbol)?;
            let mut values = Vec::with_capacity(f.args.len());
            for (name, ty) in &f.args {
                let n = counterexample.inputs.get(name)?;
                match ty {
                    Ty::Int(..) => values.push(Val::Int(n.clone())),
                    Ty::Bool => values.push(Val::Bool(n != &N::from(0))),
                    _ => return None,
                }
            }
            match verify_input(module, step_limit, f, &values, "Postcondition") {
                Ok(outcome) if outcome.verdict == "held" => {
                    let mut d = Diagnostic::new(
                        Kind::Internal,
                        format!(
                            "SMT counterexample for {} Postcondition holds in semantic evaluator (AX5000)",
                            f.name
                        ),
                    )
                    .with_symbol(f.name.clone());
                    d = d.with_obligation(counterexample.obligation.clone());
                    Some(d)
                }
                _ => None,
            }
        }
    }
}

fn run_contracts(
    loaded: &modules::LoadedProgram,
    module: &Module,
    opts: &TestOptions,
    seed: u64,
    plan: Option<&incremental::TestPlan>,
) -> R<i32> {
    let mut results = Vec::new();
    let mut worst_exit = 0i32;
    let mut total_steps = 0usize;
    let mut total_trials = 0usize;
    let mut total_probes = 0usize;
    let all_funs: Vec<Fun> = module
        .funs
        .iter()
        .filter(|f| !f.name.contains("$const$"))
        .cloned()
        .collect();
    if all_funs.is_empty() {
        return Err(Diagnostic::new(
            Kind::TestInput,
            "no functions or tests to run",
        ));
    }
    let mut funs = all_funs;
    if let Some(plan) = plan
        && let Some(filter) = &plan.filter
    {
        funs.retain(|f| filter.contains(&f.name));
    }
    if let Some(filter) = &opts.filter {
        funs.retain(|f| f.name.contains(filter));
    }
    let selection_empty = plan.is_some_and(|plan| plan.selected.is_empty());
    if opts.list || selection_empty {
        let names: Vec<String> = if opts.list {
            funs.iter().map(|f| f.name.clone()).collect()
        } else {
            Vec::new()
        };
        let status = if names.is_empty() {
            "no-changed-tests"
        } else {
            "listed"
        };
        let mut document_fields = Map::new();
        document_fields.insert("schema".into(), Json::String("axiom.test-inputs.v1".into()));
        document_fields.insert("status".into(), Json::String(status.into()));
        document_fields.insert("seed".into(), Json::String(seed.to_string()));
        if let Some(plan) = plan
            && plan.report_selection
        {
            document_fields.insert("selection".into(), selection_json(plan));
        }
        document_fields.insert("results".into(), Json::Array(vec![]));
        document_fields.insert(
            "budget".into(),
            Json::object([
                ("elapsed_ms", Json::String("0".into())),
                ("trials", Json::String("0".into())),
                ("shrink_probes", Json::String("0".into())),
                ("steps", Json::String("0".into())),
            ]),
        );
        let document = Json::Object(document_fields);
        if opts.format_json {
            write_stdout_json(&document.to_json());
        } else {
            if names.is_empty() {
                println!("no-changed-tests");
            } else {
                for name in &names {
                    println!("{name}");
                }
            }
            if let Some(plan) = plan
                && plan.report_selection
            {
                println!("{}", selection_text(plan));
            }
        }
        return Ok(0);
    }
    for f in &funs {
        let mut generator = InputGen::new(seed ^ hash_name(&f.name));
        let max_trials = opts.trials;
        let mut accepted = 0usize;
        let mut attempts = 0usize;
        let mut candidates: Vec<Vec<Val>> = Vec::new();
        // Boundary candidates are always included even with --trials 0.
        if let Some(boundary) = boundary_input(f, module) {
            candidates.push(boundary);
        }
        // Generated trials.
        let mut eval = Eval::new(module, opts.limits.steps);
        while accepted < max_trials && attempts < max_trials.saturating_mul(20).max(1) {
            attempts += 1;
            let mut values = Vec::with_capacity(f.args.len());
            let mut ok = true;
            for (_, ty) in &f.args {
                match generator.gen_value(ty, &mut eval, module) {
                    Ok(v) => values.push(v),
                    Err(_) => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                continue;
            }
            let env = input_env(f, &values);
            let mut valid = true;
            for ((_, ty), value) in f.args.iter().zip(&values) {
                match check_invariants(&mut eval, ty, value, None) {
                    Ok(true) => {}
                    _ => {
                        valid = false;
                        break;
                    }
                }
            }
            if valid {
                match eval.eval_expr(&f.p, &env) {
                    Ok(Val::Bool(true)) => {}
                    _ => valid = false,
                }
            }
            if !valid {
                continue;
            }
            accepted += 1;
            candidates.push(values);
        }
        for values in candidates {
            total_trials += 1;
            total_steps += 1;
            let result = match verify_input(module, opts.limits.steps, f, &values, "Postcondition")
            {
                Ok(outcome) => outcome,
                Err(fault) => {
                    let d = fault_to_contract_diagnostic(&fault, f);
                    results.push(json_error_result(f, &values, &d));
                    worst_exit = worst_exit.max(exit_code_for_fault(&fault).max(4));
                    continue;
                }
            };
            if result.verdict == "invalid" {
                // Generated candidates must satisfy domain/requires; skip.
                continue;
            }
            if result.verdict == "refuted" {
                let original_json = input_report_json(f, &values);
                let (shrunk, minimal, probes_used) = if opts.shrink_probes > 0 {
                    shrink_input(
                        module,
                        opts.limits.steps,
                        f,
                        "Postcondition",
                        values.clone(),
                        opts.shrink_probes,
                    )
                } else {
                    (values.clone(), false, 0)
                };
                total_probes += probes_used;
                let outcome2 =
                    match verify_input(module, opts.limits.steps, f, &shrunk, "Postcondition") {
                        Ok(o) => o,
                        Err(fault) => {
                            let d = fault_to_contract_diagnostic(&fault, f);
                            results.push(json_error_result(f, &shrunk, &d));
                            worst_exit = worst_exit.max(4);
                            continue;
                        }
                    };
                let token_payload = replay_payload(
                    module,
                    f,
                    "Postcondition",
                    &shrunk,
                    seed,
                    Some(total_trials),
                    Some(&original_json),
                );
                let token = encode_replay(&token_payload);
                let mut fields = Map::new();
                fields.insert("symbol".into(), Json::String(f.name.clone()));
                fields.insert("obligation".into(), Json::String("Postcondition".into()));
                fields.insert("input".into(), input_report_json(f, &shrunk));
                fields.insert("outputs".into(), outputs_to_json(&outcome2.outputs));
                fields.insert("verdict".into(), Json::String("refuted".into()));
                fields.insert("confirmed".into(), Json::Bool(true));
                fields.insert("minimal".into(), Json::Bool(minimal));
                fields.insert("shrunk_from".into(), original_json);
                fields.insert("replay".into(), Json::String(token));
                fields.insert("source".into(), Json::String("generated".into()));
                results.push(Json::Object(fields));
                worst_exit = worst_exit.max(1);
                break;
            } else {
                let mut fields = Map::new();
                fields.insert("symbol".into(), Json::String(f.name.clone()));
                fields.insert("obligation".into(), Json::String("Postcondition".into()));
                fields.insert("input".into(), input_report_json(f, &values));
                fields.insert("outputs".into(), outputs_to_json(&result.outputs));
                fields.insert("verdict".into(), Json::String("held".into()));
                fields.insert("confirmed".into(), Json::Bool(false));
                fields.insert("source".into(), Json::String("generated".into()));
                results.push(Json::Object(fields));
            }
        }
    }
    if let Some(z3) = resolve_z3(opts.z3.as_deref())
        && let Some(error) = smt_module_consistency(module, &z3, opts.limits.steps)
    {
        return Err(error);
    }
    let status = if worst_exit == 0 { "passed" } else { "failed" };
    let elapsed = if opts.stats {
        Json::String(budget::stats().elapsed_ms.to_string())
    } else {
        Json::String("0".into())
    };
    let mut document_fields = Map::new();
    document_fields.insert("schema".into(), Json::String("axiom.test-inputs.v1".into()));
    document_fields.insert("status".into(), Json::String(status.into()));
    document_fields.insert("seed".into(), Json::String(seed.to_string()));
    if let Some(plan) = plan
        && plan.report_selection
    {
        document_fields.insert("selection".into(), selection_json(plan));
    }
    document_fields.insert("results".into(), Json::Array(results.clone()));
    document_fields.insert(
        "budget".into(),
        Json::object([
            ("elapsed_ms", elapsed),
            ("trials", Json::String(total_trials.to_string())),
            ("shrink_probes", Json::String(total_probes.to_string())),
            ("steps", Json::String(total_steps.to_string())),
        ]),
    );
    let document = Json::Object(document_fields);
    if opts.format_json {
        write_stdout_json(&document.to_json());
    } else {
        println!("seed: {seed}");
        let held = results
            .iter()
            .filter(|r| matches!(json_field(r, "verdict"), Some(Json::String(v)) if v == "held"))
            .count();
        let refuted = results
            .iter()
            .filter(|r| matches!(json_field(r, "verdict"), Some(Json::String(v)) if v == "refuted"))
            .count();
        println!("{held} held, {refuted} refuted");
        if let Some(plan) = plan
            && plan.report_selection
        {
            println!("{}", selection_text(plan));
        }
        if opts.stats {
            eprintln!(
                "stats: results={} steps={} elapsed_ms={}",
                results.len(),
                total_steps,
                budget::stats().elapsed_ms
            );
        }
    }
    let _ = loaded;
    let _ = total_steps;
    Ok(worst_exit)
}

fn json_field<'a>(value: &'a Json, name: &str) -> Option<&'a Json> {
    match value {
        Json::Object(map) => map.get(name),
        _ => None,
    }
}

fn json_error_result(f: &Fun, values: &[Val], diagnostic: &Diagnostic) -> Json {
    let mut fields = Map::new();
    fields.insert("symbol".into(), Json::String(f.name.clone()));
    fields.insert("obligation".into(), Json::String("Postcondition".into()));
    fields.insert("input".into(), input_report_json(f, values));
    fields.insert("outputs".into(), Json::Object(Map::new()));
    fields.insert("verdict".into(), Json::String("error".into()));
    fields.insert("confirmed".into(), Json::Bool(false));
    fields.insert("source".into(), Json::String("generated".into()));
    fields.insert("error".into(), Json::String(diagnostic.to_string()));
    Json::Object(fields)
}

fn hash_name(name: &str) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    for b in name.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn boundary_input(f: &Fun, module: &Module) -> Option<Vec<Val>> {
    let mut eval = Eval::new(module, 100_000);
    let mut values = Vec::new();
    for (_, ty) in &f.args {
        let value = boundary_value(ty, &mut eval)?;
        values.push(value);
    }
    Some(values)
}

fn boundary_value(ty: &Ty, eval: &mut Eval) -> Option<Val> {
    match ty {
        Ty::View(inner) => boundary_value(inner, eval),
        Ty::Bool => Some(Val::Bool(false)),
        Ty::Int(lo, hi) => {
            if let Some(l) = lo {
                Some(Val::Int(l.clone()))
            } else if let Some(h) = hi {
                Some(Val::Int(h.clone()))
            } else {
                Some(Val::Int(N::from(0)))
            }
        }
        Ty::Text => Some(Val::Text(String::new())),
        Ty::Bytes => Some(Val::Bytes(Vec::new())),
        Ty::Option(_) => Some(Val::none()),
        Ty::Result(ok, err) => Some(Val::ok(
            boundary_value(ok, eval).or_else(|| boundary_value(err, eval))?,
        )),
        Ty::Enum(name) => {
            let decl = eval.enums.get(name)?.clone();
            let (variant, payload) = decl.variants.first()?;
            let mut values = Vec::new();
            for p in payload {
                values.push(boundary_value(p, eval)?);
            }
            Some(Val::Enum(name.clone(), variant.clone(), values))
        }
        Ty::Record(name) => {
            let decl = eval.records.get(name)?.clone();
            let mut fields = Map::new();
            for (field, fty) in &decl.fields {
                fields.insert(field.clone(), boundary_value(fty, eval)?);
            }
            Some(Val::Record(name.clone(), fields))
        }
        Ty::List(_) => Some(Val::List(vec![])),
        Ty::Slice(_) => Some(Val::Slice(vec![])),
        Ty::Array(_) => Some(Val::Array(Rc::new(RefCell::new(vec![])))),
        Ty::Map(_, _) => Some(Val::Map(OrderedMap::new())),
        Ty::Set(_) => Some(Val::Set(Vec::new())),
        Ty::Task(_) | Ty::Channel(_) => None,
    }
}
