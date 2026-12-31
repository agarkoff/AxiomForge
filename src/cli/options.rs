use crate::R;
use crate::budget;
use crate::outcome::Diagnostic;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum OutputFormat {
    Text,
    Json,
}

impl OutputFormat {
    pub(super) fn is_json(self) -> bool {
        matches!(self, Self::Json)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Command {
    Check,
    Compile,
}

#[derive(Clone)]
pub(super) struct Options {
    pub(super) command: Command,
    pub(super) path: String,
    pub(super) z3: Option<String>,
    pub(super) out: Option<String>,
    pub(super) emit_verified: Option<String>,
    pub(super) meta: Option<String>,
    pub(super) limits: budget::Limits,
    pub(super) stats: bool,
    pub(super) all_errors: bool,
    pub(super) release: bool,
    pub(super) format: OutputFormat,
    pub(super) cache: Option<String>,
    pub(super) no_cache: bool,
    pub(super) refresh: bool,
    pub(super) strict_proofs: bool,
    pub(super) verify_cache: bool,
    pub(super) changed: bool,
    pub(super) targets: Vec<String>,
}

impl Options {
    pub(super) fn parse(args: &[String]) -> R<Self> {
        let usage = "axiom check|compile FILE [SYM...] [--z3 PATH] [--out PATH] [--release] [--strict-proofs] [--time-ms N] [--memory-mb N] [--candidates N] [--steps N] [--nodes N] [--stats] [--format=text|json] [--all-errors] [--changed] [--cache DIR] [--no-cache] [--refresh] [--verify-cache]";
        let mut a = args.iter();
        let command = match a.next().ok_or(usage)?.as_str() {
            "check" => Command::Check,
            "compile" => Command::Compile,
            _ => return Err(usage.into()),
        };
        let mut o = Self {
            command,
            path: a.next().ok_or(usage)?.clone(),
            z3: None,
            out: None,
            emit_verified: None,
            meta: None,
            limits: budget::Limits::default(),
            stats: false,
            all_errors: false,
            release: false,
            format: OutputFormat::Text,
            cache: None,
            no_cache: false,
            refresh: false,
            strict_proofs: false,
            verify_cache: false,
            changed: false,
            targets: Vec::new(),
        };
        while let Some(k) = a.next() {
            match k.as_str() {
                "--no-synth" => {}
                "--stats" => o.stats = true,
                "--all-errors" => o.all_errors = true,
                "--release" | "--elide-checks" => o.release = true,
                "--cache" => o.cache = Some(a.next().ok_or(usage)?.clone()),
                "--no-cache" => o.no_cache = true,
                "--refresh" => o.refresh = true,
                "--strict-proofs" => o.strict_proofs = true,
                "--verify-cache" => o.verify_cache = true,
                "--changed" => o.changed = true,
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
                                return Err(Diagnostic::from("memory limit must be 1..65536 MiB"));
                            }
                            o.limits.memory_mb = n
                        }
                        "--candidates" => o.limits.candidates = n,
                        "--steps" => o.limits.steps = n,
                        _ => o.limits.nodes = n,
                    }
                }
                target if !target.starts_with("--") => o.targets.push(target.to_string()),
                _ => return Err(usage.into()),
            }
        }
        if o.command == Command::Compile && !o.targets.is_empty() {
            return Err("symbol targets are only supported for check".into());
        }
        if o.command == Command::Compile && o.out.is_none() {
            return Err("compile requires --out PATH".into());
        }
        Ok(o)
    }

    pub(super) fn cache_config(&self) -> axiom::cache::CacheConfig {
        axiom::cache::CacheConfig::resolve(self.cache.as_deref(), self.no_cache, self.refresh)
    }
}
