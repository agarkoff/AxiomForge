//! `axiom cache stats|prune [--max-mb N]|clear` (V5 observability and cleanup).
use crate::outcome::{Diagnostic, Kind, json_string};
use axiom::cache::{CacheConfig, clear_cache, inventory, prune_cache};

const DEFAULT_MAX_MB: u64 = 64;

struct Request {
    command: String,
    dir: std::path::PathBuf,
    max_mb: Option<u64>,
    json: bool,
}

fn parse(args: &[String]) -> Result<Request, (i32, String)> {
    let usage = "usage: axiom cache stats|prune [--max-mb N]|clear [--cache DIR] [--format=json]";
    let mut iter = args.iter().skip(1);
    let command = iter
        .next()
        .filter(|cmd| matches!(cmd.as_str(), "stats" | "prune" | "clear"))
        .ok_or_else(|| (2, usage.to_string()))?
        .to_string();
    let mut cache_dir: Option<String> = None;
    let mut max_mb = None;
    let mut json = false;
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--cache" => {
                cache_dir = Some(iter.next().ok_or_else(|| (2, usage.to_string()))?.clone());
            }
            "--max-mb" => {
                let value = iter
                    .next()
                    .ok_or_else(|| (2, usage.to_string()))?
                    .parse::<u64>()
                    .map_err(|_| (2, "invalid --max-mb value".to_string()))?;
                max_mb = Some(value);
            }
            "--format=json" => json = true,
            "--format=text" => json = false,
            "--format" => {
                json = match iter.next().map(String::as_str) {
                    Some("json") => true,
                    Some("text") => false,
                    _ => return Err((2, usage.to_string())),
                };
            }
            other => return Err((2, format!("unknown cache option `{other}`"))),
        }
    }
    if max_mb.is_some() && command != "prune" {
        return Err((
            2,
            "--max-mb is only valid for `axiom cache prune`".to_string(),
        ));
    }
    let dir = CacheConfig::resolve(cache_dir.as_deref(), false, false).dir;
    Ok(Request {
        command,
        dir,
        max_mb,
        json,
    })
}

pub(super) fn main(args: Vec<String>) -> i32 {
    let request = match parse(&args) {
        Ok(request) => request,
        Err((code, message)) => {
            if crate::cli::args_format_json(&args) {
                let document = crate::outcome::document(
                    "rejected",
                    &[Diagnostic::new(Kind::InvalidInput, message)],
                    None,
                );
                crate::cli::write_stdout_json(&document);
            } else {
                eprintln!("error: {message}");
            }
            return code;
        }
    };
    let dir_text = request.dir.to_string_lossy().into_owned();
    match request.command.as_str() {
        "stats" => {
            let inv = inventory(&request.dir);
            if request.json {
                let document = format!(
                    "{{\"schema\":\"axiom.cache.v1\",\"command\":\"stats\",\"dir\":{},\"entries\":{},\"invalid_entries\":{},\"baselines\":{},\"metadata\":{},\"temp_files\":{},\"bytes\":{}}}",
                    json_string(&dir_text),
                    inv.entries,
                    inv.invalid_entries,
                    inv.baselines,
                    inv.metadata,
                    inv.temp_files,
                    inv.bytes
                );
                crate::cli::write_stdout_json(&document);
            } else {
                println!("dir: {dir_text}");
                println!("entries: {}", inv.entries);
                println!("invalid_entries: {}", inv.invalid_entries);
                println!("baselines: {}", inv.baselines);
                println!("metadata: {}", inv.metadata);
                println!("temp_files: {}", inv.temp_files);
                println!("bytes: {}", inv.bytes);
            }
        }
        "prune" => {
            let limit_mb = request.max_mb.unwrap_or(DEFAULT_MAX_MB);
            let max_bytes = limit_mb.saturating_mul(1024 * 1024);
            let mutation = prune_cache(&request.dir, max_bytes);
            if request.json {
                let document = format!(
                    "{{\"schema\":\"axiom.cache.v1\",\"command\":\"prune\",\"dir\":{},\"max_bytes\":{},\"removed\":{},\"freed_bytes\":{},\"remaining_files\":{},\"remaining_bytes\":{}}}",
                    json_string(&dir_text),
                    max_bytes,
                    mutation.removed,
                    mutation.freed_bytes,
                    mutation.remaining_files,
                    mutation.remaining_bytes
                );
                crate::cli::write_stdout_json(&document);
            } else {
                println!("pruned: {}", mutation.removed);
                println!("freed_bytes: {}", mutation.freed_bytes);
                println!("remaining_files: {}", mutation.remaining_files);
                println!("remaining_bytes: {}", mutation.remaining_bytes);
            }
        }
        "clear" => {
            let mutation = clear_cache(&request.dir);
            if request.json {
                let document = format!(
                    "{{\"schema\":\"axiom.cache.v1\",\"command\":\"clear\",\"dir\":{},\"removed\":{},\"freed_bytes\":{}}}",
                    json_string(&dir_text),
                    mutation.removed,
                    mutation.freed_bytes
                );
                crate::cli::write_stdout_json(&document);
            } else {
                println!("cleared: {}", mutation.removed);
                println!("freed_bytes: {}", mutation.freed_bytes);
            }
        }
        _ => unreachable!("operation validated in parse"),
    }
    0
}
