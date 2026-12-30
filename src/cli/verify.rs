use super::artifact::{ARTIFACT_MARKER, sha256_hex, write_meta};
use super::options::Options;
use super::write_stdout_json;
use crate::R;
use crate::budget;
use crate::imp;
use crate::modules;
use crate::outcome;
use crate::proofs::ProofSet;

pub(super) fn run(options: Options) -> R<()> {
    // Symbolic execution of large event-driven modules is deeply recursive on
    // Windows' default main-thread stack; run it on a dedicated stack.
    let handle = std::thread::Builder::new()
        .name("axiom-verify".into())
        .stack_size(16 * 1024 * 1024)
        .spawn(move || run_inner(options))
        .map_err(|e| format!("cannot start verification thread: {e}"))?;
    match handle.join() {
        Ok(result) => result,
        Err(_) => Err("verification worker panicked".into()),
    }
}

fn run_inner(mut options: Options) -> R<()> {
    use std::io::BufRead;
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
    let _cache = options.cache_config();
    let _scope = budget::Scope::new(options.limits);
    let result = || -> R<(Vec<String>, Option<String>)> {
        let loaded = modules::load_program(&options.path, source_limit)
            .map_err(|error| modules::annotate_root_error(error, &options.path))?;
        let linked = modules::link_program(&loaded)
            .map_err(|error| modules::annotate_program_error(error, &loaded))?;
        let metas = linked.modules;
        let (verified_module, lines, proven) =
            imp::verify_module(linked.module, options.z3.as_deref())
                .map_err(|error| modules::annotate_diagnostic(error, &metas))?;
        let marker = if let Some(path) = &options.emit_verified {
            let mut bodies = String::new();
            for f in &verified_module.funs {
                let body = f.body.as_ref().ok_or("internal: missing verified body")?;
                bodies.push_str(&format!("{}\t{}\n", f.name, body));
            }
            let proofs = ProofSet::new(modules::snapshot_sha256(&loaded), proven);
            let artifact = modules::encode_artifact(&loaded, &bodies, &proofs);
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
