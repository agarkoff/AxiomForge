use super::locate_parent_error;
use super::options::Options;
use crate::R;
use crate::incremental;
use crate::modules;
use crate::outcome::{Diagnostic, Kind};
use crate::worker;

pub(super) fn run(args: &[String], options: &Options) -> R<()> {
    validate_targets(options)?;
    if options.format.is_json() {
        return run_json_parent(args, options);
    }
    if options.all_errors {
        return run_text_all(args, options);
    }
    worker::supervise(args, &options.limits)
}

fn validate_targets(options: &Options) -> R<()> {
    if options.targets.is_empty() {
        return Ok(());
    }
    // Let the worker report load/link diagnostics with the usual annotations;
    // only resolve targets on a successfully linked program.
    let Ok(loaded) = modules::load_program(&options.path, options.limits.source_bytes) else {
        return Ok(());
    };
    let Ok(linked) = modules::link_program(&loaded) else {
        return Ok(());
    };
    let mut known: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for rec in &linked.module.records {
        known.insert(rec.name.clone());
    }
    for fun in &linked.module.funs {
        known.insert(fun.name.clone());
    }
    for proc in &linked.module.procs {
        known.insert(proc.name.clone());
    }
    for decl in &linked.module.enums {
        known.insert(decl.name.clone());
    }
    for target in &options.targets {
        if incremental::resolve_target(&loaded, &linked, &known, target).is_none() {
            let diagnostic =
                Diagnostic::new(Kind::UnknownSymbol, format!("unknown symbol `{target}`"));
            return Err(locate_parent_error(diagnostic, options));
        }
    }
    Ok(())
}

fn run_text_all(args: &[String], options: &Options) -> R<()> {
    let captured = worker::supervise_capture(args, &options.limits)
        .map_err(|e| locate_parent_error(e, options))?;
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
            std::process::exit(captured.code.unwrap_or(1));
        }
        return Ok(());
    }
    if !captured.success {
        if captured.stderr.is_empty() {
            return Err(crate::outcome::Diagnostic::new(
                crate::outcome::Kind::Internal,
                format!(
                    "verification worker failed ({}); no result accepted; memory cap {} MiB",
                    captured.status, options.limits.memory_mb
                ),
            ));
        }
        std::process::exit(captured.code.unwrap_or(1));
    }
    Ok(())
}

fn run_json_parent(args: &[String], options: &Options) -> R<()> {
    let captured = worker::supervise_capture(args, &options.limits)
        .map_err(|e| locate_parent_error(e, options))?;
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
            std::process::exit(captured.code.unwrap_or(1));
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
    Err(Diagnostic::new(
        Kind::Internal,
        "verification worker produced no JSON document",
    ))
}
