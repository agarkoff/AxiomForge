use super::artifact::{ARTIFACT_MARKER, sha256_hex, write_meta};
use super::options::{Command, Options};
use super::write_stdout_json;
use crate::R;
use crate::budget;
use crate::imp;
use crate::modules;
use crate::outcome::{self, Diagnostic, Kind};
use crate::proofs::ProofSet;

fn run_normal(options: &Options) -> R<(Vec<String>, Option<String>)> {
    let source_limit = options.limits.source_bytes;
    let loaded = modules::load_program(&options.path, source_limit)
        .map_err(|error| modules::annotate_root_error(error, &options.path))?;
    let linked = modules::link_program(&loaded)
        .map_err(|error| modules::annotate_program_error(error, &loaded))?;
    let metas = linked.modules;
    let (verified_module, lines, proven) = imp::verify_module(
        linked.module,
        options.z3.as_deref(),
        false,
        options.strict_proofs,
    )
    .map_err(|mut errors| {
        let error = errors.remove(0);
        modules::annotate_diagnostic(error, &metas)
    })?;
    let marker = if let Some(path) = &options.emit_verified {
        let mut bodies = String::new();
        for f in &verified_module.funs {
            let body = f.body.as_ref().ok_or("internal: missing verified body")?;
            bodies.push_str(&format!("{}\t{}\n", f.name, body));
        }
        let artifact_program = modules::sanitize_for_artifact(&loaded);
        let proofs = ProofSet::new(modules::snapshot_sha256(&artifact_program), proven);
        let artifact = modules::encode_artifact(&artifact_program, &bodies, &proofs);
        std::fs::write(path, &artifact).map_err(|e| e.to_string())?;
        Some(format!("{ARTIFACT_MARKER}{}", sha256_hex(&artifact)))
    } else {
        None
    };
    Ok((lines, marker))
}

fn run_all_errors(options: &Options) -> Result<(Vec<String>, Option<String>), Vec<Diagnostic>> {
    let loaded = modules::load_program_all(&options.path, options.limits.source_bytes);
    let mut errors = loaded.errors;
    let mut file_order: Vec<String> = loaded
        .program
        .modules
        .iter()
        .map(|module| module.path.clone())
        .collect();
    let mut result = None;
    if !loaded.structural_failed {
        let (linked, link_errors) = modules::link_program_all(&loaded.program);
        errors.extend(link_errors);
        if let Some(linked) = linked {
            let metas = linked.modules;
            for error in &metas {
                if !file_order.contains(&error.file) {
                    file_order.push(error.file.clone());
                }
            }
            let type_errors = imp::typecheck_module_errors(&linked.module)
                .into_iter()
                .map(|error| modules::annotate_diagnostic(error, &metas))
                .collect::<Vec<_>>();
            errors.extend(type_errors);
            if errors.is_empty() {
                match imp::verify_module(
                    linked.module,
                    options.z3.as_deref(),
                    true,
                    options.strict_proofs,
                ) {
                    Ok((verified_module, lines, proven)) => {
                        let marker = match &options.emit_verified {
                            Some(path) => {
                                let mut bodies = String::new();
                                for f in &verified_module.funs {
                                    let Some(body) = f.body.as_ref() else {
                                        errors.push(Diagnostic::new(
                                            Kind::Internal,
                                            "internal: missing verified body",
                                        ));
                                        return Err(sort_diagnostics(errors, &file_order));
                                    };
                                    bodies.push_str(&format!("{}\t{}\n", f.name, body));
                                }
                                let artifact_program =
                                    modules::sanitize_for_artifact(&loaded.program);
                                let proofs = ProofSet::new(
                                    modules::snapshot_sha256(&artifact_program),
                                    proven,
                                );
                                let artifact =
                                    modules::encode_artifact(&artifact_program, &bodies, &proofs);
                                match std::fs::write(path, &artifact) {
                                    Ok(()) => {
                                        Some(format!("{ARTIFACT_MARKER}{}", sha256_hex(&artifact)))
                                    }
                                    Err(error) => {
                                        errors.push(Diagnostic::new(
                                            Kind::Internal,
                                            format!("cannot write verified artifact: {error}"),
                                        ));
                                        return Err(sort_diagnostics(errors, &file_order));
                                    }
                                }
                            }
                            None => None,
                        };
                        result = Some((lines, marker));
                    }
                    Err(smt_errors) => {
                        errors.extend(
                            smt_errors
                                .into_iter()
                                .map(|error| modules::annotate_diagnostic(error, &metas)),
                        );
                    }
                }
            }
        }
    }
    if !errors.is_empty() {
        return Err(sort_diagnostics(errors, &file_order));
    }
    result.ok_or_else(|| {
        vec![Diagnostic::new(
            Kind::Internal,
            "verification produced no result",
        )]
    })
}

fn sort_diagnostics(mut diagnostics: Vec<Diagnostic>, file_order: &[String]) -> Vec<Diagnostic> {
    let positions = |diagnostic: &Diagnostic| -> (usize, usize) {
        let file_index = diagnostic
            .file()
            .and_then(|file| file_order.iter().position(|item| item == file))
            .unwrap_or(file_order.len());
        let byte = diagnostic
            .span()
            .map(|span| span.start.byte)
            .unwrap_or(usize::MAX);
        (file_index, byte)
    };
    diagnostics.sort_by_key(positions);
    diagnostics
}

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
    let _cache = options.cache_config();
    let _scope = budget::Scope::new(options.limits.clone());
    let result = if options.all_errors {
        run_all_errors(&options)
    } else {
        run_normal(&options).map_err(|error| vec![error])
    };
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
                if options.emit_verified.is_none() || options.command == Command::Check {
                    let document = outcome::document("ok", &[], budget_json.as_deref());
                    write_stdout_json(&document);
                }
                return Ok(());
            }
            Err(errors) => {
                let document = outcome::document("rejected", &errors, budget_json.as_deref());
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
    if options.all_errors {
        match result {
            Ok((lines, marker)) => {
                for line in lines {
                    println!("{line}")
                }
                if let Some(marker) = marker {
                    println!("{marker}")
                }
                Ok(())
            }
            Err(errors) => {
                for error in errors {
                    eprintln!("error: {error}");
                }
                std::process::exit(1);
            }
        }
    } else {
        let (lines, marker) = match result {
            Ok(value) => value,
            Err(mut errors) => return Err(errors.remove(0)),
        };
        for line in lines {
            println!("{line}")
        }
        if let Some(marker) = marker {
            println!("{marker}")
        }
        Ok(())
    }
}
