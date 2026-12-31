use super::artifact::{ARTIFACT_MARKER, cache_report as make_cache_report, sha256_hex, write_meta};
use super::options::{Command, Options};
use super::write_stdout_json;
use crate::R;
use crate::budget;
use crate::imp;
use crate::incremental;
use crate::modules;
use crate::outcome::{self, Diagnostic, Kind};
use crate::proofs::ProofSet;

fn run_normal(
    options: &Options,
    cache: &mut axiom::cache::CacheSession,
    selection_report: &mut Option<outcome::SelectionReport>,
) -> R<(Vec<String>, Option<String>)> {
    let source_limit = options.limits.source_bytes;
    let cache_config = options.cache_config();
    let loaded = modules::load_program(&options.path, source_limit)
        .map_err(|error| modules::annotate_root_error(error, &options.path))?;
    let linked = modules::link_program(&loaded)
        .map_err(|error| modules::annotate_program_error(error, &loaded))?;
    let metas = linked.modules.clone();
    let snapshot = modules::snapshot_sha256(&loaded);
    let analysis = incremental::analyze(&linked.module);
    let baseline_dir = cache_config.enabled().then_some(cache_config.dir.as_path());
    let plan = incremental::plan(&incremental::PlanInput {
        loaded: &loaded,
        linked: &linked,
        analysis: &analysis,
        root_path: &options.path,
        cache_dir: baseline_dir,
        targets: &options.targets,
        changed: options.changed,
    })?;
    let is_compile = options.command == Command::Compile || options.emit_verified.is_some();
    if options.changed || !options.targets.is_empty() {
        *selection_report = Some(outcome::SelectionReport {
            changed_only: plan.changed_only,
            baseline: plan.baseline_before.clone(),
            selected: plan.selected_order.clone(),
            reused: Vec::new(),
            warning: plan.warning.clone(),
        });
    }
    let filter = if is_compile {
        None
    } else {
        plan.filter.clone()
    };
    let verified = imp::verify_module(
        linked.module,
        options.z3.as_deref(),
        false,
        options.strict_proofs,
        cache,
        filter.as_ref(),
    )
    .map_err(|mut errors| {
        let error = errors.remove(0);
        modules::annotate_diagnostic(error, &metas)
    })?;
    let imp::VerifiedModule {
        module: verified_module,
        lines,
        proven,
        reused,
    } = verified;
    if let Some(report) = selection_report.as_mut() {
        report.reused = reused;
    }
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
    let baseline_plan = if is_compile {
        incremental::full_plan(&analysis)
    } else {
        plan
    };
    incremental::record_baseline(
        baseline_dir,
        &options.path,
        &analysis,
        &snapshot,
        &baseline_plan,
    );
    Ok((lines, marker))
}

fn run_all_errors(
    options: &Options,
    cache: &mut axiom::cache::CacheSession,
    selection_report: &mut Option<outcome::SelectionReport>,
) -> Result<(Vec<String>, Option<String>), Vec<Diagnostic>> {
    let cache_config = options.cache_config();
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
            let metas = linked.modules.clone();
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
                let snapshot = modules::snapshot_sha256(&loaded.program);
                let analysis = incremental::analyze(&linked.module);
                let baseline_dir = cache_config.enabled().then_some(cache_config.dir.as_path());
                let plan = match incremental::plan(&incremental::PlanInput {
                    loaded: &loaded.program,
                    linked: &linked,
                    analysis: &analysis,
                    root_path: &options.path,
                    cache_dir: baseline_dir,
                    targets: &options.targets,
                    changed: options.changed,
                }) {
                    Ok(plan) => plan,
                    Err(error) => {
                        errors.push(modules::annotate_diagnostic(error, &metas));
                        return Err(sort_diagnostics(errors, &file_order));
                    }
                };
                let is_compile =
                    options.command == Command::Compile || options.emit_verified.is_some();
                if options.changed || !options.targets.is_empty() {
                    *selection_report = Some(outcome::SelectionReport {
                        changed_only: plan.changed_only,
                        baseline: plan.baseline_before.clone(),
                        selected: plan.selected_order.clone(),
                        reused: Vec::new(),
                        warning: plan.warning.clone(),
                    });
                }
                let filter = if is_compile {
                    None
                } else {
                    plan.filter.clone()
                };
                match imp::verify_module(
                    linked.module,
                    options.z3.as_deref(),
                    true,
                    options.strict_proofs,
                    cache,
                    filter.as_ref(),
                ) {
                    Ok(verified) => {
                        let imp::VerifiedModule {
                            module: verified_module,
                            lines,
                            proven,
                            reused,
                        } = verified;
                        if let Some(report) = selection_report.as_mut() {
                            report.reused = reused;
                        }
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
                        let baseline_plan = if is_compile {
                            incremental::full_plan(&analysis)
                        } else {
                            plan
                        };
                        incremental::record_baseline(
                            baseline_dir,
                            &options.path,
                            &analysis,
                            &snapshot,
                            &baseline_plan,
                        );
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
    let cache_config = options.cache_config();
    let mut cache = axiom::cache::CacheSession::new(cache_config, options.verify_cache);
    let _scope = budget::Scope::new(options.limits.clone());
    let mut selection_report: Option<outcome::SelectionReport> = None;
    let result = if options.all_errors {
        run_all_errors(&options, &mut cache, &mut selection_report)
    } else {
        run_normal(&options, &mut cache, &mut selection_report).map_err(|error| vec![error])
    };
    let cache_report = make_cache_report(cache.enabled(), cache.counters());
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
                    write_meta(meta, marker.as_deref(), &stats, &cache_report)?;
                }
                if options.emit_verified.is_none() || options.command == Command::Check {
                    let extras = outcome::ReportExtras {
                        cache: options.stats.then_some(&cache_report),
                        selection: selection_report.as_ref(),
                        elision: None,
                    };
                    let document =
                        outcome::document_with("ok", &[], budget_json.as_deref(), &extras);
                    write_stdout_json(&document);
                }
                return Ok(());
            }
            Err(errors) => {
                let code = errors.first().map(Diagnostic::exit_code).unwrap_or(1);
                let extras = outcome::ReportExtras {
                    cache: options.stats.then_some(&cache_report),
                    selection: selection_report.as_ref(),
                    elision: None,
                };
                let document =
                    outcome::document_with("rejected", &errors, budget_json.as_deref(), &extras);
                write_stdout_json(&document);
                std::process::exit(code);
            }
        }
    }
    if options.stats {
        let s = budget::stats();
        eprintln!(
            "stats: candidates={} steps={} nodes={} calls={} elapsed_ms={}",
            s.candidates, s.steps, s.nodes, s.calls, s.elapsed_ms
        );
        eprintln!(
            "cache: enabled={} hits={} misses={} writes={} reused_refuted={} verified_hits={}",
            cache_report.enabled,
            cache_report.hits,
            cache_report.misses,
            cache_report.writes,
            cache_report.reused_refuted,
            cache_report.verified_hits
        );
    }
    if let Some(warning) = selection_report
        .as_ref()
        .and_then(|report| report.warning.as_deref())
    {
        eprintln!("warning: {warning}");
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
