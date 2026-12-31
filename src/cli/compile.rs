use super::artifact::{ARTIFACT_MARKER, read_meta, sha256_hex};
use super::options::Options;
use super::{locate_parent_error, write_stdout_json};
use crate::R;
use crate::budget;
use crate::codegen;
use crate::modules;
use crate::outcome::{self, Diagnostic, Kind};
use crate::proofs::{ElisionMode, ElisionStats, ProofSet};
use crate::worker;

pub(super) fn run(args: &[String], options: &Options) -> R<()> {
    let stamp = format!(
        "{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    );
    let artifact = std::env::temp_dir().join(format!("axiom-verified-{stamp}.txt"));
    let meta_path = options
        .format
        .is_json()
        .then(|| std::env::temp_dir().join(format!("axiom-meta-{stamp}.txt")));
    let mut worker_args = args.to_vec();
    worker_args.push("--emit-verified".into());
    worker_args.push(artifact.to_string_lossy().into_owned());
    if let Some(meta) = &meta_path {
        worker_args.push("--meta".into());
        worker_args.push(meta.to_string_lossy().into_owned());
    }
    let captured = match worker::supervise_capture(&worker_args, &options.limits) {
        Ok(captured) => captured,
        Err(e) => {
            let _ = std::fs::remove_file(&artifact);
            if let Some(meta) = &meta_path {
                let _ = std::fs::remove_file(meta);
            }
            return Err(if options.format.is_json() {
                locate_parent_error(e, options)
            } else {
                e
            });
        }
    };
    use std::io::Write as _;
    std::io::stderr()
        .write_all(&captured.stderr)
        .map_err(|e| e.to_string())?;
    if !captured.success {
        let _ = std::fs::remove_file(&artifact);
        if let Some(meta) = &meta_path {
            let _ = std::fs::remove_file(meta);
        }
        if options.format.is_json() && !captured.stdout.is_empty() {
            std::io::stdout()
                .write_all(&captured.stdout)
                .map_err(|e| e.to_string())?;
            std::io::stdout().flush().map_err(|e| e.to_string())?;
            std::process::exit(captured.code.unwrap_or(1));
        }
        if options.all_errors && !options.format.is_json() && !captured.stderr.is_empty() {
            std::process::exit(1);
        }
        let message = format!(
            "verification worker failed ({}); no result accepted; memory cap {} MiB",
            captured.status, options.limits.memory_mb
        );
        return Err(if options.format.is_json() {
            Diagnostic::new(Kind::Internal, message)
        } else {
            message.into()
        });
    }
    let mut expected_hash = None;
    let mut meta_stats = None;
    let mut meta_cache = None;
    if let Some(meta_path) = &meta_path {
        let (marker, stats, cache) = match read_meta(&meta_path.to_string_lossy()) {
            Ok(value) => value,
            Err(error) => {
                let _ = std::fs::remove_file(&artifact);
                let _ = std::fs::remove_file(meta_path);
                return Err(error);
            }
        };
        expected_hash = Some(marker);
        meta_stats = Some(stats);
        meta_cache = Some(cache);
    } else {
        let stdout = String::from_utf8_lossy(&captured.stdout);
        for line in stdout.lines() {
            if let Some(hash) = line.strip_prefix(ARTIFACT_MARKER) {
                if expected_hash.replace(hash.trim().to_string()).is_some() {
                    let _ = std::fs::remove_file(&artifact);
                    return Err("duplicate artifact hash marker from worker".into());
                }
            } else {
                println!("{line}");
            }
        }
    }
    let expected_hash = match expected_hash {
        Some(hash) => hash,
        None => {
            let _ = std::fs::remove_file(&artifact);
            if let Some(meta) = &meta_path {
                let _ = std::fs::remove_file(meta);
            }
            return Err("worker did not report verified artifact hash".into());
        }
    };
    let artifact_bytes = match std::fs::read(&artifact) {
        Ok(bytes) => bytes,
        Err(e) => {
            let _ = std::fs::remove_file(&artifact);
            if let Some(meta) = &meta_path {
                let _ = std::fs::remove_file(meta);
            }
            return Err(e.to_string().into());
        }
    };
    let _ = std::fs::remove_file(&artifact);
    if let Some(meta) = &meta_path {
        let _ = std::fs::remove_file(meta);
    }
    if sha256_hex(&artifact_bytes) != expected_hash {
        return Err("verified artifact hash mismatch; refusing to compile".into());
    }
    let (program, bodies, proofs) = modules::decode_artifact(&artifact_bytes)?;
    let elision = compile_from_artifact(options, &program, &bodies, &proofs)?;
    if options.format.is_json() {
        let budget_json = if options.stats {
            meta_stats.as_ref().map(|s| s.json())
        } else {
            None
        };
        let report = elision.report();
        let extras = outcome::ReportExtras {
            cache: options.stats.then_some(meta_cache.as_ref()).flatten(),
            selection: None,
            elision: options.stats.then_some(&report),
        };
        let document = outcome::document_with("ok", &[], budget_json.as_deref(), &extras);
        write_stdout_json(&document);
    }
    Ok(())
}

fn compile_from_artifact(
    options: &Options,
    program: &modules::LoadedProgram,
    _bodies: &str,
    proofs: &ProofSet,
) -> R<ElisionStats> {
    let total_source: usize = program.modules.iter().map(|m| m.source.len()).sum();
    budget::source(total_source)?;
    if total_source > options.limits.source_bytes {
        return Err("verified source snapshot exceeds source limit".into());
    }
    let linked = modules::link_program(program)
        .map_err(|error| modules::annotate_program_error(error, program))?;
    let module = linked.module;
    for f in &module.funs {
        if f.body.is_none() {
            return Err(format!("missing body for {}", f.name).into());
        }
    }
    let out = options
        .out
        .as_deref()
        .ok_or("compile requires --out PATH")?;
    let mode = if options.release {
        ElisionMode::Release
    } else {
        ElisionMode::Guards
    };
    if mode == ElisionMode::Release {
        proofs.validate_snapshot(&modules::snapshot_sha256(program))?;
    }
    let (entry, stats) = codegen::compile(&module, out, proofs, mode)?;
    if !options.format.is_json() {
        println!("compiled {entry} -> {out}");
    }
    if options.stats && !options.format.is_json() {
        eprintln!("elision: {}", stats.text());
    }
    Ok(stats)
}
