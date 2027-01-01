//! Command-line entry point, shared option parsing and error reporting.
mod artifact;
mod cache_cmd;
mod check;
mod compile;
mod options;
mod verify;

use crate::R;
use crate::budget;
use crate::guide;
use crate::inspect;
use crate::outcome::{self, Diagnostic};
use options::{Command, Options};

pub(crate) use artifact::sha256_hex;

pub(crate) fn main(args: Vec<String>) -> i32 {
    if args.first().is_some_and(|command| command == "guide") {
        return guide::main(args.into_iter().skip(1).collect());
    }
    if args
        .first()
        .is_some_and(|command| command == "map" || command == "show" || command == "search")
    {
        return inspect::main(args);
    }
    if args.first().is_some_and(|command| command == "cache") {
        return cache_cmd::main(args);
    }
    if args.first().is_some_and(|command| command == "fmt") {
        return crate::fmt::main(args);
    }
    if args.first().is_some_and(|command| command == "test") {
        return crate::testing::main(args);
    }
    let json_mode = args_format_json(&args);
    let want_stats = args.iter().any(|a| a == "--stats");
    if let Err(m) = run(args) {
        let code = m.exit_code();
        if json_mode {
            let budget = if want_stats {
                let mut stats = budget::stats();
                if stats.phase.is_empty() {
                    stats.phase = "verify".into();
                }
                Some(stats.json())
            } else {
                None
            };
            let document = outcome::document("rejected", &[m], budget.as_deref());
            write_stdout_json(&document);
        } else {
            eprintln!("error: {m}");
        }
        return code;
    }
    0
}

fn run(mut args: Vec<String>) -> R<()> {
    let is_worker = args.first().is_some_and(|s| s == "--worker");
    if is_worker {
        args.remove(0);
    }
    let options = Options::parse(&args)?;
    if is_worker {
        return verify::run(options);
    }
    match options.command {
        Command::Compile => compile::run(&args, &options),
        Command::Check => check::run(&args, &options),
    }
}

pub(crate) fn args_format_json(args: &[String]) -> bool {
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        if arg == "--format=json" {
            return true;
        }
        if arg == "--format=text" {
            return false;
        }
        if arg == "--format" {
            return iter.next().is_some_and(|value| value == "json");
        }
    }
    false
}

pub(crate) fn write_stdout_json(document: &str) {
    use std::io::Write as _;
    let mut out = std::io::stdout();
    let _ = out.write_all(document.as_bytes());
    let _ = out.write_all(b"\n");
    let _ = out.flush();
}

fn locate_parent_error(mut diagnostic: Diagnostic, options: &Options) -> Diagnostic {
    diagnostic.set_file_if_missing(options.path.clone());
    let module = std::path::Path::new(&options.path)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module")
        .to_string();
    diagnostic.set_module_if_missing(module);
    if !diagnostic.has_span()
        && let Ok(source) = std::fs::read_to_string(&options.path)
    {
        diagnostic.set_span_if_missing(crate::source_full_span(&source));
    }
    diagnostic
}
