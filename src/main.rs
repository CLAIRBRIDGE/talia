use clap::{Args, CommandFactory, Parser, Subcommand, ValueEnum};

use std::{
    env, fs,
    path::{Path, PathBuf},
    process, thread,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

use talia::{
    certification, check, dependencies, format, modules, plan, serve, symbolic, tooling, trace,
    view,
};

const ABOUT: &str = "Talia compiler (Rust/Pest, structural ISLE backend)";

fn run(cli: Cli) -> Result<i32, String> {
    if cli.version {
        let features = if talia::test_hook::ENABLED {
            "; features: test-hooks"
        } else {
            ""
        };
        println!("Talia {} (Rust/Pest{features})", env!("CARGO_PKG_VERSION"));
        return Ok(0);
    }
    match cli.command {
        None => {
            Cli::command()
                .print_help()
                .map_err(|error| error.to_string())?;
            println!();
        }
        Some(Command::Setup(args)) => run_setup(args)?,
        Some(Command::Init(args)) => run_init(args)?,
        Some(Command::Add(args)) => run_add(args)?,
        Some(Command::Tidy) => run_tidy()?,
        Some(Command::Doctor) => run_doctor(),
        Some(Command::Upgrade(args)) => run_upgrade(args)?,
        Some(Command::Serve(args)) => run_serve(args)?,
        Some(Command::Mcp(args)) => run_mcp(args)?,
        Some(Command::Lsp) => {
            if !talia::lsp::run()? {
                return Ok(1);
            }
        }
        Some(Command::View(args)) => run_view(args)?,
        Some(Command::Import(args)) => run_import(args)?,
        Some(Command::Check(mut args)) => {
            let import = import_for_check(&mut args)?;
            let json = args.json;
            let observe = args.observe.clone();
            let engine_log = args.engine_log.clone();
            engine_log.begin()?;
            talia::memory::files::record_nofile_limit();
            let session = observe.begin("check");
            let result = run_check(*args);
            if let Some(import) = import {
                if matches!(result, Ok((false, _))) {
                    if !json {
                        print!("{}", import.origins);
                    }
                    let kept = import.keep();
                    eprintln!(
                        "note: the import stays at {}; the places of the report are lines of that file",
                        kept.display()
                    );
                } else {
                    drop(import);
                }
            }
            let observed = observe.finish(session, "check");
            let logged = engine_log.finish();
            observed?;
            logged?;
            if talia::panic_net::internal_error_seen() {
                if let Err(error) = &result {
                    eprintln!("{error}");
                }
                return Ok(talia::panic_net::INTERNAL_ERROR_EXIT);
            }
            let (matched, interrupted) = result?;
            if interrupted {
                return Ok(130);
            }
            if !matched {
                return Ok(1);
            }
        }
        Some(Command::Eval(args)) => run_eval(args)?,
        Some(Command::Fmt(args)) => {
            if !format::run(args.paths, args.check, args.write)? {
                return Ok(1);
            }
        }
        Some(Command::Compile(args)) => {
            let session = args.observe.begin("compile");
            let result = run_compile(
                args.entry,
                args.module,
                args.backend,
                Some(args.out),
                args.certify_translation,
                !args.no_fold_constant_eventually,
                !args.no_simplify_temporal_negation,
                Some(args.facts),
            );
            args.observe.finish(session, "compile")?;
            result?
        }
        Some(Command::Validate(args)) => run_compile(
            args.entry,
            args.module,
            args.backend,
            None,
            false,
            !args.no_fold_constant_eventually,
            !args.no_simplify_temporal_negation,
            None,
        )?,
    }
    Ok(0)
}

fn early_arena_cap(cli: &Cli) {
    let Some(Command::Check(args)) = &cli.command else {
        return;
    };
    let Some(limit) = args.memory_limit else {
        return;
    };
    if !matches!(args.engine.name(), "native" | "parity")
        || disabled_optimizations(&args.disable_opt).arena_cap
    {
        return;
    }
    let disabled = disabled_optimizations(&args.disable_opt);
    let parts = talia::memory::arena::CapParts {
        per_worker: !disabled.arena_per_worker,
        thresholds: !disabled.malloc_thresholds,
    };
    let workers = args
        .workers
        .unwrap_or_else(|| thread::available_parallelism().map_or(1, usize::from));
    talia::memory::arena::cap_arenas_with(limit, workers, parts);
}

fn main() {
    let cli = match Cli::try_parse() {
        Ok(cli) => cli,
        Err(error) => error.exit(),
    };
    early_arena_cap(&cli);
    talia::memory::files::raise_nofile_limit();
    let slot = std::sync::Arc::new(talia::panic_net::Slot::default());
    let result = std::thread::Builder::new()
        .name("talia-pipeline".into())
        .stack_size(talia::stack::PIPELINE_STACK_BYTES)
        .spawn(move || talia::panic_net::guarded(&slot, "talia", || run(cli)))
        .unwrap()
        .join();
    let left = talia::observe::account::check_at_exit();
    let result = match result {
        Ok(Ok(result)) => result,
        Ok(Err(message)) => {
            eprintln!("{message}");
            process::exit(talia::panic_net::INTERNAL_ERROR_EXIT);
        }
        Err(panic) => std::panic::resume_unwind(panic),
    };
    match (result, left) {
        (Ok(0), Ok(())) => {}
        (Ok(0), Err(error)) | (Err(error), _) => {
            eprintln!("{error}");
            process::exit(2);
        }
        (Ok(code), left) => {
            if let Err(error) = left {
                eprintln!("{error}");
            }
            process::exit(code);
        }
    }
}

#[path = "cli/args.rs"]
mod args;
use args::*;
#[path = "cli/disable_opt.rs"]
mod disable_opt;
use disable_opt::*;

#[path = "cli/model.rs"]
mod model;
use model::*;

#[path = "cli/project.rs"]
mod project;
use project::*;

#[path = "cli/check_command.rs"]
mod check_command;
use check_command::*;
#[path = "cli/certify.rs"]
mod certify;
#[path = "cli/graph_args.rs"]
mod graph_args;
#[path = "cli/memory_report.rs"]
mod memory_report;
#[path = "cli/run_cache.rs"]
mod run_cache;
#[path = "cli/seen_mode.rs"]
mod seen_mode;

#[path = "cli/instance_constraints.rs"]
mod instance_constraints;
use instance_constraints::*;

#[path = "cli/color.rs"]
mod color;
use color::*;

#[path = "cli/eval.rs"]
mod eval;
use eval::*;

#[path = "cli/view_command.rs"]
mod view_command;
use view_command::*;

#[path = "cli/mcp_command.rs"]
mod mcp_command;
use mcp_command::*;

#[path = "cli/compile.rs"]
mod compile;
use compile::*;

#[path = "cli/tla_command.rs"]
mod tla_command;
use tla_command::*;

#[path = "cli/observe_args.rs"]
mod observe_args;
use observe_args::*;

#[path = "cli/upgrade.rs"]
mod upgrade;
use upgrade::*;
