use super::*;

#[path = "check_command_parity.rs"]
mod parity;

pub(super) fn run_check(args: CheckArgs) -> Result<(bool, bool), String> {
    let started = std::time::Instant::now();
    let engine = args.engine.name();
    let checker = certify::prepare(&args)?;
    if is_tla(&args.entry) && engine == "parity" {
        return run_tla_parity(&args);
    }
    args.check_tlc_parity()?;
    if args.max_states.is_some() && engine != "native" {
        return Err("--max-states requires exhaustive --engine native".into());
    }
    if args.max_millis.is_some() && !matches!(engine, "native" | "tlc" | "parity" | "symbolic") {
        return Err("--max-millis requires --engine native, tlc, parity or symbolic".into());
    }
    let deadline = args
        .max_millis
        .map(|ms| started + Duration::from_millis(ms));
    let budget = if args.max_states.is_some() || args.max_millis.is_some() {
        if args.simulate.is_some() {
            return Err("--max-states and --max-millis cannot be combined with --simulate".into());
        }
        if matches!(engine, "native" | "parity") {
            Some(std::sync::Arc::new(talia::budget::Budget::new(
                args.max_states,
                args.max_millis,
            )?))
        } else {
            None
        }
    } else {
        None
    };
    if args.deterministic && !matches!(engine, "native" | "parity") {
        return Err("--deterministic applies only to --engine native or parity".into());
    }
    let workers_set = args.workers.is_some();
    let workers = args
        .workers
        .unwrap_or_else(|| thread::available_parallelism().map_or(1, usize::from));
    if workers_set && !matches!(engine, "native" | "tlc" | "parity") {
        return Err("--workers applies only to --engine native, tlc or parity".into());
    }
    seen_mode::check_mode_flags(&args, engine)?;
    seen_mode::check_storage_flags(&args, engine)?;
    let disabled_optimizations = disabled_optimizations(&args.disable_opt);
    if args.stop_at_first && engine != "native" {
        return Err("--stop-at-first applies only to --engine native".into());
    }
    if args.simulate.is_some() != args.depth.is_some() {
        return Err("--simulate and --depth must be provided together".into());
    }
    if args.seed.is_some() && args.simulate.is_none() {
        return Err("--seed requires --simulate and --depth".into());
    }
    if args.simulate.is_some() && engine != "native" {
        return Err("--simulate applies only to --engine native".into());
    }
    if args.simulate.is_some() && (args.exact || args.fingerprint || args.stop_at_first) {
        return Err(
            "--simulate cannot be combined with --exact, --fingerprint or --stop-at-first".into(),
        );
    }
    if args.save_smt.is_some() && !matches!(engine, "symbolic" | "parity-symbolic") {
        return Err("--save-smt applies only to --engine symbolic or parity-symbolic".into());
    }
    if args.inductive.is_some() && !matches!(engine, "symbolic" | "apalache" | "parity-symbolic") {
        return Err(
            "--inductive applies only to --engine symbolic, apalache, or parity-symbolic".into(),
        );
    }
    let simulation = args
        .simulate
        .map(|behaviors| talia::explore::SimulationOptions {
            behaviors,
            depth: args.depth.unwrap(),
            seed: args.seed.unwrap_or_else(|| {
                SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .unwrap_or_default()
                    .as_nanos() as u64
            }),
        });
    let run_memory_mb = args
        .memory_limit
        .map(Ok)
        .unwrap_or_else(talia::memory::default_budget_mb)?;
    let memory = talia::memory::RunBudget::for_engine(run_memory_mb, engine)?;
    if args.memory_limit.is_none() {
        memory_report::announce_default(&memory)?;
    }
    if let Some(ratio) = args.eviction_threshold {
        talia::memory::set_eviction_ratio(ratio);
    }
    trace::prepare_interrupt_handler()?;
    let mut memory_stop_mb = None;
    let mut fallback_watch = None;
    if let Some(native_mb) = memory.native_mb {
        let (stop_mb, spill_mb) = match args.memory_limit {
            Some(_) => (
                native_mb,
                talia::memory::eviction_share(native_mb as u64) as usize,
            ),
            None => (
                talia::memory::default_stop_mb()?,
                talia::memory::eviction_share(native_mb as u64 / 3 * 4) as usize,
            ),
        };
        if args.memory_limit.is_none() {
            memory_stop_mb = Some(stop_mb);
        }
        let hint = talia::memory::over_limit_hint(args.memory_limit.is_some(), args.exact);
        if !disabled_optimizations.trim_watch {
            talia::memory::trim_watch::enable(native_mb);
        }
        talia::memory::watch_resident(stop_mb, spill_mb, hint)?;
    } else if let Some(z3_mb) = memory.z3_mb {
        fallback_watch = Some(talia::memory::watch_z3_resident(z3_mb)?);
    }
    let mut model = load_model(&args.entry, true)?;
    let no_view_lines = without_views(&mut model, args.no_view);
    certify::translation(&args, &model)?;
    let compile_options = talia::backend::CompileOptions {
        fold_constant_eventually: !args.no_fold_constant_eventually,
        simplify_temporal_negation: !args.no_simplify_temporal_negation,
        tla_passes: tla_passes(&args.disable_opt, args.facts.mode()),
        strict_tla: args.facts.strict_tla || engine == "parity",
    };
    let mut compilation =
        talia::backend::compile_with_options(&model.checked, "Model", compile_options)
            .map_err(|error| error.to_string())?;
    let selection = plan::SelectionRequest {
        scenario: args.scenario.clone(),
        property: args
            .inductive
            .iter()
            .cloned()
            .chain(args.property.iter().cloned())
            .collect(),
    };
    let selected = plan::select_owned_jobs(
        &model.checked,
        std::mem::take(&mut compilation.artifacts.jobs),
        &selection,
    )?;
    if args.inductive.is_some() && selected.selected.iter().any(|job| job.kind != "invariant") {
        return Err("--inductive requires the name of an invariant property".into());
    }
    compilation.artifacts.jobs = selected.selected;
    seen_mode::check_filter_with_edges(&args, engine, &model.checked, &compilation.artifacts.jobs)?;
    let (fingerprint, exact_line) =
        seen_mode::native_fingerprint(&args, engine, &model.checked, &compilation.artifacts.jobs);
    let static_bound = talia::bound::compute(
        &compilation.source,
        &model.checked,
        &compilation.artifacts.jobs,
        (args.scenario.len() == 1).then(|| args.scenario[0].clone()),
    );
    if memory.native_mb.is_some() || memory.z3_mb.is_some() {
        memory_report::prepare(
            &args,
            &compilation.artifacts.jobs,
            &selected.summary,
            &selected.unselected,
            &static_bound,
            &model.checked.names,
            &model.files,
        );
    }
    let retain_tables = engine == "native";
    let exit_tables = talia::explore::Options::retain_cli_tables(retain_tables);
    let engine_span = talia::observe::span("engine");
    let (mut report, matched) = match engine {
        "tlc" => {
            let report = trace::check_with_execution_options(
                &compilation.artifacts,
                &compilation.source,
                &model.checked,
                Duration::from_secs(args.timeout),
                !args.no_assumption_check,
                memory.tlc.expect("TLC budget"),
                compile_options,
                trace::TlcExecutionOptions {
                    workers: args.workers.unwrap_or(1),
                    deadline,
                },
            )?;
            let matched = report.matched();
            (report, matched)
        }
        "native" => {
            let report = talia::explore::check_with_options(
                &compilation.source,
                &model.checked,
                &compilation.artifacts.jobs,
                &talia::explore::Options {
                    budget: budget.clone(),
                    graph: args.graph_output.wanted(),
                    graph_limit: args.graph_output.limit(),
                    workers,
                    visited_shards: args.visited_shards,
                    recent_states: args.recent_states,
                    seen_filter_entries: args.seen_filter_entries,
                    seen_filter_direct: args.seen_filter_direct,
                    direct_io: args.direct_io,
                    disabled_optimizations,
                    optimize: match args.optimize {
                        OptimizeArg::Auto => talia::explore::OptimizeMode::Auto,
                        OptimizeArg::Off => talia::explore::OptimizeMode::Off,
                    },
                    deterministic: args.deterministic,
                    fingerprint,
                    stop_at_first: args.stop_at_first,
                    tlc_parity: args.tlc_parity,
                    memory_limit_mb: memory.native_mb,
                    memory_stop_mb,
                    simulation,
                    timeout: Some(Duration::from_secs(args.timeout)),
                    ..Default::default()
                },
                !args.no_assumption_check,
            );
            for line in talia::explore::optimize_lines() {
                eprintln!("{line}");
            }
            let matched = report.matched();
            (report, matched)
        }
        "apalache" => {
            let report = if args.inductive.is_some() {
                trace::check_apalache_inductive(
                    &model.checked,
                    &compilation.artifacts.jobs,
                    |jobs| Ok(plan::select_owned_jobs(&model.checked, jobs, &selection)?.selected),
                    Duration::from_secs(args.timeout),
                    memory.apalache.expect("Apalache budget"),
                )?
            } else {
                let budget = memory.apalache.expect("Apalache budget");
                let written =
                    symbolic::apalache_text(Duration::from_secs(args.timeout), deadline, || {
                        talia::backend::compile_apalache_with_heap(
                            &model.checked,
                            "Model",
                            Some(args.length),
                            budget.heap_mb,
                        )
                    });
                match written {
                    Ok(mut apalache_compilation) => {
                        apalache_compilation.artifacts.jobs = plan::select_owned_jobs(
                            &model.checked,
                            std::mem::take(&mut apalache_compilation.artifacts.jobs),
                            &selection,
                        )?
                        .selected;
                        trace::check_apalache_with_memory(
                            &apalache_compilation.artifacts,
                            &model.checked,
                            args.length,
                            Duration::from_secs(args.timeout),
                            budget,
                        )?
                    }
                    Err(error) => {
                        let Some(stop) = symbolic::text_stop(&error.message) else {
                            return Err(error.to_string());
                        };
                        let jobs = plan::select_owned_jobs(
                            &model.checked,
                            compilation.artifacts.jobs.clone(),
                            &selection,
                        )?
                        .selected;
                        eprintln!("{}", error.message);
                        trace::apalache_text_stop_report(
                            &jobs,
                            &model.checked,
                            args.length,
                            stop == symbolic::TextStop::Interrupted,
                            &error.message,
                        )
                    }
                }
            };
            let matched = report.matched();
            (report, matched)
        }
        "symbolic" => {
            let report = symbolic::with_cli_limits(deadline, || {
                if args.inductive.is_some() {
                    symbolic::check_inductive(
                        &compilation.source,
                        &model.checked,
                        &compilation.artifacts.jobs,
                        Duration::from_secs(args.timeout),
                        memory.z3_mb.expect("Z3 budget"),
                        args.save_smt.as_deref(),
                    )
                } else {
                    symbolic::check(
                        &compilation.source,
                        &model.checked,
                        &compilation.artifacts.jobs,
                        args.length,
                        Duration::from_secs(args.timeout),
                        memory.z3_mb.expect("Z3 budget"),
                        args.save_smt.as_deref(),
                    )
                }
            });
            let matched = report.matched();
            (report, matched)
        }
        "parity" => parity::run_parity(
            &args,
            &compilation,
            &model,
            &memory,
            compile_options,
            workers,
            disabled_optimizations,
            fingerprint,
            simulation,
            memory_stop_mb,
            budget.clone(),
            started,
        )?,
        "parity-symbolic" => parity::run_parity_symbolic(
            &args,
            &compilation,
            &model,
            &memory,
            &selection,
            fallback_watch.take(),
        )?,
        _ => unreachable!(),
    };
    drop(engine_span);
    add_instance_constraints(
        &args,
        &model.checked,
        &mut compilation,
        &selected.unselected,
        &memory,
        compile_options,
        deadline,
        &mut report,
    );
    let gate = trace::apply_view_gate(
        &mut report,
        &model.checked,
        args.unverified_view,
        args.simulate.is_some(),
    );
    let matched = matched && gate;
    report.clauses.extend(no_view_lines);
    report.clauses.extend(exact_line);
    let report_engines = memory_report::report_engines(engine);
    report.include_selection(selected.summary, &selected.unselected, &report_engines);
    report.bound = Some(static_bound);
    let finished = args.graph_output.finish(&mut report, engine, &model.files);
    if !trace::take_report_output() {
        loop {
            thread::park();
        }
    }
    let (certified, report_json) = certify::print_report(
        &args,
        checker.as_ref(),
        &mut report,
        &finished,
        &model.files,
    )?;
    if matches!(engine, "apalache" | "parity-symbolic")
        && let Some(note) = trace::apalache_memory_note()
    {
        eprintln!("note: {note}");
    }
    #[cfg(feature = "counters")]
    talia::explore::counters::print(
        report
            .jobs
            .iter()
            .filter_map(|job| job.transitions)
            .max()
            .unwrap_or(0) as u64,
        report
            .jobs
            .iter()
            .filter_map(|job| job.states)
            .max()
            .unwrap_or(0),
    );
    let interrupted = report.was_interrupted() || trace::interrupted_by_signal();
    if !args.no_save
        && args.simulate.is_none()
        && !args.unverified_view
        && !interrupted
        && report.stopped.is_none()
        && !is_tla(&args.entry)
    {
        run_cache::save(&args.entry, &report_json);
    }
    use std::io::Write;
    std::io::stdout()
        .flush()
        .map_err(|error| error.to_string())?;
    std::io::stderr()
        .flush()
        .map_err(|error| error.to_string())?;
    if retain_tables {
        std::mem::forget(report);
    }
    exit_tables.forget_after_flush();
    if let Some(error) = finished.write_error {
        return Err(error);
    }
    Ok((matched && certified, interrupted))
}
