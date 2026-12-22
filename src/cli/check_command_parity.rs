use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn run_parity(
    args: &CheckArgs,
    compilation: &talia::backend::Compilation,
    model: &LoadedModel,
    memory: &talia::memory::RunBudget,
    compile_options: talia::backend::CompileOptions,
    workers: usize,
    disabled_optimizations: talia::explore::DisabledOptimizations,
    fingerprint: bool,
    simulation: Option<talia::explore::SimulationOptions>,
    memory_stop_mb: Option<usize>,
    budget: Option<std::sync::Arc<talia::budget::Budget>>,
    started: std::time::Instant,
) -> Result<(trace::Report, bool), String> {
    let tlc = trace::check_with_execution_options(
        &compilation.artifacts,
        &compilation.source,
        &model.checked,
        Duration::from_secs(args.timeout),
        !args.no_assumption_check,
        memory.tlc.expect("TLC budget"),
        compile_options,
        trace::TlcExecutionOptions {
            deadline: args
                .max_millis
                .map(|ms| started + Duration::from_millis(ms)),
            ..trace::TlcExecutionOptions::default()
        },
    )?;
    Ok(if tlc.was_interrupted() {
        let mut jobs = tlc.jobs;
        jobs.extend(trace::interrupted_jobs(
            &compilation.artifacts.jobs,
            "native",
            None,
        ));
        (
            trace::Report {
                jobs,
                warnings: tlc.warnings,
                bound: None,
                graph: None,
                graph_omitted: None,
                graph_dir: None,
                selection: None,
                comparison: None,
                names: model.checked.names.clone(),
                clauses: tlc.clauses,
                stopped: None,
            },
            false,
        )
    } else {
        let native = talia::explore::check_with_options(
            &compilation.source,
            &model.checked,
            &compilation.artifacts.jobs,
            &talia::explore::Options {
                budget,
                workers,
                visited_shards: args.visited_shards,
                recent_states: args.recent_states,
                seen_filter_entries: args.seen_filter_entries,
                seen_filter_direct: args.seen_filter_direct,
                direct_io: args.direct_io,
                disabled_optimizations,
                deterministic: args.deterministic,
                fingerprint,
                stop_at_first: args.stop_at_first,
                tlc_parity: true,
                memory_limit_mb: memory.native_mb,
                memory_stop_mb,
                simulation,
                timeout: Some(Duration::from_secs(args.timeout)),
                ..Default::default()
            },
            !args.no_assumption_check,
        );
        let (matched, comparison) = trace::compare_tlc_native(&tlc, &native);
        let clauses = native.clauses.clone();
        let native_stopped = native.stopped.clone();
        let mut jobs = tlc.jobs;
        jobs.extend(native.jobs);
        let mut warnings = tlc.warnings;
        warnings.extend(
            native
                .warnings
                .into_iter()
                .filter(trace::Warning::shown_in_parity),
        );
        warnings.sort_by_key(|warning| warning.kind != trace::WarningKind::ClockNotRepeatable);
        (
            trace::Report {
                jobs,
                warnings,
                bound: None,
                graph: None,
                graph_omitted: None,
                graph_dir: None,
                selection: None,
                comparison: Some(comparison),
                names: model.checked.names.clone(),
                clauses,
                stopped: native_stopped,
            },
            matched,
        )
    })
}

pub(super) fn run_parity_symbolic(
    args: &CheckArgs,
    compilation: &talia::backend::Compilation,
    model: &LoadedModel,
    memory: &talia::memory::RunBudget,
    selection: &plan::SelectionRequest,
    fallback_watch: Option<talia::memory::FallbackResidentWatch>,
) -> Result<(trace::Report, bool), String> {
    let native = symbolic::with_cli_limits(None, || {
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
    if let Some(watch) = fallback_watch {
        drop(watch);
        trace::clear_memory_stop();
    }
    let apalache = if args.inductive.is_some() {
        trace::check_apalache_inductive(
            &model.checked,
            &compilation.artifacts.jobs,
            |jobs| Ok(plan::select_owned_jobs(&model.checked, jobs, selection)?.selected),
            Duration::from_secs(args.timeout),
            memory.apalache.expect("Apalache budget"),
        )?
    } else {
        let mut apalache_compilation = talia::backend::compile_apalache_with_heap(
            &model.checked,
            "Model",
            Some(args.length),
            memory.apalache.expect("Apalache budget").heap_mb,
        )
        .map_err(|error| error.to_string())?;
        apalache_compilation.artifacts.jobs = plan::select_owned_jobs(
            &model.checked,
            std::mem::take(&mut apalache_compilation.artifacts.jobs),
            selection,
        )?
        .selected;
        trace::check_apalache_with_memory(
            &apalache_compilation.artifacts,
            &model.checked,
            args.length,
            Duration::from_secs(args.timeout),
            memory.apalache.expect("Apalache budget"),
        )?
    };
    let (matched, comparison) = trace::compare_symbolic_apalache(&native, &apalache);
    let clauses = native.clauses.clone();
    let mut jobs = native.jobs;
    jobs.extend(apalache.jobs);
    Ok((
        trace::Report {
            jobs,
            warnings: native.warnings,
            bound: None,
            graph: None,
            graph_omitted: None,
            graph_dir: None,
            selection: None,
            comparison: Some(comparison),
            names: model.checked.names.clone(),
            clauses,
            stopped: None,
        },
        matched,
    ))
}
