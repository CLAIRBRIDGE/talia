use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn add_instance_constraints(
    args: &CheckArgs,
    checked: &check::Checked,
    compilation: &mut talia::backend::Compilation,
    unselected: &[talia::artifact::Job],
    memory: &talia::memory::RunBudget,
    compile_options: talia::backend::CompileOptions,
    deadline: Option<std::time::Instant>,
    report: &mut trace::Report,
) {
    let engine = args.engine.name();
    if engine == "native" {
        return;
    }
    if !args.instance_constraints
        || report.was_interrupted()
        || trace::stopped_by_memory()
        || deadline.is_some_and(|end| std::time::Instant::now() >= end)
    {
        report
            .warnings
            .extend(trace::untested_warnings(checked, engine));
        return;
    }
    let selected = &compilation.artifacts.jobs;
    let jobs = trace::watch_jobs(checked, selected, selected.iter().chain(unselected));
    if jobs.is_empty() {
        return;
    }
    let timeout = Duration::from_secs(args.timeout);
    let run = match engine {
        "tlc" | "parity" => {
            let execution = if engine == "tlc" {
                trace::TlcExecutionOptions {
                    workers: args.workers.unwrap_or(1),
                    deadline,
                }
            } else {
                trace::TlcExecutionOptions::default()
            };
            trace::watch_build(checked, &mut compilation.artifacts, jobs.clone());
            trace::check_with_execution_options(
                &compilation.artifacts,
                &compilation.source,
                checked,
                timeout,
                false,
                memory.tlc.expect("TLC budget"),
                compile_options,
                execution,
            )
        }
        "symbolic" | "parity-symbolic" => (engine == "parity-symbolic")
            .then(|| talia::memory::watch_z3_resident(memory.z3_mb.expect("Z3 budget")))
            .transpose()
            .map(|fallback_watch| {
                symbolic::with_cli_limits(deadline, || {
                    let result = symbolic::check(
                        &compilation.source,
                        checked,
                        &jobs,
                        args.length,
                        timeout,
                        memory.z3_mb.expect("Z3 budget"),
                        None,
                    );
                    if let Some(watch) = fallback_watch {
                        drop(watch);
                        trace::clear_memory_stop();
                    }
                    result
                })
            }),
        "apalache" => talia::backend::compile_apalache_with_heap(
            checked,
            "Model",
            Some(args.length),
            memory.apalache.expect("Apalache budget").heap_mb,
        )
        .map_err(|error| error.to_string())
        .and_then(|mut apalache| {
            let jobs = trace::watch_jobs(
                checked,
                &compilation.artifacts.jobs,
                apalache.artifacts.jobs.iter(),
            );
            trace::watch_build(checked, &mut apalache.artifacts, jobs);
            trace::check_apalache_with_memory(
                &apalache.artifacts,
                checked,
                args.length,
                timeout,
                memory.apalache.expect("Apalache budget"),
            )
        }),
        _ => unreachable!(),
    };
    let run = run.unwrap_or_else(|error| {
        let mut jobs = trace::interrupted_jobs(&jobs, engine, None);
        for job in &mut jobs {
            job.error = Some(error.clone());
            job.reason = None;
        }
        trace::Report {
            jobs,
            warnings: Vec::new(),
            bound: None,
            graph: None,
            graph_omitted: None,
            graph_dir: None,
            selection: None,
            comparison: None,
            names: checked.names.clone(),
            clauses: Vec::new(),
            stopped: None,
        }
    });
    trace::add_watch_results(&compilation.source, checked, &run, engine, report);
}
