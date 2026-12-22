use super::*;

#[path = "checking_setup.rs"]
mod setup;
pub(super) use setup::{apply_switches, shared_graph_options, switched_arena};

#[path = "constraint_watch.rs"]
mod constraint_watch;
pub(crate) use constraint_watch::engine_break_warning;
#[path = "counterexample_replay.rs"]
mod counterexample_replay;
pub(super) use counterexample_replay::replay_stopped_always;
pub(crate) use counterexample_replay::{
    check_index_names, replay_traces, replay_traces_with_named_invariants, replay_without_model,
};

pub fn check(model: &core::Model, checked: &Checked, jobs: &[Job]) -> Report {
    check_with_options(model, checked, jobs, &Options::default(), true)
}

pub fn check_with_assumption_check(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    assumption_check: bool,
) -> Report {
    check_with_options(model, checked, jobs, &Options::default(), assumption_check)
}

pub fn check_with_options(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    options: &Options,
    assumption_check: bool,
) -> Report {
    let mut report = check_with_limit(model, checked, jobs, None, assumption_check, options);
    super::clock_note::apply(options, &mut report);
    report
}

pub fn check_bounded(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    max_duration: Duration,
    max_states: usize,
    cancelled: &AtomicBool,
) -> Report {
    check_with_limit(
        model,
        checked,
        jobs,
        Some(ExploreLimit {
            max_duration,
            max_states,
            cancelled,
        }),
        false,
        &Options::default(),
    )
}

#[path = "checking_limit.rs"]
mod limit;
pub(super) use limit::check_with_limit;

pub(super) fn check_with_limit_on_evaluation_stack(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    limit: Option<ExploreLimit<'_>>,
    assumption_check: bool,
    options: &Options,
) -> (Report, bool) {
    let disabled = options.disabled_optimizations;
    let _row_slabs = row_slab::Search::start(!disabled.row_slabs);
    encoding::parts::set_field_cache(!disabled.wide_field_cache);
    crate::memory::trim_watch::set_slab_reader(row_slab::mapped_slab_bytes, row_slab::SLAB_BYTES);
    let mut span = crate::observe::span("native-compile");
    let arena = switched_arena(disabled);
    let mut explorer = Explorer::new(model, checked, &arena);
    apply_switches(&mut explorer, disabled);
    explorer.set_cache_bounds(
        options
            .memory_limit_mb
            .map(|mb| mb.saturating_mul(1024 * 1024)),
        options.workers,
    );
    explorer.value_collection = options.simulation.is_none();
    if let Some(span) = &mut span {
        span.count("source_expressions", model.expressions.len() as u64);
        span.count("jobs", jobs.len() as u64);
    }
    drop(span);
    let mut watches = constraint_watch::Watches::new(&mut explorer, checked, options);
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    let _encoding_scope = diagnostics::Scope::enter(&explorer);
    if let Some(simulation) = &options.simulation {
        explorer.stop = Some(StopContext::new(options, Instant::now(), limit));
        let mut report = simulate(&explorer, checked, jobs, simulation, options);
        if trace::interrupted() {
            report.jobs.iter_mut().for_each(reporting::mark_interrupted);
        }
        return (report, false);
    }
    let annotated_jobs = jobs
        .iter()
        .filter(|job| {
            matches!(job.kind.as_str(), "temporal" | "refinement_fairness")
                && job.symmetry.is_some()
        })
        .filter_map(|job| {
            let group = SymmetryGroup::from_job(&explorer, job, true)?;
            if job.kind == "refinement_fairness" {
                Some((job.name.clone(), None))
            } else {
                match liveness::supports_annotated_quotient(&explorer, job, &group) {
                    liveness::AnnotatedQuotientSupport::Supported => Some((job.name.clone(), None)),
                    liveness::AnnotatedQuotientSupport::PropertyQuantifier(set) => Some((
                        job.name.clone(),
                        Some(format!(
                            "the property quantifies over {set} other than with one outer all"
                        )),
                    )),
                    liveness::AnnotatedQuotientSupport::Fairness(action) => Some((
                        job.name.clone(),
                        Some(format!(
                            "fair {action} is not indexed by one symmetric parameter"
                        )),
                    )),
                }
            }
        })
        .collect::<HashMap<_, _>>();
    let mut grouped = BTreeMap::<(String, String, bool), Vec<Job>>::new();
    let mut group_order = Vec::new();
    for job in jobs {
        let graph_spec = job.spec.clone();
        let reduced = annotated_jobs.get(&job.name).is_some_and(Option::is_none)
            || job
                .symmetry
                .as_ref()
                .is_some_and(|symmetry| symmetry.applied);
        let key = (job.scenario.clone(), graph_spec, reduced);
        grouped
            .entry(key.clone())
            .or_insert_with(|| {
                group_order.push(key);
                Vec::new()
            })
            .push(job.clone());
    }
    let mut graphs = BTreeMap::new();
    let mut spilled = false;
    let graph_options = shared_graph_options(options, grouped.len());
    let mut reports = HashMap::default();
    let mut budget_placement = reporting::BudgetPlacement::new(options);
    let mut run_stopped = false;
    let mut run_stop: Option<String> = None;
    let mut decided: std::collections::BTreeSet<(String, String, bool)> = Default::default();
    for key in &group_order {
        let grouped_jobs = &grouped[key];
        if options.budget.as_ref().is_some_and(|b| b.expired()) {
            run_stopped = true;
            run_stop.get_or_insert_with(|| reporting::Stop::of_run(options).cause());
            for job in grouped_jobs {
                let stop = if reports.is_empty() {
                    options.budget.as_ref().and_then(|b| b.details())
                } else {
                    None
                };
                reports.insert(job.name.clone(), check_budget::stopped(job, stop, None));
            }
            continue;
        }
        let annotated = grouped_jobs
            .iter()
            .any(|job| annotated_jobs.get(&job.name).is_some_and(Option::is_none));
        let symmetry = SymmetryGroup::from_job(&explorer, &grouped_jobs[0], annotated)
            .map(|group| group.with_prune(!options.disabled_optimizations.symmetry_prune));
        let mut span = crate::observe::span("native-search");
        let search_started = crate::observe::engine_log_on().then(Instant::now);
        let watched = (!watches.is_empty()).then(|| watches.jobs(grouped_jobs));
        crate::memory::trim_watch::search_started();
        explorer.stop = Some(StopContext::new(options, Instant::now(), limit));
        let mut graph = explore_graph(
            &explorer,
            &key.0,
            watched.as_deref().unwrap_or(grouped_jobs),
            symmetry.as_ref(),
            limit,
            &graph_options,
        );
        explorer.stop = None;
        graph.record_evaluation_stop();
        crate::memory::trim_watch::search_ended();
        if let Some(span) = &mut span {
            span.count("states", graph.states.len() as u64);
            span.count("transitions", graph.transitions as u64);
        }
        drop(span);
        if let Some(started) = search_started {
            crate::observe::engine_event("search", || {
                serde_json::json!({
                    "scenario": key.0,
                    "states": graph.states.len(),
                    "transitions": graph.transitions,
                    "incomplete": graph.incomplete,
                    "interrupted": graph.interrupted,
                    "timed_out": graph.timed_out,
                    "ms": crate::observe::ms(started.elapsed()),
                })
            });
            crate::memory::trim_watch::log_summary();
            io_sites::log_summary();
            io_sites::log_writes();
            if let Some(group) = &symmetry {
                let (keys, candidates) = group.counts();
                crate::observe::engine_event("symmetry", || {
                    serde_json::json!({
                        "scenario": key.0,
                        "group": group.permutations.len(),
                        "keys": keys,
                        "candidates": candidates,
                    })
                });
            }
        }
        if let Some(budget) = &options.budget {
            budget.exclude_constraint_states(graph.constraint_stopped.len());
            budget.add_transitions(graph.transitions);
            if budget.expired() {
                graph.incomplete = true;
            }
        }
        let stopped = options.budget.as_ref().and_then(|b| b.details());
        watches.observe(&explorer, &graph, grouped_jobs, stopped.is_some());
        let own = Some((
            graph
                .states
                .len()
                .saturating_sub(graph.constraint_stopped.len()) as u64,
            graph.transitions,
        ));
        if let Some(stop) = reporting::Stop::of(&graph, stopped.as_ref()) {
            run_stopped = true;
            run_stop.get_or_insert_with(|| stop.cause());
        }
        let mut parity_pass = false;
        loop {
            for job in grouped_jobs {
                search_setup::always_stop::before_report(&mut graph, job);
                let mut span = crate::observe::span("native-report");
                if let Some(span) = &mut span {
                    span.count("jobs", 1);
                }
                let mut report = budget_placement.report(
                    &explorer,
                    checked,
                    job,
                    &graph,
                    assumption_check,
                    annotated_jobs.get(&job.name).is_some_and(Option::is_none),
                    annotated_jobs
                        .get(&job.name)
                        .and_then(|reason| reason.as_deref()),
                    options.tlc_parity,
                    stopped.as_ref(),
                );
                drop(span);
                let late = search_setup::always_stop::late_stop(
                    &graph,
                    options,
                    stopped.is_some(),
                    job,
                    &report,
                );
                if let Some(late) = late {
                    budget_placement.late(job, &late);
                    graph.incomplete |= matches!(late, reporting::Stop::Budget(_));
                    run_stopped = true;
                    run_stop.get_or_insert_with(|| late.cause());
                    search_setup::always_stop::after_late_stop(
                        &explorer,
                        &graph,
                        job,
                        &mut report,
                        &late,
                        own,
                        options.tlc_parity,
                        || search_setup::always_stop::annotation(&annotated_jobs, job),
                    );
                }
                if report.incomplete.is_some() {
                    report.matched = false;
                }
                reports.insert(job.name.clone(), report);
            }
            if parity_pass || !options.tlc_parity || graph.error.is_some() {
                break;
            }
            let fault = graph
                .body_fault
                .get_mut()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .take();
            let Some(fault) = fault else {
                break;
            };
            graph.error = Some(fault);
            graph.error_rank = None;
            parity_pass = true;
        }
        let reconciled = search_setup::always_stop::reconcile_recorded(
            &explorer,
            &graph,
            grouped_jobs,
            &mut reports,
            options,
            stopped.is_some(),
            &annotated_jobs,
        );
        if reconciled {
            run_stopped = true;
            run_stop.get_or_insert_with(|| reporting::Stop::of_run(options).cause());
        }
        if !trace::interrupted()
            && options.budget.as_ref().and_then(|b| b.details()).is_none()
            && search_setup::seals_log(&graph)
        {
            decided.insert(key.clone());
        }
        spilled |= graph.spill.is_some();
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        if graph.incomplete && !options.fingerprint {
            memory::close_cli_spill(&mut graph);
        }
        explorer.retain_graph_values(&graph);
        graphs.insert(key.clone(), graph);
    }
    io_sites::log_summary();
    io_sites::log_writes();
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    codec_sites::log_decode_sites();
    let reconciled = search_setup::always_stop::reconcile_all(
        &explorer,
        &graphs,
        &grouped,
        &decided,
        &mut reports,
        options,
        &annotated_jobs,
    );
    if reconciled {
        run_stopped = true;
        run_stop.get_or_insert_with(|| reporting::Stop::of_run(options).cause());
    }
    if !options.tlc_parity {
        for (key, graph) in &graphs {
            reporting::finalize_error(&grouped[key], &mut reports, graph);
        }
    }
    let mut reports: Vec<JobReport> = jobs
        .iter()
        .map(|job| reports.remove(&job.name).expect("reported job"))
        .collect();
    for graph in graphs.values_mut() {
        if let Some(capture) = graph.capture.as_mut() {
            capture.finish();
        }
    }
    let (mut graph, mut graph_omitted) = if options.graph || options.budget.is_some() {
        let (merged, omitted) = check_budget::exported(&graphs, options.graph, options.graph_limit);
        let graph = merged.map(|(mut graph, rows)| {
            graph.traces = check_budget::graph_traces(jobs, &grouped, &reports, &rows);
            graph
        });
        (graph, omitted)
    } else {
        (None, None)
    };
    if options.budget.as_ref().and_then(|b| b.details()).is_some() {
        graph = None;
        graph_omitted = Some(
            if options.graph {
                "incomplete"
            } else {
                "not_requested"
            }
            .into(),
        );
    }
    budget_placement.finish(jobs, &mut reports, options);
    let mut warnings = trace::fairness_warnings(checked);
    watches.finish(checked, &mut warnings);
    if options.fingerprint
        && let Some(job) = jobs.first()
    {
        let incomplete = run_stopped || graphs.len() != grouped.len();
        let mut raw = trace::FingerprintReference {
            incomplete,
            ..Default::default()
        };
        let mut field = raw;
        let mut has_raw = graphs.is_empty();
        for ((_, spec, _), graph) in &graphs {
            let reference = if let Some(parts) = graph.longest_key.parts() {
                let (_, classified, blocks) = parts.report();
                let (constraints, _, view) = explorer.spec_clauses(spec);
                field.field_blocks = field.field_blocks.max(blocks);
                field.classification |= classified != 0
                    || (!explorer.no_classification_cache
                        && !constraints.is_empty()
                        && view.is_none()
                        && graph.symmetry.is_none());
                &mut field
            } else {
                has_raw = true;
                &mut raw
            };
            reference.states = reference.states.saturating_add(graph.states.len() as u64);
            reference.max_state_bytes = reference
                .max_state_bytes
                .max(graph.longest_key.get() as u64);
            reference.incomplete |= graph.incomplete
                || graph.error.is_some()
                || graph.interrupted
                || graph.timed_out
                || graph.configured_memory_stop.is_some()
                || graph.stopped_job.is_some()
                || graph.liveness_cut;
        }
        if has_raw {
            warnings.push(raw.warning(job.span.clone()));
        }
        if field.field_blocks != 0 {
            warnings.push(field.warning(job.span.clone()));
        }
    }
    if let Some(warning) = explorer.integer_range.warning() {
        warnings.push(warning);
    }
    let mut constraint_totals = BTreeMap::<String, u64>::new();
    for graph in graphs.values() {
        for (name, count) in &graph.constraint_counts {
            *constraint_totals.entry(name.clone()).or_default() += count;
        }
    }
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    for graph in graphs.values_mut() {
        memory::close_cli_spill(graph);
    }
    let memory_stop =
        trace::stopped_by_memory().then(|| "the run stopped at its memory limit".into());
    let report = Report {
        jobs: reports,
        warnings,
        bound: None,
        graph,
        graph_omitted,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: checked.names.clone(),
        stopped: run_stopped.then(|| trace::Stopped {
            cause: run_stop.unwrap_or_else(|| reporting::Stop::of_run(options).cause()),
            fails: !options.tlc_parity,
        }),
        clauses: constraint_totals
            .into_iter()
            .map(|(name, count)| {
                format!(
                    "constraint {}: {count} states not expanded",
                    checked.names.display(&name)
                )
            })
            .chain(memory_stop)
            .collect(),
    };
    (report, spilled)
}
