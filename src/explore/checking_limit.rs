use super::*;

fn view_needs_full_states(checked: &Checked, jobs: &[Job], options: &Options) -> Option<String> {
    jobs.iter().find_map(|job| {
        let view = crate::check::spec_view_safety(checked, &job.spec)?;
        (!view.proved_safe() || options.probe_proved_safe_views).then(|| {
            format!(
                "full states, no fingerprints: view {} is not proved safe, and its witness \
                 search compares full states",
                checked.names.display(&view.view)
            )
        })
    })
}

pub(in crate::explore) fn check_with_limit(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    limit: Option<ExploreLimit<'_>>,
    assumption_check: bool,
    options: &Options,
) -> Report {
    let note = options
        .fingerprint
        .then(|| view_needs_full_states(checked, jobs, options))
        .flatten();
    let Some(note) = note else {
        return check_with_limit_as_given(model, checked, jobs, limit, assumption_check, options);
    };
    let exact = Options {
        fingerprint: false,
        ..options.clone()
    };
    let mut report =
        check_with_limit_as_given(model, checked, jobs, limit, assumption_check, &exact);
    report.clauses.push(note);
    report
}

fn check_with_limit_as_given(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    limit: Option<ExploreLimit<'_>>,
    assumption_check: bool,
    options: &Options,
) -> Report {
    #[cfg(target_arch = "wasm32")]
    {
        return check_and_name(model, checked, jobs, limit, assumption_check, options);
    }
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    let session = crate::observe::current();
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    thread::scope(|scope| {
        let cli_tables = memory::cli_tables_active();
        if cli_tables {
            memory::wait_for_cli_tables();
        }
        let evaluation = trace::spawn_native(scope, "talia-native-evaluation", move || {
            let _observed = crate::observe::enter(session);
            let _cli_scope = memory::CliTableScope::new(cli_tables);
            let slot = std::sync::Arc::new(crate::panic_net::Slot::default());
            let report = crate::panic_net::guarded(&slot, "the native evaluation thread", || {
                check_and_name(model, checked, jobs, limit, assumption_check, options)
            });
            match (report, slot.first()) {
                (Ok(report), None) => Ok(report),
                (Ok(_), Some(first)) => Err(crate::panic_net::internal_error(
                    "a native exploration worker",
                    &first,
                )),
                (Err(message), _) => Err(message),
            }
        });
        match evaluation {
            Some(handle) => match handle.join() {
                Ok(Ok(report)) => report,
                Ok(Err(message)) => panicked_report(checked, jobs, options, message),
                Err(_) => panicked_report(
                    checked,
                    jobs,
                    options,
                    crate::panic_net::internal_error(
                        "the native evaluation thread",
                        "a panic after its guard",
                    ),
                ),
            },
            None => stopped_before_search(checked, jobs, options),
        }
    })
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
fn panicked_report(checked: &Checked, jobs: &[Job], options: &Options, message: String) -> Report {
    let mut report = stopped_before_search(checked, jobs, options);
    for job in &mut report.jobs {
        job.actual = Actual::ToolError;
        job.matched = false;
        job.error = Some(message.clone());
        job.reason = Some("internal error".into());
    }
    report
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
fn stopped_before_search(checked: &Checked, jobs: &[Job], options: &Options) -> Report {
    let mut reports = trace::interrupted_jobs(jobs, "native", None);
    reports.iter_mut().for_each(reporting::mark_interrupted);
    let requested = options.graph || options.budget.is_some();
    Report {
        stopped: None,
        jobs: reports,
        warnings: vec![],
        bound: None,
        graph: None,
        graph_omitted: requested.then(|| {
            if options.graph {
                check_budget::stopped_graph()
            } else {
                "not_requested"
            }
            .into()
        }),
        graph_dir: None,
        selection: None,
        comparison: None,
        names: checked.names.clone(),
        clauses: vec![],
    }
}

fn check_and_name(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    limit: Option<ExploreLimit<'_>>,
    assumption_check: bool,
    options: &Options,
) -> Report {
    let (mut report, spilled) = check_with_limit_on_evaluation_stack(
        model,
        checked,
        jobs,
        limit,
        assumption_check,
        options,
    );
    let mode = |job: &Job| counterexample_replay::native_mode(options, spilled, job);
    replay_traces(model, checked, jobs, &mut report, &mode);
    name_indexed_jobs(model, checked, &mut report);
    check_index_names(checked, jobs, &mut report, &mode);
    report
}
