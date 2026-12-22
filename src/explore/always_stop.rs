use super::*;

pub(in crate::explore) fn publish(graph: &mut Graph<'_>, name: &str) -> bool {
    if let Some(name) = name.strip_suffix('\0') {
        if !graph.properties.contains_key(name) {
            graph.stopped_always.insert(name.into(), false);
        }
        return false;
    }
    graph.stopped_always.get(name) != Some(&false)
}

pub(in crate::explore) fn annotation<'a>(
    annotated: &'a HashMap<String, Option<String>>,
    job: &Job,
) -> (bool, Option<&'a str>) {
    (
        annotated.get(&job.name).is_some_and(Option::is_none),
        annotated
            .get(&job.name)
            .and_then(|reason| reason.as_deref()),
    )
}

pub(in crate::explore) fn body(explorer: &Explorer<'_>, job: &Job) -> Option<ExprId> {
    if job.kind != "temporal" || job.step || job.refinement.is_some() {
        return None;
    }
    let index = explorer.model.symbols.iter().position(|symbol| {
        symbol.source_name == job.checked_property() && symbol.kind == SymbolKind::Property
    })?;
    let DefinitionKind::Value(expression) = explorer.definitions[index]? else {
        return None;
    };
    let ExprKind::Unary(Unary::Always, body) = explorer.model.expression(*expression).kind else {
        return None;
    };
    matches!(
        explorer.model.expression(body).effect.base,
        core::Level::Constant | core::Level::State
    )
    .then_some(body)
}

#[cfg(test)]
#[path = "always_stop_tests.rs"]
mod tests;

pub(in crate::explore) fn stopped(
    graph: &Graph<'_>,
    budget: Option<&crate::budget::Incomplete>,
) -> bool {
    graph.timed_out
        || graph.interrupted
        || graph.incomplete
        || budget.is_some()
        || graph.error.as_ref().is_some_and(|error| {
            error.message.starts_with("memory limit reached")
                || error.message.starts_with("spill disk limit reached")
                || error
                    .message
                    .starts_with(crate::explore::storage::READ_FAILED)
                || error
                    .message
                    .starts_with("recursive evaluation exceeded the depth limit")
        })
}

pub(in crate::explore) fn safety_job(graph: &Graph<'_>, job: &Job) -> Option<Job> {
    if job.kind != "temporal"
        || graph.stopped_always.get(&job.property) != Some(&true)
        || !graph.properties.contains_key(&job.property)
    {
        return None;
    }
    let mut safety = job.clone();
    safety.kind = "invariant".into();
    Some(safety)
}

#[allow(clippy::too_many_arguments)]
pub(in crate::explore) fn after_late_stop<'a, 'n>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    report: &mut JobReport,
    stop: &reporting::Stop,
    own: Option<(u64, usize)>,
    parity: bool,
    annotation: impl FnOnce() -> (bool, Option<&'n str>),
) {
    if report.search_stopped() {
        return;
    }
    let safety = safety_job(graph, job);
    if let Some(safety) = &safety {
        let annotation = annotation();
        *report = report_job(
            explorer,
            explorer.checked,
            safety,
            graph,
            false,
            annotation.0,
            annotation.1,
            parity,
            match stop {
                reporting::Stop::Budget(details) => Some(details),
                _ => None,
            },
        );
        report.kind = job.kind.clone();
    }
    let elapsed_only = safety.is_some()
        && matches!(stop, reporting::Stop::Timeout)
        && !graph.timed_out
        && graph.deadline.is_some_and(|end| Instant::now() >= end);
    if !elapsed_only {
        reporting::after_late_stop(report, safety.as_ref().unwrap_or(job), stop, own, parity);
        reporting::liveness_cut_error(graph, report, stop);
    }
    if safety.is_some() {
        super::super::checking::replay_stopped_always(explorer, job, report);
    }
}

pub(in crate::explore) fn late_stop(
    graph: &Graph<'_>,
    options: &Options,
    had_budget: bool,
    job: &Job,
    _report: &JobReport,
) -> Option<reporting::Stop> {
    if trace::interrupted() && !reporting::interrupt_keeps_result(graph, job) {
        return Some(reporting::Stop::Interrupt);
    }
    if let Some(details) = options.budget.as_ref().and_then(|budget| budget.details())
        && !had_budget
    {
        return Some(reporting::Stop::Budget(details));
    }
    let recorded = safety_job(graph, job).is_some();
    (recorded
        && !graph.stopped_always.is_empty()
        && graph.deadline.is_some_and(|end| Instant::now() >= end))
    .then_some(reporting::Stop::Timeout)
}

pub(in crate::explore) fn reconcile_recorded<'a, 'j>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    jobs: impl IntoIterator<Item = &'j Job>,
    reports: &mut HashMap<String, JobReport>,
    options: &Options,
    had_budget: bool,
    annotated: &HashMap<String, Option<String>>,
) -> bool {
    let interrupted = trace::interrupted();
    if !interrupted && graph.stopped_always.is_empty() {
        return false;
    }
    let mut stopped = false;
    let own = Some((
        graph
            .states
            .len()
            .saturating_sub(graph.constraint_stopped.len()) as u64,
        graph.transitions,
    ));
    for job in jobs {
        if !interrupted && safety_job(graph, job).is_none() {
            continue;
        }
        let Some(report) = reports.get_mut(&job.name) else {
            continue;
        };
        if let Some(stop) = late_stop(graph, options, had_budget, job, report) {
            stopped = true;
            after_late_stop(
                explorer,
                graph,
                job,
                report,
                &stop,
                own,
                options.tlc_parity,
                || annotation(annotated, job),
            );
        }
    }
    stopped
}

pub(in crate::explore) fn reconcile_all<'a>(
    explorer: &Explorer<'a>,
    graphs: &BTreeMap<(String, String, bool), Graph<'a>>,
    grouped: &BTreeMap<(String, String, bool), Vec<Job>>,
    decided: &std::collections::BTreeSet<(String, String, bool)>,
    reports: &mut HashMap<String, JobReport>,
    options: &Options,
    annotated: &HashMap<String, Option<String>>,
) -> bool {
    let budget_stopped = options.budget.as_ref().and_then(|b| b.details()).is_some();
    if !trace::interrupted() && !budget_stopped {
        return false;
    }
    let mut stopped = false;
    for (key, graph) in graphs {
        if decided.contains(key) && !budget_stopped {
            stopped |= grouped[key].iter().any(options::checks_liveness);
            continue;
        }
        stopped |= reconcile_recorded(
            explorer,
            graph,
            &grouped[key],
            reports,
            options,
            false,
            annotated,
        );
    }
    stopped
}

pub(in crate::explore) fn before_report(graph: &mut Graph<'_>, job: &Job) {
    #[cfg(feature = "native")]
    if search_setup::seals_log(graph) {
        crate::memory::stop_before_report_for_test();
    }
    static AT: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    if AT
        .get_or_init(|| crate::test_hook!("TIMEOUT_BEFORE_REPORT").ok())
        .as_deref()
        == Some(job.property.as_str())
    {
        graph.deadline = Some(Instant::now());
        graph.liveness_deadline = std::sync::OnceLock::new();
    }
    #[cfg(unix)]
    {
        static SIGNAL_AT: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
        if SIGNAL_AT
            .get_or_init(|| crate::test_hook!("SIGTERM_BEFORE_REPORT").ok())
            .as_deref()
            == Some(job.property.as_str())
        {
            // SAFETY: the command installed its signal handler before the search.
            unsafe {
                libc::raise(libc::SIGTERM);
            }
        }
    }
}

#[cfg(test)]
#[path = "always_stop_inputs_tests.rs"]
mod inputs;
#[cfg(test)]
#[path = "always_stop_limit_tests.rs"]
mod limit;
#[cfg(test)]
#[path = "stop_verdict_tests.rs"]
mod stop_verdict;
#[cfg(test)]
pub(in crate::explore) use inputs::observe_inputs;
