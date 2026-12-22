use super::*;

#[path = "result_stop.rs"]
mod stop;
pub(in crate::explore) use stop::Stop;

const TYPES_FIRST: &str = "types and ranges fail before the first event of this job";

pub(super) struct Facts {
    pub(super) own: bool,
    pub(super) deadlock: Option<usize>,
    pub(super) error: Option<String>,
    pub(super) stop: Option<Stop>,
    pub(super) kept_after_cut: bool,
}

pub(super) fn after_stop(job: &Job, stop: &Stop, found: bool) -> bool {
    found && (job.kind != "temporal" || matches!(stop, Stop::Timeout))
}

pub(super) fn undecided(
    job: &Job,
    expected: String,
    stop: &Stop,
    counts: (Option<u64>, Option<usize>),
) -> JobReport {
    let (actual, error, reason) = match stop {
        Stop::Budget(details) => {
            return check_budget::stopped(job, Some(details.clone()), counts.0.zip(counts.1));
        }
        Stop::Timeout => (Actual::Timeout, "native exploration timed out".into(), None),
        Stop::Interrupt => (
            Actual::ToolError,
            trace::native_stop_error(),
            Some(trace::native_stop_reason().into()),
        ),
        Stop::ConfiguredMemory(message) => (
            Actual::ToolError,
            message.clone(),
            Some(trace::MEMORY_STOP_REASON.into()),
        ),
    };
    let mut report = plain(job, expected, actual, Some(error), reason);
    (report.states, report.transitions) = counts;
    report
}

pub(in crate::explore) fn after_late_stop(
    report: &mut JobReport,
    job: &Job,
    stop: &Stop,
    own: Option<(u64, usize)>,
    parity: bool,
) {
    if report.search_stopped() {
        return;
    }
    let found = matches!(
        report.actual,
        Actual::Counterexample | Actual::Witness | Actual::Deadlock
    ) && report.trace.is_some();
    if after_stop(job, stop, found) {
        if parity {
            mark_parity_budget(report, Some(stop));
        } else {
            let knowledge = report.deadlock_knowledge().map(str::to_string);
            mark_stop(report, stop.cause(), knowledge);
        }
        return;
    }
    match stop {
        Stop::Budget(details) => *report = check_budget::stopped(job, Some(details.clone()), own),
        Stop::Interrupt | Stop::Timeout => mark_interrupted(report),
        Stop::ConfiguredMemory(message) => {
            mark_tool_stop(report, message.clone(), trace::MEMORY_STOP_REASON);
        }
    }
}

pub(in crate::explore) fn mark_interrupted(report: &mut JobReport) {
    mark_tool_stop(
        report,
        trace::native_stop_error(),
        trace::native_stop_reason(),
    );
}

fn mark_tool_stop(report: &mut JobReport, error: String, reason: &str) {
    report.actual = Actual::ToolError;
    report.matched = false;
    report.trace = None;
    report.diagnosis = None;
    report.depends_on.clear();
    report.dependency_note = None;
    report.incomplete = None;
    report.error = Some(error);
    report.reason = Some(reason.into());
}

pub(in crate::explore) fn takes_budget_report(report: &JobReport) -> bool {
    matches!(report.actual, Actual::NotChecked | Actual::NotRun)
}

pub(super) fn mark_parity_budget(report: &mut JobReport, stop: Option<&Stop>) {
    if let Some(stop @ Stop::Budget(_)) = stop
        && matches!(
            report.actual,
            Actual::Counterexample | Actual::Witness | Actual::Deadlock
        )
    {
        let matched = report.matched;
        mark_stop(report, stop.cause(), None);
        report.matched = matched;
    }
}

pub(super) fn start_decision<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    allowed_deadlock: bool,
    normalize: bool,
) -> liveness::StartDecision {
    if job.kind != "temporal" || graph.interrupted {
        return liveness::StartDecision::Open;
    }
    let deadlock = !allowed_deadlock && graph.deadlock.is_some();
    let replaced = deadlock || graph.timed_out || graph.error.is_some();
    let start = if replaced {
        liveness::start_decision(explorer, graph, job, deadlock || graph.error.is_some())
    } else {
        liveness::StartDecision::Open
    };
    if matches!(start, liveness::StartDecision::Open) && !graph.constraint_stopped.is_empty() {
        return liveness::stopped_always(explorer, graph, job, normalize);
    }
    start
}

impl Facts {
    pub(super) fn new(
        graph: &Graph<'_>,
        job: &Job,
        parity: bool,
        allowed_deadlock: bool,
        start: &liveness::StartDecision,
        budget: Option<&crate::budget::Incomplete>,
    ) -> Self {
        let own = own_rank(graph, job, start);
        let deadlock = graph.deadlock.filter(|_| !allowed_deadlock);
        let stop = super::stop_cut::stop_for_job(graph, job, budget);
        let kept_after_cut = super::stop_cut::keeps_after_cut(graph, job, budget);
        if !parity {
            return Self {
                own: own.is_some(),
                deadlock,
                error: graph.error.as_ref().map(ToString::to_string),
                stop,
                kept_after_cut,
            };
        }
        let none = Self {
            own: false,
            deadlock: None,
            error: None,
            stop: stop.clone().filter(|stop| !matches!(stop, Stop::Timeout)),
            kept_after_cut,
        };
        let deadlock_rank = deadlock.map(|state| state + 1);
        if let Some(error) = &graph.error {
            let rank = graph.error_rank.unwrap_or(usize::MAX);
            let first = [own, types_rank(graph, job), deadlock_rank]
                .into_iter()
                .flatten()
                .min();
            if !matches!(start, liveness::StartDecision::Tautology)
                && first.is_none_or(|first| rank <= first)
            {
                return Self {
                    error: Some(error.to_string()),
                    ..none
                };
            }
        }
        if matches!(start, liveness::StartDecision::Tautology) {
            return Self { own: true, ..none };
        }
        let first = [own, deadlock_rank].into_iter().flatten().min();
        if let Some(types) = types_rank(graph, job)
            && first.is_none_or(|first| types <= first)
        {
            return Self {
                error: Some(TYPES_FIRST.into()),
                ..none
            };
        }
        match first {
            None => Self { stop, ..none },
            Some(first) if own == Some(first) => Self { own: true, ..none },
            Some(_) => Self { deadlock, ..none },
        }
    }
}

fn types_rank(graph: &Graph<'_>, job: &Job) -> Option<usize> {
    graph
        .structural_failure
        .filter(|_| job.kind != "structural")
        .map(|state| graph_read::check_rank(graph, state))
}

fn own_rank(graph: &Graph<'_>, job: &Job, start: &liveness::StartDecision) -> Option<usize> {
    let state_rank =
        |state: Option<&usize>| state.map(|state| graph_read::check_rank(graph, *state));
    match job.kind.as_str() {
        "structural" => state_rank(graph.structural_failure.as_ref()),
        "reach" => state_rank(graph.properties.get(&job.property)),
        "temporal" => match start {
            liveness::StartDecision::Open
            | liveness::StartDecision::AlwaysFault(_)
            | liveness::StartDecision::Cut => None,
            liveness::StartDecision::Tautology | liveness::StartDecision::InitialViolation(_) => {
                Some(0)
            }
            liveness::StartDecision::AlwaysViolation(state) => {
                Some(graph_read::check_rank(graph, *state))
            }
        },
        _ => {
            if job.step
                && let Some(witness) = graph.step_properties.get(&job.property)
            {
                Some(witness.source + 1)
            } else {
                state_rank(graph.properties.get(&job.property))
            }
        }
    }
}

pub(super) fn mark_deadlock_knowledge<'a>(
    report: &mut JobReport,
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
) {
    let complete = !graph.timed_out
        && !graph.incomplete
        && !graph.interrupted
        && graph.error.is_none()
        && graph.stopped_job.is_none();
    match report.actual {
        Actual::Deadlock if job.kind == "temporal" => {
            let hint = complete.then(|| {
                crate::observe::engine_event(
                    "deadlock_liveness_hint",
                    || serde_json::json!({ "property": job.property, "scenario": job.scenario }),
                );
                liveness::check(explorer, graph, job, false).actual
            });
            report.reason = Some(
                match hint {
                    Some(Actual::Holds) => trace::DEADLOCK_NOT_CHECKED_HOLDS,
                    Some(Actual::Counterexample) => trace::DEADLOCK_NOT_CHECKED_FAILS,
                    _ => trace::DEADLOCK_NOT_CHECKED,
                }
                .into(),
            );
        }
        Actual::Deadlock if job.kind == "reach" => {
            report.reason = Some(trace::DEADLOCK_NO_WITNESS.into());
        }
        Actual::Deadlock => report.reason = Some(trace::DEADLOCK_NO_FAILURE.into()),
        Actual::Counterexample | Actual::Witness
            if report.reason.is_none() && graph.deadlock.is_some() =>
        {
            report.reason = Some(trace::DEADLOCK_REACHABLE.into());
        }
        _ => {}
    }
}

pub(super) fn mark_stopped_search(report: &mut JobReport, graph: &Graph<'_>, stop: Option<&Stop>) {
    if matches!(
        report.actual,
        Actual::Timeout | Actual::ToolError | Actual::NotChecked | Actual::NotRun
    ) {
        return;
    }
    let knowledge = report.deadlock_knowledge().map(str::to_string);
    if stop.is_none() && graph.error.is_none() && graph.stopped_job.is_some() {
        if let Some(knowledge) = knowledge {
            report.reason = Some(format!("{}: {knowledge}", trace::SEARCH_STOPPED_REASON));
        }
        return;
    }
    let cause = match (stop, &graph.error) {
        (Some(stop @ (Stop::Interrupt | Stop::Budget(_) | Stop::ConfiguredMemory(_))), _) => {
            stop.cause()
        }
        (_, Some(_)) if complete_match(report) => return,
        (_, Some(error)) => format!("a runtime error: {error}"),
        (Some(Stop::Timeout), None) => Stop::Timeout.cause(),
        (None, None) => return,
    };
    mark_stop(report, cause, knowledge);
}

pub(super) fn complete_match(report: &JobReport) -> bool {
    report.matched
        && (matches!(report.actual, Actual::Counterexample | Actual::Witness)
            || report.reason.as_deref() == Some(trace::TAUTOLOGY_REASON))
}

pub(super) fn mark_stop(report: &mut JobReport, cause: String, knowledge: Option<String>) {
    report.matched &= matches!(report.actual, Actual::Counterexample | Actual::Witness);
    report.error = Some(format!(
        "the search stopped at {cause}; this result is what it found before the stop"
    ));
    report.reason = Some(knowledge.map_or_else(
        || trace::SEARCH_STOPPED_REASON.into(),
        |knowledge| format!("{}: {knowledge}", trace::SEARCH_STOPPED_REASON),
    ));
}

pub(super) fn plain(
    job: &Job,
    expected: String,
    actual: Actual,
    error: Option<String>,
    reason: Option<String>,
) -> JobReport {
    JobReport {
        property: job.property.clone(),
        kind: job.kind.clone(),
        scenario: job.scenario.clone(),
        spec: job.spec.clone(),
        step: job.step,
        source: job.span.clone(),
        expected,
        actual,
        matched: false,
        trace: None,
        error,
        reason,
        engine: "native".into(),
        bound: None,
        states: None,
        transitions: None,
        transitions_by_site: vec![],
        diagnosis: None,
        depends_on: vec![],
        incomplete: None,
        dependency_note: None,
        symmetry: None,
        view: None,
        index_name: None,
        index_results: vec![],
        replay: None,
    }
}
