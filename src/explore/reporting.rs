use super::*;

#[path = "stopped_reporting.rs"]
mod stopped_reporting;
#[cfg(test)]
pub(super) use stopped_reporting::fail_unshown_error;
pub(super) use stopped_reporting::{BudgetPlacement, finalize_error, report_job};

#[path = "result_order.rs"]
mod result_order;
use result_order::Facts;
#[path = "stop_cut.rs"]
mod stop_cut;
pub(super) use result_order::{Stop, after_late_stop, mark_interrupted, takes_budget_report};
pub(super) use stop_cut::interrupt_keeps_result;

pub(in crate::explore) fn liveness_cut_error(
    graph: &Graph<'_>,
    report: &mut JobReport,
    stop: &Stop,
) {
    let Some(error) = report.error.as_mut().filter(|_| graph.liveness_cut) else {
        return;
    };
    match stop {
        Stop::Timeout if *error == "native exploration timed out" => {
            *error = trace::LIVENESS_CUT_TIMEOUT.into();
        }
        Stop::Interrupt if *error == trace::native_stop_error() => {
            let base = error.trim_end_matches('.').len();
            error.truncate(base);
            error.push_str(trace::LIVENESS_CUT_STOP);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::explore) fn report_original<'a>(
    explorer: &Explorer<'a>,
    checked: &Checked,
    job: &Job,
    graph: &Graph<'a>,
    assumption_check: bool,
    annotated_temporal: bool,
    symmetry_not_applied: Option<&str>,
    parity: bool,
    budget: Option<&crate::budget::Incomplete>,
) -> JobReport {
    let allowed_deadlock = allows_deadlock(checked, &job.spec);
    let normalize = !parity;
    let start = if budget.is_some() {
        liveness::StartDecision::Open
    } else {
        result_order::start_decision(explorer, graph, job, allowed_deadlock, normalize)
    };
    let mut facts = Facts::new(graph, job, parity, allowed_deadlock, &start, budget);
    if let liveness::StartDecision::AlwaysFault(error) = &start {
        facts.error = Some(error.clone());
    }
    let mut report = job_result(
        explorer,
        job,
        graph,
        assumption_check,
        annotated_temporal,
        symmetry_not_applied,
        &facts,
        &start,
        parity,
    );
    if job.kind == "temporal"
        && report.actual == Actual::Holds
        && report.reason.is_none()
        && liveness::stopped_not_checked(explorer, graph, job, normalize)
    {
        report.reason = Some(trace::STOPPED_NOT_CHECKED_REASON.into());
    }
    if !parity {
        if !allowed_deadlock {
            result_order::mark_deadlock_knowledge(&mut report, explorer, graph, job);
        }
        result_order::mark_stopped_search(&mut report, graph, facts.stop.as_ref());
    } else {
        result_order::mark_parity_budget(&mut report, facts.stop.as_ref());
    }
    if report.incomplete.is_none() {
        super::view_probe::mark_unsafe_view(&mut report, explorer, graph);
    }
    report
}

fn job_result<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    graph: &Graph<'a>,
    assumption_check: bool,
    annotated_temporal: bool,
    symmetry_not_applied: Option<&str>,
    facts: &Facts,
    start: &liveness::StartDecision,
    parity: bool,
) -> JobReport {
    let expected = outcome_name(&job.expected).to_string();
    let states = Some(
        u64::try_from(
            graph
                .states
                .len()
                .saturating_sub(graph.constraint_stopped.len()),
        )
        .expect("native state count exceeds report range"),
    );
    let transitions = Some(graph.transitions);
    let transitions_by_site = graph_transition_sites(explorer, graph);
    let symmetry =
        trace::native_symmetry_report(job, states, annotated_temporal, symmetry_not_applied);
    if let Some((property, spec)) = &graph.stopped_job
        && (job.names.job_owner(&job.property) != job.names.job_owner(property)
            || &job.spec != spec)
    {
        let property = job.names.job_owner(property);
        let error = format!("not decided: native exploration stopped after {property} in {spec}");
        let mut report = result_order::plain(job, expected, Actual::NotChecked, Some(error), None);
        (report.states, report.transitions) = (states, transitions);
        (report.transitions_by_site, report.symmetry) = (transitions_by_site, symmetry);
        return report;
    }
    let found_before_stop = facts.own || facts.deadlock.is_some();
    if let Some(stop) = &facts.stop
        && !result_order::after_stop(job, stop, found_before_stop)
    {
        let mut report = result_order::undecided(job, expected, stop, (states, transitions));
        liveness_cut_error(graph, &mut report, stop);
        if !matches!(stop, result_order::Stop::Budget(_)) {
            (report.transitions_by_site, report.symmetry) = (transitions_by_site, symmetry);
        }
        return report;
    }
    if let Some(error) = facts.error.as_ref().filter(|_| !found_before_stop) {
        let error = Some(error.clone());
        let mut report = result_order::plain(job, expected, Actual::ToolError, error, None);
        report.transitions = transitions;
        report.transitions_by_site = transitions_by_site.clone();
        report.symmetry =
            trace::native_symmetry_report(job, None, annotated_temporal, symmetry_not_applied);
        return report;
    }
    if job.kind == "temporal" {
        if graph.incomplete && !facts.kept_after_cut {
            return JobReport {
                property: job.property.clone(),
                kind: job.kind.clone(),
                scenario: job.scenario.clone(),
                spec: job.spec.clone(),
                step: job.step,
                source: job.span.clone(),
                expected,
                actual: Actual::NotChecked,
                matched: false,
                trace: None,
                error: Some("bounded preview incomplete".into()),
                reason: None,
                engine: "native".into(),
                bound: None,
                states,
                transitions,
                transitions_by_site: transitions_by_site.clone(),
                diagnosis: None,
                depends_on: vec![],
                incomplete: None,
                dependency_note: None,
                symmetry: trace::native_symmetry_report(
                    job,
                    states,
                    annotated_temporal,
                    symmetry_not_applied,
                ),
                view: None,
                index_name: None,
                index_results: vec![],
                replay: None,
            };
        }
        let decided = match start {
            liveness::StartDecision::Tautology if facts.own => Some((
                Actual::Holds,
                Ok(None),
                Some(trace::TAUTOLOGY_REASON.into()),
            )),
            liveness::StartDecision::InitialViolation(state)
            | liveness::StartDecision::AlwaysViolation(state)
                if facts.own =>
            {
                Some((
                    Actual::Counterexample,
                    read_graph_trace(explorer, graph, *state).map(Some),
                    None,
                ))
            }
            liveness::StartDecision::Cut => None,
            liveness::StartDecision::AlwaysFault(error) => {
                Some((Actual::ToolError, Err(error.clone().into()), None))
            }
            _ => facts.deadlock.map(|state| {
                (
                    Actual::Deadlock,
                    read_graph_trace(explorer, graph, state).map(Some),
                    None,
                )
            }),
        };
        if let Some((actual, trace, reason)) = decided {
            return with_trace(
                JobReport {
                    property: job.property.clone(),
                    kind: job.kind.clone(),
                    scenario: job.scenario.clone(),
                    spec: job.spec.clone(),
                    step: job.step,
                    source: job.span.clone(),
                    expected: expected.clone(),
                    matched: actual.name() == expected,
                    actual,
                    trace: None,
                    error: None,
                    reason,
                    engine: "native".into(),
                    bound: None,
                    states,
                    transitions,
                    transitions_by_site: transitions_by_site.clone(),
                    diagnosis: None,
                    depends_on: vec![],
                    incomplete: None,
                    dependency_note: None,
                    symmetry: trace::native_symmetry_report(
                        job,
                        states,
                        annotated_temporal,
                        symmetry_not_applied,
                    ),
                    view: None,
                    index_name: None,
                    index_results: vec![],
                    replay: None,
                },
                trace,
            );
        }
        let span = crate::observe::span("native-liveness");
        let started = crate::observe::engine_log_on().then(Instant::now);
        let mut rule = liveness::tlc_view_rule(parity, graph);
        let result =
            liveness::check_with_rule(explorer, graph, job, assumption_check, rule.as_mut());
        drop(span);
        if let Some(started) = started {
            let ms = crate::observe::ms(started.elapsed());
            crate::observe::engine_event(
                "liveness_check",
                || serde_json::json!({ "property": job.property, "actual": result.actual.name(), "ms": ms }),
            );
        }
        let matched = result.actual.name() == expected;
        let view = rule.and_then(liveness::TlcViewRule::into_mark);
        return JobReport {
            property: job.property.clone(),
            kind: job.kind.clone(),
            scenario: job.scenario.clone(),
            spec: job.spec.clone(),
            step: job.step,
            source: job.span.clone(),
            expected,
            actual: result.actual,
            matched,
            trace: result.trace,
            error: result.error,
            reason: result.reason,
            engine: "native".into(),
            bound: None,
            states,
            transitions,
            transitions_by_site: transitions_by_site.clone(),
            diagnosis: result.diagnosis,
            depends_on: result.depends_on,
            incomplete: None,
            dependency_note: result.dependency_note,
            symmetry: trace::native_symmetry_report(
                job,
                states,
                annotated_temporal,
                symmetry_not_applied,
            ),
            view,
            index_name: None,
            index_results: vec![],
            replay: None,
        };
    }
    let own_step = facts.own && job.step && graph.step_properties.contains_key(&job.property);
    let (mut actual, state) = if job.kind == "structural" {
        if facts.own {
            (Actual::Counterexample, graph.structural_failure)
        } else if facts.deadlock.is_some() {
            (Actual::Deadlock, facts.deadlock)
        } else {
            (Actual::Holds, None)
        }
    } else if job.kind == "reach" {
        if facts.own {
            (
                Actual::Witness,
                graph.properties.get(&job.property).copied(),
            )
        } else if facts.deadlock.is_some() {
            (Actual::Deadlock, facts.deadlock)
        } else {
            (Actual::Unreachable, None)
        }
    } else if own_step {
        (Actual::Counterexample, None)
    } else if facts.own {
        (
            Actual::Counterexample,
            graph.properties.get(&job.property).copied(),
        )
    } else if facts.deadlock.is_some() {
        (Actual::Deadlock, facts.deadlock)
    } else {
        (Actual::Holds, None)
    };
    let mut refinement_fairness_trace = None;
    let mut refinement_rule = None;
    if actual == Actual::Holds
        && job
            .refinement
            .as_ref()
            .is_some_and(|refinement| !refinement.fairness.is_empty())
    {
        let rule = liveness::tlc_view_rule(parity, graph);
        let found =
            liveness::refinement_fairness_counterexample(explorer, graph, job, rule.as_ref());
        refinement_rule = rule.and_then(liveness::TlcViewRule::into_mark);
        match found {
            Ok(Some(trace)) => {
                actual = Actual::Counterexample;
                refinement_fairness_trace = Some(trace);
            }
            Ok(None) => {}
            Err(error) => {
                return JobReport {
                    property: job.property.clone(),
                    kind: job.kind.clone(),
                    scenario: job.scenario.clone(),
                    spec: job.spec.clone(),
                    step: job.step,
                    source: job.span.clone(),
                    expected,
                    actual: Actual::ToolError,
                    matched: false,
                    trace: None,
                    error: Some(error.to_string()),
                    reason: None,
                    engine: "native".into(),
                    bound: None,
                    states,
                    transitions,
                    transitions_by_site: transitions_by_site.clone(),
                    diagnosis: None,
                    depends_on: vec![],
                    incomplete: None,
                    dependency_note: None,
                    symmetry: trace::native_symmetry_report(
                        job,
                        states,
                        annotated_temporal,
                        symmetry_not_applied,
                    ),
                    view: None,
                    index_name: None,
                    index_results: vec![],
                    replay: None,
                };
            }
        }
    }
    if graph.incomplete && !facts.kept_after_cut && state.is_none() && !own_step {
        return JobReport {
            property: job.property.clone(),
            kind: job.kind.clone(),
            scenario: job.scenario.clone(),
            spec: job.spec.clone(),
            step: job.step,
            source: job.span.clone(),
            expected,
            actual: Actual::NotChecked,
            matched: false,
            trace: None,
            error: Some("bounded preview incomplete".into()),
            reason: None,
            engine: "native".into(),
            bound: None,
            states,
            transitions,
            transitions_by_site: transitions_by_site.clone(),
            diagnosis: None,
            depends_on: vec![],
            incomplete: None,
            dependency_note: None,
            symmetry: trace::native_symmetry_report(
                job,
                states,
                annotated_temporal,
                symmetry_not_applied,
            ),
            view: None,
            index_name: None,
            index_results: vec![],
            replay: None,
        };
    }
    let matched = actual.name() == expected;
    let trace = {
        let _replay = (graph.fingerprint_only && interrupt_keeps_result(graph, job))
            .then(trace::ReconstructionScope::enter);
        if refinement_fairness_trace.is_some() {
            Ok(refinement_fairness_trace)
        } else if own_step {
            graph
                .step_properties
                .get(&job.property)
                .map(|witness| graph_step_trace(explorer, graph, witness))
                .transpose()
        } else {
            state
                .map(|state| read_graph_trace(explorer, graph, state))
                .transpose()
        }
    };
    with_trace(
        JobReport {
            property: job.property.clone(),
            kind: job.kind.clone(),
            scenario: job.scenario.clone(),
            spec: job.spec.clone(),
            step: job.step,
            source: job.span.clone(),
            expected,
            actual,
            matched,
            trace: None,
            error: None,
            reason: None,
            engine: "native".into(),
            bound: None,
            states,
            transitions,
            transitions_by_site,
            diagnosis: None,
            depends_on: vec![],
            incomplete: None,
            dependency_note: None,
            symmetry: trace::native_symmetry_report(
                job,
                states,
                annotated_temporal,
                symmetry_not_applied,
            ),
            view: refinement_rule,
            index_name: None,
            index_results: vec![],
            replay: None,
        },
        trace,
    )
}
