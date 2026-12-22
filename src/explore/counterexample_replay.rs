use super::*;
use trace::{ReplayEnd, ReplayMark};

#[path = "replay_facts.rs"]
mod replay_facts;
use replay_facts::replay;
#[path = "replay_fair_steps.rs"]
mod replay_fair_steps;
#[path = "replay_fairness.rs"]
mod replay_fairness;
#[path = "replay_path.rs"]
mod replay_path;
#[path = "temporal_replay.rs"]
mod temporal_replay;

pub(crate) type ModeText<'m> = &'m dyn Fn(&Job) -> String;

pub(crate) fn replay_traces(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    report: &mut Report,
    mode: ModeText<'_>,
) {
    replay_traces_with_named_invariants(model, checked, jobs, report, mode, &BTreeSet::new());
}

pub(crate) fn replay_traces_with_named_invariants(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    report: &mut Report,
    mode: ModeText<'_>,
    named_invariants: &BTreeSet<&str>,
) {
    for temporal in [false, true] {
        let wanted = |job: &JobReport| replayed(job) && temporal_trace(job) == temporal;
        if !report
            .jobs
            .iter()
            .any(|job| wanted(job) || job.index_results.iter().any(wanted))
        {
            continue;
        }
        let _scope = trace::ReplayScope::enter();
        let arena = super::switched_arena(DisabledOptimizations::all());
        let mut explorer = if temporal {
            Explorer::unobserved(model, checked, &arena)
        } else {
            Explorer::new(model, checked, &arena)
        };
        super::apply_switches(&mut explorer, DisabledOptimizations::all());
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let _encoding_scope = temporal.then(|| diagnostics::Scope::enter(&explorer));
        for job in &mut report.jobs {
            if wanted(job) {
                replay_job(&explorer, jobs, job, mode, named_invariants);
            }
            for part in &mut job.index_results {
                if wanted(part) {
                    replay_job(&explorer, jobs, part, mode, named_invariants);
                }
            }
        }
    }
}

pub(crate) fn replay_without_model(
    jobs: &[Job],
    report: &mut Report,
    error: &str,
    mode: ModeText<'_>,
) {
    for report in &mut report.jobs {
        if replayed(report) {
            let fact = format!("the native engine cannot read the model: {error}");
            let mode = job_of(jobs, report).map_or_else(|| "mode not known".into(), mode);
            if temporal_trace(report) {
                let trace = report.trace.as_ref().unwrap();
                report.replay = Some(temporal_replay::unchecked(report, trace, fact));
            } else {
                fail(report, fact, &mode);
            }
        }
    }
}

pub(crate) fn check_index_names(
    checked: &Checked,
    jobs: &[Job],
    report: &mut Report,
    mode: ModeText<'_>,
) {
    let names = &checked.names;
    for report in &mut report.jobs {
        let indexed = names.indexed_job_levels(&report.property) > 0
            && (names.indexed_job(&report.property).is_some()
                || names.mapped_step_frame(&report.property).is_some());
        let replayed = report.replay.as_ref().is_some_and(|mark| mark.checked);
        if report.kind == "invariant"
            && report.actual == Actual::Counterexample
            && indexed
            && replayed
            && report.index_name.is_none()
        {
            let fact = format!(
                "no index of the instance breaks {} on the trace",
                report.property
            );
            let mode = job_of(jobs, report).map_or_else(|| "mode not known".into(), mode);
            fail(report, fact, &mode);
        }
    }
}

pub(super) fn native_mode(options: &Options, spilled: bool, job: &Job) -> String {
    let search = if options.simulation.is_some() {
        "--simulate"
    } else if options.fingerprint {
        "--fingerprint"
    } else {
        "exact"
    };
    let workers = options.workers;
    let mut parts = vec![
        search.to_string(),
        format!("{workers} worker{}", if workers == 1 { "" } else { "s" }),
    ];
    let flags = [
        (options.deterministic, "--deterministic"),
        (options.tlc_parity, "--tlc-parity"),
        (options.stop_at_first, "--stop-at-first"),
        (spilled, "spilled to disk"),
        (job.view.is_some(), "view"),
        (job.symmetry.as_ref().is_some_and(|s| s.applied), "symmetry"),
    ];
    parts.extend(
        flags
            .iter()
            .filter(|(on, _)| *on)
            .map(|(_, text)| text.to_string()),
    );
    parts.join(", ")
}

fn temporal_trace(report: &JobReport) -> bool {
    report.actual == Actual::Counterexample
        && matches!(
            report.kind.as_str(),
            "temporal" | "refinement" | "refinement_fairness"
        )
}

fn replayed(report: &JobReport) -> bool {
    report.trace.is_some()
        && report.replay.is_none()
        && match report.actual {
            Actual::Deadlock => true,
            Actual::Witness => report.kind == "reach",
            Actual::Counterexample | Actual::NotInductive => {
                matches!(report.kind.as_str(), "invariant" | "structural" | "assert")
                    || temporal_trace(report)
            }
            _ => false,
        }
}

fn job_of<'j>(jobs: &'j [Job], report: &JobReport) -> Option<&'j Job> {
    jobs.iter().find(|job| {
        job.property == report.property
            && job.scenario == report.scenario
            && job.spec == report.spec
    })
}

fn expected_end(report: &JobReport) -> ReplayEnd {
    match (&report.actual, report.kind.as_str()) {
        (Actual::Deadlock, _) => ReplayEnd::Deadlock,
        (Actual::Witness, _) => ReplayEnd::Reach,
        (_, "structural") => ReplayEnd::Structural,
        (_, "assert") => ReplayEnd::Assert,
        (_, "temporal" | "refinement_fairness") => ReplayEnd::Temporal,
        (_, "refinement") => ReplayEnd::Refinement,
        _ if report.step => ReplayEnd::StepInvariant,
        _ => ReplayEnd::Invariant,
    }
}

fn replay_job(
    explorer: &Explorer<'_>,
    jobs: &[Job],
    report: &mut JobReport,
    mode: ModeText<'_>,
    named_invariants: &BTreeSet<&str>,
) {
    if !replayed(report) {
        return;
    }
    let trace = report
        .trace
        .as_ref()
        .expect("a replayed result has a trace");
    let job = job_of(jobs, report);
    if temporal_trace(report) {
        match job {
            Some(job) => match temporal_replay::replay(
                explorer,
                job,
                report,
                trace,
                named_invariants.contains(job.name.as_str()),
            ) {
                Ok(mark) => report.replay = Some(mark),
                Err(temporal_replay::Fault::FairnessBlocksFiniteStutter) => {
                    tlc_cannot_check(report, &job.property);
                }
                Err(temporal_replay::Fault::Invalid(fact)) => fail(report, fact, &mode(job)),
            },
            None => {
                report.replay = Some(temporal_replay::unchecked(
                    report,
                    trace,
                    "its job is not a job of the model".into(),
                ));
            }
        }
        return;
    }
    let result = match job {
        Some(job) => replay(explorer, job, report, trace),
        None => Err("its job is not a job of the model".into()),
    };
    safety_result(report, result, || {
        job.map_or_else(|| "mode not known".into(), mode)
    });
}

pub(in crate::explore) fn replay_stopped_always(
    original: &Explorer<'_>,
    job: &Job,
    report: &mut JobReport,
) {
    if report.actual != Actual::Counterexample || report.trace.is_none() {
        return;
    }
    let _scope = trace::ReplayScope::enter();
    let arena = super::switched_arena(DisabledOptimizations::all());
    let mut explorer = Explorer::unobserved(original.model, original.checked, &arena);
    super::apply_switches(&mut explorer, DisabledOptimizations::all());
    let body = search_setup::always_stop::body(&explorer, job);
    let mut safety = report.clone();
    safety.kind = "invariant".into();
    let trace = safety.trace.as_ref().unwrap();
    let result = if trace.end.is_some() {
        Err("a stopped always counterexample has a loop".into())
    } else {
        replay_facts::replay_with_expression(&explorer, job, &safety, trace, body)
    };
    safety_result(report, result, || "stopped state always".into());
}

fn safety_result(
    report: &mut JobReport,
    result: Result<ReplayEnd, String>,
    mode: impl FnOnce() -> String,
) {
    match result {
        Ok(end) => {
            report.replay = Some(ReplayMark {
                checked: true,
                steps: report.trace.as_ref().unwrap().steps.len().saturating_sub(1),
                fault: None,
                end,
                inductive: report.actual == Actual::NotInductive,
                path: None,
                property: None,
                fairness: None,
                not_checked: None,
                loop_step: None,
            });
        }
        Err(fact) => {
            fail(report, fact, &mode());
        }
    }
}

fn fail(report: &mut JobReport, fact: String, mode: &str) {
    let steps = report
        .trace
        .as_ref()
        .map_or(0, |trace| trace.steps.len().saturating_sub(1));
    report.error = Some(trace::replay_fault_error(
        &report.actual,
        &report.engine,
        mode,
        &fact,
    ));
    let extended = temporal_trace(report);
    report.replay = Some(ReplayMark {
        checked: false,
        steps,
        fault: Some(fact),
        end: expected_end(report),
        inductive: report.actual == Actual::NotInductive,
        path: extended.then_some(false),
        property: None,
        fairness: extended.then_some(false),
        not_checked: None,
        loop_step: None,
    });
    report.actual = Actual::ToolError;
    report.matched = false;
    report.reason = None;
}

#[cfg(test)]
#[path = "counterexample_replay_tests.rs"]
mod tests;

fn false_folded_constant_eventually(explorer: &Explorer<'_>, job: &Job) -> bool {
    let Some(root) = replay_facts::property_expression(explorer, job) else {
        return false;
    };
    let Ok(mut environment) = explorer.scenario_environment(&job.scenario) else {
        return false;
    };
    let mut roots = vec![root];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(root) = roots.pop() {
        if !seen.insert(root) {
            continue;
        }
        for id in explorer.model.reachable_expressions_from([root], []) {
            match explorer.model.expression(id).kind {
                ExprKind::Unary(Unary::Eventually, body) => {
                    let expression = explorer.model.expression(body);
                    if expression.effect.base == core::Level::Constant
                        && !matches!(expression.kind, ExprKind::Literal(core::Literal::Bool(_)))
                        && matches!(explorer.eval_bool(body, None, &mut environment), Ok(false))
                    {
                        return true;
                    }
                }
                ExprKind::Name(symbol) => {
                    if let Some(DefinitionKind::Value(value)) = explorer.definitions[symbol.0] {
                        roots.push(*value);
                    }
                }
                _ => {}
            }
        }
    }
    false
}

fn tlc_cannot_check(report: &mut JobReport, property: &str) {
    report.error = Some(format!(
        "TLC cannot check {property}: it contains eventually {{ P }} with a constant P that is not True or False. TLC 2.19 misjudges eventually over a constant, so Talia gives TLC P in its place; under the fairness of this spec TLC then shows no behavior that Talia can check. Check {property} with --engine native, or write P as True or False."
    ));
    report.actual = Actual::NotChecked;
    report.trace = None;
    report.replay = None;
    report.matched = false;
    report.reason = None;
}
