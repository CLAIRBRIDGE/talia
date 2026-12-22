mod encode;
mod job_log;
mod model_refusal;
pub(crate) use model_refusal::inductive_model_refusal;
pub mod solver;
mod specialize;
pub(crate) mod stop;
pub use stop::{TextStop, apalache_text, text_stop, with_cli_limits};
mod structural_errors;

use crate::{artifact::Job, backend::core, check::Checked, trace};
use std::{fs, path::Path, time::Duration};

pub const DEFAULT_MEMORY_LIMIT_MB: usize = 8 * 1024;

#[doc(hidden)]
pub fn evaluate_constant(
    model: &core::Model,
    checked: &Checked,
    scenario: &str,
    name: &str,
) -> Result<trace::Value, String> {
    encode::evaluate_constant(model, checked, scenario, name)
}

pub fn check(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    length: usize,
    timeout: Duration,
    memory_limit_mb: usize,
    save_smt: Option<&Path>,
) -> trace::Report {
    check_with_mode(
        model,
        checked,
        jobs,
        Some(length),
        timeout,
        memory_limit_mb,
        save_smt,
    )
}

pub fn check_inductive(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    timeout: Duration,
    memory_limit_mb: usize,
    save_smt: Option<&Path>,
) -> trace::Report {
    check_with_mode(
        model,
        checked,
        jobs,
        None,
        timeout,
        memory_limit_mb,
        save_smt,
    )
}

fn check_with_mode(
    model: &core::Model,
    checked: &Checked,
    jobs: &[Job],
    length: Option<usize>,
    timeout: Duration,
    memory_limit_mb: usize,
    save_smt: Option<&Path>,
) -> trace::Report {
    if let Some(power) = model_refusal::non_constant_power(model) {
        let error = power.origin.error(model_refusal::POWER_REFUSAL);
        return report_error(checked, jobs, length, &error.to_string());
    }
    let source_model = model;
    let mut specialized = specialize::generics(model);
    if length.is_some() {
        crate::backend::bounded_cases::prune_invariant_arms(&mut specialized, checked);
    }
    let model = &specialized;
    let mut bound_profile = crate::observe::span("symbolic-list-bounds");
    let list_bounds = match crate::backend::list_bounds::analyze(model, length) {
        Ok(bounds) => bounds,
        Err(error) => {
            let error = error.span.error(format!(
                "not supported on the symbolic engine (Z3) yet: cannot compute the longest length of {}: {}",
                error.name, error.reason
            ));
            return report_error(checked, jobs, length, &error.to_string());
        }
    };
    if let Some(profile) = &mut bound_profile {
        profile.count("capacity", list_bounds.capacity as u64);
    }
    drop(bound_profile);
    if let Some(directory) = save_smt
        && let Err(error) = fs::create_dir_all(directory)
    {
        return report_error(
            checked,
            jobs,
            length,
            &format!("cannot create {}: {error}", directory.display()),
        );
    }
    let backend = match solver::Backend::configured() {
        Ok(backend) => backend,
        Err(error) => return report_error(checked, jobs, length, &error),
    };
    let mut preparation = encode::Preparation::new(model, checked, &list_bounds);
    let mut reports = Vec::with_capacity(jobs.len());
    let mut coverage = structural_errors::Coverage::for_jobs(jobs, length);
    let mut range_warning: Option<trace::Warning> = None;
    crate::memory::symbolic_growth_for_test("prepare");
    for (index, job) in jobs.iter().enumerate() {
        if index == 1 {
            crate::memory::symbolic_growth_for_test("between_jobs");
        }
        if trace::interrupted() {
            reports.extend(stopped_jobs(None, &jobs[index..], length));
            break;
        }
        if stop::deadline_reached(stop::run_deadline()) {
            reports.extend(jobs[index..].iter().map(|job| {
                job_report(
                    job,
                    length,
                    trace::Actual::Timeout,
                    None,
                    Some(stop::RUN_TIMEOUT.into()),
                )
            }));
            break;
        }
        let save = save_smt.map(|directory| directory.join(format!("{}.smt2", job.name)));
        let _window = stop::job_window(timeout);
        crate::observe::engine_event("symbolic_job", || {
            serde_json::json!({
                "property": job.property,
                "kind": job.kind,
                "scenario": job.scenario,
            })
        });
        let _end = job_log::JobEnd::start(job);
        let _phase = crate::observe::span(match job.kind.as_str() {
            "structural" => "symbolic_structural",
            "temporal" | "refinement_fairness" => "symbolic_temporal",
            _ => "symbolic_safety",
        });
        if matches!(job.kind.as_str(), "temporal" | "refinement_fairness") {
            let Some(length) = length else {
                reports.push(job_report(
                    job,
                    length,
                    trace::Actual::ToolError,
                    None,
                    Some(
                        job.span
                            .error("--inductive requires an invariant property")
                            .to_string(),
                    ),
                ));
                continue;
            };
            let result = if job.kind == "temporal" {
                encode::check_temporal_job(
                    &mut preparation,
                    job,
                    length,
                    timeout,
                    memory_limit_mb,
                    &backend,
                    save.as_deref(),
                )
            } else {
                encode::check_refinement_fairness_job(
                    &mut preparation,
                    job,
                    length,
                    timeout,
                    memory_limit_mb,
                    &backend,
                    save.as_deref(),
                )
            };
            if trace::interrupted() {
                reports.extend(stopped_jobs(Some(job), &jobs[index + 1..], Some(length)));
                break;
            }
            if stop::timed_out() || result.as_ref().is_err_and(|error| stop::is_timeout(error)) {
                reports.push(encoding_timeout(job, Some(length), timeout));
                continue;
            }
            reports.push(match result {
                Ok(encode::TemporalResult {
                    result,
                    states,
                    tautology,
                    stopped_not_checked,
                }) => {
                    if range_warning.is_none() {
                        range_warning = result.warnings.into_iter().next();
                    }
                    let diagnosis = (job.kind == "temporal")
                        .then(|| result.trace.as_ref().zip(states))
                        .flatten()
                        .and_then(|(trace, states)| {
                            liveness_diagnosis(source_model, checked, job, trace, states)
                        });
                    let mut report =
                        job_report(job, Some(length), result.actual, result.trace, result.error);
                    report.diagnosis = diagnosis;
                    if tautology {
                        report.reason = Some(trace::TAUTOLOGY_REASON.into());
                    } else if stopped_not_checked && report.actual == trace::Actual::BoundedHolds {
                        report.reason = Some(trace::STOPPED_NOT_CHECKED_REASON.into());
                    }
                    report
                }
                Err(error) => failed_job(job, Some(length), error),
            });
            continue;
        }
        let result = match length {
            Some(length) => encode::check_job(
                &mut preparation,
                job,
                length,
                timeout,
                memory_limit_mb,
                &backend,
                save.as_deref(),
                coverage[index].as_mut(),
            ),
            None if job.step => Err(job
                .span
                .error("--inductive is available only for state invariants")
                .to_string()),
            None if job.kind != "invariant" => Err(job
                .span
                .error("--inductive requires an invariant property")
                .to_string()),
            None => encode::check_inductive_job(
                &mut preparation,
                job,
                timeout,
                memory_limit_mb,
                &backend,
                save.as_deref(),
            ),
        };
        let has_early_verdict = coverage[index].is_some()
            && result.as_ref().is_ok_and(|result| {
                matches!(
                    result.actual,
                    trace::Actual::Witness | trace::Actual::Counterexample
                )
            });
        if trace::interrupted() && !has_early_verdict {
            reports.extend(stopped_jobs(Some(job), &jobs[index + 1..], length));
            break;
        }
        if (stop::timed_out() || result.as_ref().is_err_and(|error| stop::is_timeout(error)))
            && !has_early_verdict
        {
            reports.push(encoding_timeout(job, length, timeout));
            continue;
        }
        reports.push(match result {
            Ok(result) => {
                if range_warning.is_none() {
                    range_warning = result.warnings.into_iter().next();
                }
                job_report(job, length, result.actual, result.trace, result.error)
            }
            Err(error) => failed_job(job, length, error),
        });
    }
    structural_errors::reflect(&mut reports, &coverage);
    let mut warnings = trace::fairness_warnings(checked);
    warnings.extend(range_warning);
    let mut report = trace::Report {
        stopped: None,
        jobs: reports,
        warnings,
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: checked.names.clone(),
        clauses: bounded_clause_lines(jobs, checked),
    };
    let mode = |_: &Job| length.map_or_else(|| "--inductive".into(), |n| format!("length {n}"));
    crate::explore::replay_traces(source_model, checked, jobs, &mut report, &mode);
    crate::explore::name_indexed_jobs(model, checked, &mut report);
    crate::explore::check_index_names(checked, jobs, &mut report, &mode);
    report
}

fn liveness_diagnosis(
    model: &core::Model,
    checked: &Checked,
    job: &Job,
    trace: &trace::Trace,
    states: Vec<std::collections::BTreeMap<String, trace::Value>>,
) -> Option<trace::Diagnosis> {
    if trace::stuttering_is_allowed(checked, &job.spec, trace) {
        return None;
    }
    trace::stuttering_without_fairness(checked, &job.spec, trace).or_else(|| {
        trace::diagnose_liveness(
            model,
            checked,
            &job.scenario,
            &job.spec,
            &trace::DecodedTrace {
                trace: trace.clone(),
                states,
            },
        )
    })
}

fn job_report(
    job: &Job,
    length: Option<usize>,
    actual: trace::Actual,
    trace: Option<trace::Trace>,
    error: Option<String>,
) -> trace::JobReport {
    let expected = format!("{:?}", job.expected);
    trace::JobReport {
        property: job.property.clone(),
        kind: job.kind.clone(),
        scenario: job.scenario.clone(),
        spec: job.spec.clone(),
        step: job.step,
        source: job.span.clone(),
        matched: actual.name() == expected
            || (actual == trace::Actual::InductiveHolds && expected == "Holds"),
        expected,
        actual,
        states: None,
        trace,
        error,
        reason: None,
        engine: "symbolic".into(),
        bound: length,
        transitions: None,
        transitions_by_site: vec![],
        diagnosis: None,
        depends_on: vec![],
        incomplete: None,
        dependency_note: None,
        symmetry: trace::symmetry_report(job, "symbolic", None),
        view: None,
        index_name: None,
        index_results: vec![],
        replay: None,
    }
}

fn failed_job(job: &Job, length: Option<usize>, error: String) -> trace::JobReport {
    let actual = if encode::is_inconclusive(&error) {
        trace::Actual::Timeout
    } else {
        trace::Actual::ToolError
    };
    job_report(job, length, actual, None, Some(error))
}

fn stopped_jobs(ran: Option<&Job>, rest: &[Job], length: Option<usize>) -> Vec<trace::JobReport> {
    let memory = trace::native_stop_reason() == trace::MEMORY_STOP_REASON;
    let error = if memory {
        trace::native_stop_error()
    } else {
        solver::interrupted_error()
    };
    let mut reports = Vec::with_capacity(rest.len() + 1);
    if let Some(job) = ran {
        stop_event(&job.property, trace::native_stop_reason());
        let mut report = job_report(
            job,
            length,
            trace::Actual::ToolError,
            None,
            Some(error.clone()),
        );
        report.reason = Some(trace::native_stop_reason().into());
        reports.push(report);
    }
    for mut report in trace::interrupted_jobs(rest, "symbolic", length) {
        if memory {
            report.error = Some(error.clone());
            report.reason = Some(trace::MEMORY_STOP_REASON.into());
        }
        reports.push(report);
    }
    reports
}

fn encoding_timeout(job: &Job, length: Option<usize>, timeout: Duration) -> trace::JobReport {
    stop_event(&job.property, "timeout");
    job_report(
        job,
        length,
        trace::Actual::Timeout,
        None,
        Some(stop::timeout_message(timeout)),
    )
}

fn stop_event(property: &str, reason: &str) {
    crate::observe::engine_event(
        "symbolic_stop",
        || serde_json::json!({ "property": property, "reason": reason }),
    );
}

fn report_error(
    checked: &Checked,
    jobs: &[Job],
    length: Option<usize>,
    error: &str,
) -> trace::Report {
    let mut report = trace::Report {
        stopped: None,
        jobs: jobs
            .iter()
            .map(|job| {
                job_report(
                    job,
                    length,
                    trace::Actual::ToolError,
                    None,
                    Some(error.into()),
                )
            })
            .collect(),
        warnings: trace::fairness_warnings(checked),
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: checked.names.clone(),
        clauses: vec![],
    };
    report.join_indexed_reaches(&|_| None);
    report
}

fn bounded_clause_lines(jobs: &[Job], checked: &Checked) -> Vec<String> {
    let views = jobs
        .iter()
        .filter_map(|job| job.view.clone())
        .collect::<std::collections::BTreeSet<_>>();
    views
        .into_iter()
        .map(|view| {
            format!(
                "view {}: not applied (bounded search does not merge states)",
                checked.names.display(&view)
            )
        })
        .collect()
}
