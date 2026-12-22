use super::http::error_json;
use super::*;
use crate::artifact;
use std::collections::BTreeSet;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RefinementRequest {
    #[serde(default)]
    scenario: Vec<String>,
    #[serde(default)]
    property: Vec<String>,
    run: Option<u64>,
    file: Option<bool>,
    instance: String,
}

#[derive(Serialize)]
struct Answer<'a> {
    protocol: &'static str,
    instance: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    omitted: Option<&'a str>,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    view: Option<explore::RefinementView>,
}

fn omitted(instance: &str, reason: &str) -> String {
    json(&Answer {
        protocol: PROTOCOL,
        instance,
        omitted: Some(reason),
        view: None,
    })
}

pub(super) fn refines_json(
    checked: &check::Checked,
    model: &backend::core::Model,
    texts: &[(&str, &str)],
) -> serde_json::Value {
    let Ok(jobs) = plan::jobs(checked) else {
        return serde_json::Value::Array(vec![]);
    };
    let clauses = explore::refinement_clauses(model, checked, &jobs);
    clauses
        .into_iter()
        .map(|clause| {
            let maps = clause
                .maps
                .iter()
                .map(|map| {
                    let text = texts
                        .iter()
                        .find(|(name, _)| *name == map.source.file)
                        .and_then(|(_, text)| text.get(map.source.start..map.source.end));
                    serde_json::json!({
                        "state": map.state,
                        "text": text,
                        "source": {
                            "file": map.source.file,
                            "line": map.source.line,
                            "column": map.source.column,
                        },
                    })
                })
                .collect::<Vec<_>>();
            serde_json::json!({
                "spec": clause.spec,
                "instance": clause.instance,
                "reference": clause.reference,
                "indexed": clause.indexed,
                "maps": maps,
                "job": clause.job,
            })
        })
        .collect()
}

pub(super) fn refinement_json(
    cache: &RevisionCache,
    kept: &KeptResults,
    body: &str,
) -> (u16, String) {
    let request = match serde_json::from_str::<RefinementRequest>(body) {
        Ok(request) => request,
        Err(error) => {
            return (
                400,
                error_json(&format!("invalid refinement request: {error}")),
            );
        }
    };
    let snapshot = cache.snapshot();
    let (checked, model) = match compile_native(&snapshot) {
        Ok(compiled) => compiled,
        Err((_, message, _)) => return (422, error_json(&message)),
    };
    let jobs = match plan::jobs(checked) {
        Ok(jobs) => jobs,
        Err(error) => return (422, error_json(&error.message)),
    };
    let names = &checked.names;
    let clause_jobs = jobs
        .iter()
        .filter(|job| {
            job.kind == "refinement"
                && job.refinement.as_ref().is_some_and(|refinement| {
                    names.display(&refinement.instance) == request.instance
                })
        })
        .collect::<Vec<_>>();
    if clause_jobs.is_empty() {
        let message = format!(
            "no refines clause names the instance {:?}",
            request.instance
        );
        return (422, error_json(&message));
    }
    if let Some(run) = request.run
        && !kept.holds_run(snapshot.revision, run)
    {
        let message = format!(
            "the server no longer holds run {run}: the source changed or a newer check replaced \
             it; run the check again"
        );
        return (409, error_json(&message));
    }
    let instance = request.instance.as_str();
    if request.file == Some(true) {
        return (200, omitted(instance, "report_file"));
    }
    let selection = plan::SelectionRequest {
        scenario: request.scenario,
        property: request.property,
    };
    let Some((report, slot)) = kept.refinement(snapshot.revision, &selection, request.run) else {
        return (200, omitted(instance, "not_run"));
    };
    let key = format!("refinement:{instance}");
    if let Some(answer) = slot.lock().unwrap().get(&key) {
        return (200, answer.clone());
    }
    let answer = answer(checked, model, &clause_jobs, &report, instance);
    slot.lock().unwrap().insert(key, answer.clone());
    (200, answer)
}

pub(super) fn kept_graph(
    report: &trace::Report,
) -> Result<(&crate::budget::Graph, Vec<&trace::JobReport>), &str> {
    let selected = report
        .jobs
        .iter()
        .filter(|job| job.reason.as_deref() != Some("not selected"))
        .collect::<Vec<_>>();
    let scenarios = selected
        .iter()
        .map(|job| job.scenario.as_str())
        .collect::<BTreeSet<_>>();
    if scenarios.len() > 1 {
        return Err("scenarios");
    }
    let specs = selected
        .iter()
        .map(|job| job.spec.as_str())
        .collect::<BTreeSet<_>>();
    if specs.len() > 1 {
        return Err("specs");
    }
    if selected.iter().any(|job| job.engine != "native") {
        return Err("engine");
    }
    let Some(graph) = &report.graph else {
        return Err(report.graph_omitted.as_deref().unwrap_or("not_requested"));
    };
    Ok((graph, selected))
}

fn answer(
    checked: &check::Checked,
    model: &backend::core::Model,
    clause_jobs: &[&artifact::Job],
    report: &trace::Report,
    instance: &str,
) -> String {
    let names = &checked.names;
    let (graph, selected) = match kept_graph(report) {
        Ok(found) => found,
        Err(reason) => return omitted(instance, reason),
    };
    let Some((job, reported)) = clause_jobs.iter().find_map(|job| {
        let property = names.display(&job.property);
        let scenario = names.display(&job.scenario);
        selected
            .iter()
            .find(|reported| reported.property == property && reported.scenario == scenario)
            .map(|reported| (*job, *reported))
    }) else {
        return omitted(instance, "not_run");
    };
    if explore::refinement_indexed(checked, job) {
        return omitted(instance, "indexed");
    }
    if selected.iter().any(|reported| {
        reported
            .symmetry
            .as_ref()
            .is_some_and(|symmetry| symmetry.not_applied.is_none())
    }) {
        return omitted(instance, "symmetric");
    }
    let mut gated = trace::Report {
        graph: None,
        ..report.clone()
    };
    trace::apply_view_gate(&mut gated, checked, false, false);
    if gated.jobs.iter().any(|reported| {
        reported
            .view
            .as_ref()
            .is_some_and(|view| view.applied && view.state != trace::ViewState::ProvedSafe)
    }) {
        return omitted(instance, "unproved_view");
    }
    let trace = (reported.actual == trace::Actual::Counterexample)
        .then_some(reported.trace.as_ref())
        .flatten();
    view_answer(checked, model, job, graph, trace, instance)
}

fn view_answer(
    checked: &check::Checked,
    model: &backend::core::Model,
    job: &artifact::Job,
    graph: &crate::budget::Graph,
    trace: Option<&trace::Trace>,
    instance: &str,
) -> String {
    match explore::refinement_view(model, checked, job, graph, trace) {
        Ok(view)
            if view.form == "counts"
                && crate::budget::json_len(&view) > explore::REFINEMENT_COUNTS_LIMIT_BYTES =>
        {
            omitted(instance, "too_many_groups")
        }
        Ok(view) => json(&Answer {
            protocol: PROTOCOL,
            instance,
            omitted: None,
            view: Some(view),
        }),
        Err(error) => json(&serde_json::json!({
            "protocol": PROTOCOL,
            "instance": instance,
            "error": error,
        })),
    }
}

#[cfg(test)]
#[path = "refinement_engine_tests.rs"]
mod engine_tests;
#[cfg(test)]
#[path = "refinement_sweep_tests.rs"]
mod sweep_tests;
#[cfg(test)]
#[path = "refinement_tests.rs"]
mod tests;
