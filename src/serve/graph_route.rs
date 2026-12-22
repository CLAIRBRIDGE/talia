use super::http::error_json;
use super::refinement::kept_graph;
use super::*;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct GraphRequest {
    #[serde(default)]
    scenario: Vec<String>,
    #[serde(default)]
    property: Vec<String>,
    run: Option<u64>,
    file: Option<bool>,
}

#[derive(Serialize)]
struct GraphState {
    id: usize,
    initial: bool,
    values: std::collections::BTreeMap<String, trace::Value>,
}

#[derive(Serialize)]
struct GraphTrace<'a> {
    job: String,
    states: &'a [Option<usize>],
    #[serde(rename = "loop", skip_serializing_if = "Option::is_none")]
    loop_start: Option<usize>,
}

#[derive(Serialize)]
struct TraceOmitted {
    job: String,
    reason: &'static str,
}

#[derive(Serialize)]
struct Answer<'a> {
    protocol: &'static str,
    limit_bytes: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    omitted: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    bytes: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    state_count: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reduced: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    states: Option<Vec<GraphState>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    edges: Option<Vec<(usize, usize, &'a str)>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    traces: Option<Vec<GraphTrace<'a>>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    traces_omitted: Vec<TraceOmitted>,
}

impl<'a> Answer<'a> {
    fn omitted(reason: &'a str, bytes: Option<usize>) -> Self {
        Self {
            protocol: PROTOCOL,
            limit_bytes: explore::REFINEMENT_FULL_LIMIT_BYTES,
            omitted: Some(reason),
            bytes,
            state_count: None,
            reduced: None,
            states: None,
            edges: None,
            traces: None,
            traces_omitted: Vec::new(),
        }
    }
}

pub(super) fn graph_json(cache: &RevisionCache, kept: &KeptResults, body: &str) -> (u16, String) {
    let text = if body.trim().is_empty() { "{}" } else { body };
    let request = match serde_json::from_str::<GraphRequest>(text) {
        Ok(request) => request,
        Err(error) => return (400, error_json(&format!("invalid graph request: {error}"))),
    };
    let snapshot = cache.snapshot();
    if let Some(run) = request.run
        && !kept.holds_run(snapshot.revision, run)
    {
        let message = format!(
            "the server no longer holds run {run}: the source changed or a newer check replaced \
             it; run the check again"
        );
        return (409, error_json(&message));
    }
    if request.file == Some(true) {
        return (200, json(&Answer::omitted("report_file", None)));
    }
    let (checked, _) = match compile_native(&snapshot) {
        Ok(compiled) => compiled,
        Err((_, message, _)) => return (422, error_json(&message)),
    };
    let selection = plan::SelectionRequest {
        scenario: request.scenario,
        property: request.property,
    };
    let Some((report, slot)) = kept.refinement(snapshot.revision, &selection, request.run) else {
        return (200, json(&Answer::omitted("not_run", None)));
    };
    if let Some(answer) = slot.lock().unwrap().get("graph") {
        return (200, answer.clone());
    }
    let answer = graph_answer(checked, &report);
    slot.lock().unwrap().insert("graph".into(), answer.clone());
    (200, answer)
}

pub(super) fn reduction(checked: &check::Checked, report: &trace::Report) -> Option<&'static str> {
    let symmetric = report.jobs.iter().any(|job| {
        job.symmetry
            .as_ref()
            .is_some_and(|symmetry| symmetry.not_applied.is_none())
    });
    if symmetric {
        return Some("symmetric");
    }
    let mut gated = trace::Report {
        graph: None,
        ..report.clone()
    };
    trace::apply_view_gate(&mut gated, checked, false, false);
    gated
        .jobs
        .iter()
        .any(|job| job.view.as_ref().is_some_and(|view| view.applied))
        .then_some("view")
}

pub(super) fn graph_answer(checked: &check::Checked, report: &trace::Report) -> String {
    let (graph, selected) = match kept_graph(report) {
        Ok(found) => found,
        Err(reason) => return json(&Answer::omitted(reason, None)),
    };
    let reduced = reduction(checked, report);
    let initial = graph
        .initial
        .iter()
        .copied()
        .collect::<std::collections::HashSet<_>>();
    let states = explore::graph_rows(graph)
        .into_iter()
        .enumerate()
        .map(|(id, values)| GraphState {
            id,
            initial: initial.contains(&id),
            values,
        })
        .collect::<Vec<_>>();
    let edges = graph
        .edges
        .iter()
        .map(|[from, to, action]| (*from, *to, graph.actions[*action].action.as_str()))
        .collect::<Vec<_>>();
    let mut traces = Vec::new();
    let mut traces_omitted = Vec::new();
    let shown = |job: &trace::JobReport| {
        report
            .names
            .display(job.index_name.as_deref().unwrap_or(&job.property))
            .to_owned()
    };
    for job in selected.iter().filter(|job| job.trace.is_some()) {
        let ids = graph
            .traces
            .iter()
            .find(|trace| trace.property == job.property && trace.scenario == job.scenario);
        match (reduced, ids) {
            (Some(_), _) => traces_omitted.push(TraceOmitted {
                job: shown(job),
                reason: "reduced",
            }),
            (None, None) => traces_omitted.push(TraceOmitted {
                job: shown(job),
                reason: "not_stored",
            }),
            (None, Some(ids)) => traces.push(GraphTrace {
                job: shown(job),
                states: &ids.states,
                loop_start: match job.trace.as_ref().and_then(|trace| trace.end.as_ref()) {
                    Some(trace::TraceEnd::Loop { step } | trace::TraceEnd::Stuttering { step }) => {
                        Some(*step)
                    }
                    _ => None,
                },
            }),
        }
    }
    let mut answer = Answer {
        protocol: PROTOCOL,
        limit_bytes: explore::REFINEMENT_FULL_LIMIT_BYTES,
        omitted: None,
        bytes: None,
        state_count: Some(graph.states.len()),
        reduced,
        states: Some(states),
        edges: Some(edges),
        traces: (reduced.is_none()).then_some(traces),
        traces_omitted,
    };
    let mut bytes = crate::budget::json_len(&answer);
    loop {
        answer.bytes = Some(bytes);
        let measured = crate::budget::json_len(&answer);
        if measured == bytes {
            break;
        }
        bytes = measured;
    }
    if bytes > explore::REFINEMENT_FULL_LIMIT_BYTES {
        return json(&Answer::omitted("too_large", Some(bytes)));
    }
    json(&answer)
}

#[cfg(test)]
#[path = "graph_sweep_tests.rs"]
mod sweep_tests;
#[cfg(test)]
#[path = "graph_route_tests.rs"]
mod tests;
