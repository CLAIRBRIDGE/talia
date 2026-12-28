use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Asker {
    Page,
    Agent {
        exact: bool,
        max_states: Option<u64>,
        deterministic: Option<bool>,
    },
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct CheckKey {
    pub graph: bool,
    pub decision_flow: bool,
    pub fingerprint_default: bool,
    pub max_states: Option<u64>,
    pub deterministic: bool,
}

impl Asker {
    fn key(self, engine: Engine, graph: bool) -> Result<CheckKey, &'static str> {
        let mut key = CheckKey {
            graph,
            ..Default::default()
        };
        if let Self::Agent {
            exact,
            max_states,
            deterministic,
        } = self
        {
            if engine != Engine::Native {
                if exact {
                    return Err("exact applies only to --engine native");
                }
                if max_states.is_some() {
                    return Err("max_states applies only to --engine native");
                }
                if deterministic.is_some() {
                    return Err("deterministic applies only to --engine native");
                }
            }
            key.fingerprint_default = !exact && engine == Engine::Native;
            key.max_states = max_states;
            key.deterministic = deterministic.unwrap_or_default();
        }
        Ok(key)
    }
}

#[cfg(test)]
pub(super) fn check_json_from_files(
    cache: &RevisionCache,
    body: &str,
    engine: Engine,
) -> (u16, String) {
    check_json_within(cache, &KeptResults::default(), body, engine, CHECK_TIMEOUT)
}

#[cfg(test)]
pub(super) fn check_json_within(
    cache: &RevisionCache,
    kept: &KeptResults,
    body: &str,
    engine: Engine,
    timeout: Duration,
) -> (u16, String) {
    check_json_limited(cache, kept, body, engine, (timeout, None), Asker::Page)
}

pub(super) fn check_json_limited(
    cache: &RevisionCache,
    kept: &KeptResults,
    body: &str,
    engine: Engine,
    (timeout, memory_mb): (Duration, Option<usize>),
    asker: Asker,
) -> (u16, String) {
    let selection = match check_selection(body) {
        Ok(selection) => selection,
        Err(error) => return check_error_json("request", &error, None, 400),
    };
    let mut key = match asker.key(engine, flag_requested(body, "graph")) {
        Ok(key) => key,
        Err(error) => return check_error_json("request", error, None, 400),
    };
    key.decision_flow =
        key.graph && engine == Engine::Native && flag_requested(body, "decision_flow");
    let snapshot = cache.snapshot();
    let (checked, compilation) = match snapshot.compiled() {
        Ok(value) => value,
        Err((stage, message, source)) => {
            return check_error_json(&stage, &message, source.as_ref(), 422);
        }
    };
    let graph_on_server = flag_requested(body, "graph_on_server");
    let (selection, graph, newest) = if flag_requested(body, "kept") {
        match kept.newest(snapshot.revision) {
            Some((selection, graph, found)) => (selection, graph, Some(found)),
            None => {
                return match kept.file_response(
                    snapshot.revision,
                    graph_on_server,
                    &snapshot.files(),
                ) {
                    Some(Ok(report)) => (200, report),
                    Some(Err(error)) => check_error_json("request", &error, None, 422),
                    None => (204, String::new()),
                };
            }
        }
    } else {
        (selection, key.graph, None)
    };
    let selected = match plan::select_jobs(checked, &compilation.artifacts.jobs, &selection) {
        Ok(selected) => selected,
        Err(error) => return check_error_json("request", &error, None, 422),
    };
    let agent_graph = matches!(asker, Asker::Agent { .. })
        && engine == Engine::Native
        && newest.is_none()
        && selected
            .selected
            .iter()
            .map(|job| job.scenario.as_str())
            .collect::<std::collections::BTreeSet<_>>()
            .len()
            <= 1;
    if agent_graph {
        key.graph = true;
        key.decision_flow = true;
    }
    let graph_on_server = graph_on_server || agent_graph;
    let graph = graph || agent_graph;
    let original = &compilation.artifacts;
    let artifacts = crate::artifact::Build {
        module: original.module.clone(),
        source: original.source.clone(),
        modules: original.modules.clone(),
        mappings: original.mappings.clone(),
        jobs: selected.selected,
        declarations: original.declarations.clone(),
        names: original.names.clone(),
        runtime_checks: original.runtime_checks.clone(),
        ranges: original.ranges.clone(),
        unforced: original.unforced.clone(),
        tlc_property_sites: original.tlc_property_sites.clone(),
    };
    let human = flag_requested(body, "human");
    let cached = newest.or_else(|| kept.find(snapshot.revision, &selection, key));
    let from_kept = cached.is_some();
    let mut held = cached.as_ref().map(|item| item.run);
    let mut decision_flow = cached.as_ref().and_then(|item| item.decision_flow.clone());
    let limits = (timeout, memory_mb);
    let mut result = match (cached, engine) {
        (Some(item), _) => Ok(item.report),
        (None, engine) => run_check(engine, compilation, checked, &artifacts, limits, key),
    };
    if let (Ok(report), false) = (&mut result, from_kept) {
        if key.decision_flow {
            decision_flow = decision::compact_with(checked, report, agent_graph);
        }
        held = kept.keep_result(
            snapshot.revision,
            &selection,
            key,
            report,
            decision_flow.clone(),
        );
    }
    match result {
        Ok(mut report) => {
            trace::apply_view_gate(&mut report, checked, false, false);
            report.include_selection(selected.summary, &selected.unselected, &[engine.name()]);
            if graph && matches!(engine, Engine::Tlc) {
                report.graph_omitted = Some("engine".into());
            }
            let graph_kept = held.filter(|_| graph_on_server && report.graph.take().is_some());
            let envelope = ReportEnvelope {
                preview: None,
                busy: Some(false),
                human,
                cached: from_kept,
                graph_kept,
                clauses: matches!(asker, Asker::Agent { .. }),
                decision_flow: decision_flow.as_deref(),
                report: &report,
            };
            (200, json(&envelope))
        }
        Err(error) => check_error_json("tool", &error, None, 500),
    }
}

fn run_check(
    engine: Engine,
    compilation: &backend::Compilation,
    checked: &check::Checked,
    artifacts: &crate::artifact::Build,
    (timeout, memory_mb): (Duration, Option<usize>),
    key: CheckKey,
) -> Result<trace::Report, String> {
    match engine {
        Engine::Native => {
            let _watch = memory_mb.map(crate::memory::watch_check);
            let (fingerprint, full_states_line) =
                explore::seen_mode(!key.fingerprint_default, checked, &artifacts.jobs);
            let budget = key
                .max_states
                .map(|n| crate::budget::Budget::new(Some(n), None))
                .transpose()?
                .map(Arc::new);
            let mut options = native_options(timeout, memory_mb, key.graph);
            if key.decision_flow {
                options.graph_limit = Some(decision::CAPTURE_LIMIT);
            }
            let mut report = explore::check_with_options(
                &compilation.source,
                checked,
                &artifacts.jobs,
                &explore::Options {
                    fingerprint,
                    budget,
                    deterministic: key.deterministic,
                    ..options
                },
                true,
            );
            report.clauses.extend(full_states_line);
            Ok(report)
        }
        Engine::Tlc => trace::check(artifacts, &compilation.source, checked, timeout, true),
    }
}

pub(super) fn native_options(
    timeout: Duration,
    memory_mb: Option<usize>,
    graph: bool,
) -> explore::Options {
    explore::Options {
        timeout: Some(timeout),
        memory_limit_mb: memory_mb,
        graph,
        ..Default::default()
    }
}

fn flag_requested(body: &str, field: &str) -> bool {
    serde_json::from_str::<serde_json::Value>(body)
        .ok()
        .and_then(|document| document.get(field)?.as_bool())
        .unwrap_or(false)
}

pub(super) const UNVERIFIED_VIEW_REFUSED: &str = "the workbench does not accept a result under an \
     unverified view; run `talia check --unverified-view --json > FILE` and show FILE with \
     `talia serve --report FILE`";

pub(super) fn check_selection(body: &str) -> Result<plan::SelectionRequest, String> {
    if body.trim().is_empty() {
        return Ok(plan::SelectionRequest::default());
    }
    let document = serde_json::from_str::<serde_json::Value>(body)
        .map_err(|error| format!("invalid check request JSON: {error}"))?;
    let object = document
        .as_object()
        .ok_or("check request must be a JSON object")?;
    for field in object.keys() {
        if field == "unverified_view" {
            return Err(UNVERIFIED_VIEW_REFUSED.into());
        }
        if !matches!(
            field.as_str(),
            "scenario"
                | "property"
                | "graph"
                | "human"
                | "kept"
                | "graph_on_server"
                | "decision_flow"
        ) {
            return Err(format!("unknown check request field {field:?}"));
        }
    }
    for field in ["graph", "human", "kept", "graph_on_server", "decision_flow"] {
        if object.get(field).is_some_and(|value| !value.is_boolean()) {
            return Err(format!("check request field {field:?} must be a boolean"));
        }
    }
    let strings = |field: &str| -> Result<Vec<String>, String> {
        let Some(value) = object.get(field) else {
            return Ok(Vec::new());
        };
        value
            .as_array()
            .ok_or_else(|| format!("check request field {field:?} must be an array of strings"))?
            .iter()
            .map(|value| {
                value.as_str().map(str::to_string).ok_or_else(|| {
                    format!("check request field {field:?} must be an array of strings")
                })
            })
            .collect()
    };
    Ok(plan::SelectionRequest {
        scenario: strings("scenario")?,
        property: strings("property")?,
    })
}

pub(super) fn report_envelope(
    report: &trace::Report,
    preview: Option<bool>,
    busy: Option<bool>,
    human: bool,
    cached: bool,
    graph_kept: Option<u64>,
) -> String {
    json(&ReportEnvelope {
        preview,
        busy,
        human,
        cached,
        graph_kept,
        clauses: false,
        decision_flow: None,
        report,
    })
}

pub(super) fn check_error_json(
    stage: &str,
    message: &str,
    span: Option<&crate::ast::Span>,
    status: u16,
) -> (u16, String) {
    (status, {
        #[derive(Serialize)]
        struct CheckError<'a> {
            protocol: &'static str,
            format: &'static str,
            busy: bool,
            jobs: [(); 0],
            warnings: [(); 0],
            diagnostics: [Diagnostic<'a>; 1],
        }
        json(&CheckError {
            protocol: PROTOCOL,
            format: "talia-check-v1",
            busy: false,
            jobs: [],
            warnings: [],
            diagnostics: [diagnostic(stage, message, span)],
        })
    })
}

pub(super) fn diagnostic<'a>(
    stage: &'a str,
    message: &'a str,
    source: Option<&'a crate::ast::Span>,
) -> Diagnostic<'a> {
    Diagnostic {
        stage,
        message,
        source,
    }
}

pub(super) fn compile_native(
    snapshot: &Snapshot,
) -> Result<(&check::Checked, &backend::core::Model), (String, String, Option<crate::ast::Span>)> {
    let (checked, compilation) = snapshot.compiled()?;
    Ok((checked, &compilation.source))
}
