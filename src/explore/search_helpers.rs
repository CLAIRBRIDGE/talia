use super::*;

pub(in crate::explore) fn capture_state<'a>(
    explorer: &Explorer<'a>,
    graph: &mut Graph<'a>,
    encoded: &EncodedState,
    stopped: bool,
) {
    if let Some(capture) = graph
        .capture
        .as_mut()
        .filter(|capture| capture.collecting())
    {
        if stopped {
            capture.stopped_state();
        } else {
            capture.state(explorer, &encoded.decode_in(explorer));
        }
    }
}

pub(super) fn stopped_or_failed<'a>(
    mut graph: Graph<'a>,
    error: RuntimeError,
    phase: &str,
) -> Graph<'a> {
    if let Some(cause) = error.stop {
        cause.record(&mut graph);
        crate::observe::engine_event(
            "initial_stop",
            || serde_json::json!({ "scenario": graph.scenario, "phase": phase }),
        );
    } else {
        graph.error = Some(error);
    }
    graph
}

pub(in crate::explore) fn view_probe_for(
    explorer: &Explorer<'_>,
    jobs: &[Job],
    options: &Options,
    has_view: bool,
) -> bool {
    let unverified_view = has_view
        && crate::check::spec_view_safety(explorer.checked, &jobs[0].spec)
            .is_some_and(|view| !view.proved_safe());
    has_view && (unverified_view || options.probe_proved_safe_views)
}
