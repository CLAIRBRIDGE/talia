use super::*;

pub(in crate::explore) fn seals_log(graph: &Graph<'_>) -> bool {
    graph.error.is_none()
        && !graph.incomplete
        && !graph.timed_out
        && !graph.interrupted
        && graph.stopped_job.is_none()
}

fn finish_poll_states() -> usize {
    static VALUE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *VALUE.get_or_init(|| {
        crate::test_hook!("FINISH_POLL_STATES")
            .ok()
            .and_then(|value| value.parse().ok())
            .map_or(1 << 16, |states: usize| states.max(1))
    })
}

pub(in crate::explore) fn finish<'a>(
    explorer: &Explorer<'a>,
    graph: &mut Graph<'a>,
    needs_liveness: bool,
    stop: &dyn Fn() -> bool,
) -> bool {
    if !needs_liveness || !seals_log(graph) {
        return false;
    }
    let cut = finish_complete(explorer, graph, stop);
    crate::observe::engine_event(
        "liveness_finish",
        || serde_json::json!({ "states": graph.states.len(), "cut": cut }),
    );
    cut.is_some()
}

fn finish_complete<'a>(
    explorer: &Explorer<'a>,
    graph: &mut Graph<'a>,
    stop: &dyn Fn() -> bool,
) -> Option<&'static str> {
    if stop() {
        return Some("start");
    }
    let every = finish_poll_states();
    let mut polls = 0usize;
    let mut due = || {
        polls += 1;
        polls.is_multiple_of(every) && stop()
    };
    for state in 0..graph.adjacency.len() {
        if due() {
            return Some("rows");
        }
        if graph.constraint_stopped.contains(&state) {
            graph.adjacency[state].clear();
        } else {
            graph.adjacency[state].retain(|edge| {
                !graph
                    .constraint_stopped
                    .contains(&(graph.edges[*edge as usize].target as usize))
            });
        }
    }
    let first_stutter = graph.edge_ids();
    if let Some(atoms) = graph.liveness_atoms.as_mut()
        && atoms.finish(
            graph.states.len(),
            first_stutter,
            &graph.constraint_stopped,
            stop,
        )
    {
        return Some("log");
    }
    for state in 0..graph.states.len() {
        if due() {
            return Some("stutters");
        }
        if graph.constraint_stopped.contains(&state) {
            continue;
        }
        let edge_id = match id_limit::edge_id(graph.edge_ids()) {
            Ok(edge_id) => edge_id,
            Err(error) => {
                graph.error = Some(engine_error(explorer, error));
                return Some("edge limit");
            }
        };
        let row = GraphEdge {
            target: u32::try_from(state).expect("native state count exceeds u32"),
            transition: None,
            changes_state: false,
            changed_variables: vec![false; explorer.model.states.len()],
            fairness_instances: vec![],
            concrete_successor: None,
            permutation: 0,
        };
        if let Some(atoms) = graph.liveness_atoms.as_mut() {
            atoms.publish_edge(explorer, edge_id as usize, None, &row, &[], None);
        }
        if !graph.edge_rows_dropped {
            graph.adjacency[state].push(edge_id);
            graph.edges.push(row);
        }
    }
    if let Some(atoms) = graph.liveness_atoms.as_mut() {
        atoms.seal(graph.states.len());
    }
    None
}
