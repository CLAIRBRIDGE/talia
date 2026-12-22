use super::*;

pub(super) fn live<'g, 'a>(graph: &'g Graph<'a>) -> Option<&'g PreparedAtoms<'a>> {
    graph
        .liveness_atoms
        .as_ref()
        .filter(|prepared| prepared.is_ready())
}

fn no_rows(graph: &Graph<'_>) -> bool {
    if !graph.edge_rows_dropped {
        return false;
    }
    if let Some(prepared) = graph.liveness_atoms.as_ref() {
        prepared.read_failed(format!(
            "the edge rows were dropped and the log is not read: {}",
            prepared.not_ready().unwrap_or_default()
        ));
    }
    true
}

fn compare(graph: &Graph<'_>) -> bool {
    !graph.edges.is_empty() && prepared::cross_check()
}

pub(super) fn fault(graph: &Graph<'_>) -> Option<String> {
    graph
        .liveness_atoms
        .as_ref()
        .and_then(|prepared| prepared.read_fault())
}

pub(super) fn successors(graph: &Graph<'_>, state: u32, out: &mut Vec<(u32, u32)>) {
    let mut flagged = Vec::new();
    if successors_flagged(graph, state, &mut flagged) {
        out.clear();
        out.extend(flagged.iter().map(|(edge, target, _)| (*edge, *target)));
    } else if no_rows(graph) {
        out.clear();
    } else {
        rows_successors(graph, state, out);
    }
}

fn rows_successors(graph: &Graph<'_>, state: u32, out: &mut Vec<(u32, u32)>) {
    out.clear();
    out.extend(
        graph.adjacency[state as usize]
            .iter()
            .map(|edge| (*edge, graph.edges[*edge as usize].target)),
    );
}

pub(super) fn successors_flagged(
    graph: &Graph<'_>,
    state: u32,
    out: &mut Vec<(u32, u32, u64)>,
) -> bool {
    let Some(prepared) = live(graph) else {
        return false;
    };
    if let Err(error) = prepared.successors(state, out) {
        out.clear();
        prepared.read_failed(error);
        return true;
    }
    if compare(graph) {
        let mut expected = Vec::new();
        rows_successors(graph, state, &mut expected);
        let read: Vec<_> = out
            .iter()
            .map(|(edge, target, _)| (*edge, *target))
            .collect();
        assert_eq!(read, expected, "the edge log differs at state {state}");
    }
    true
}

pub(super) fn flags_take<'a>(
    graph: &Graph<'a>,
    edge: u32,
    flags: u64,
    condition: &FairCondition<'a>,
) -> bool {
    let read = taken(flags, condition);
    if compare(graph) {
        assert_eq!(
            read,
            components::row_matches(&graph.edges[edge as usize], condition),
            "the taken flag in the log differs at edge {edge}"
        );
    }
    read
}

fn row(graph: &Graph<'_>, edge: u32) -> (u32, Option<u32>) {
    let rows = || {
        let row = &graph.edges[edge as usize];
        (row.target, row.transition)
    };
    let Some(prepared) = live(graph) else {
        if no_rows(graph) {
            return (0, None);
        }
        return rows();
    };
    match prepared.edge_row(edge) {
        Ok(read) => {
            if compare(graph) {
                assert_eq!(read, rows(), "the edge column differs at edge {edge}");
            }
            read
        }
        Err(error) => {
            prepared.read_failed(error);
            (0, None)
        }
    }
}

pub(super) fn target(graph: &Graph<'_>, edge: u32) -> u32 {
    row(graph, edge).0
}

pub(super) fn label(graph: &Graph<'_>, edge: u32) -> Option<u32> {
    row(graph, edge).1
}

fn flags(prepared: &PreparedAtoms<'_>, edge: u32) -> u64 {
    prepared.edge_flags(edge).unwrap_or_else(|error| {
        prepared.read_failed(error);
        0
    })
}

pub(super) fn changes_state(graph: &Graph<'_>, edge: u32) -> bool {
    let Some(prepared) = live(graph) else {
        return !no_rows(graph) && graph.edges[edge as usize].changes_state;
    };
    let read = flags(prepared, edge) & 1 != 0;
    if compare(graph) {
        assert_eq!(
            read, graph.edges[edge as usize].changes_state,
            "the change flag differs at edge {edge}"
        );
    }
    read
}

pub(super) fn matches<'a>(graph: &Graph<'a>, edge: u32, condition: &FairCondition<'a>) -> bool {
    let Some(prepared) = live(graph) else {
        return !no_rows(graph) && components::row_matches(&graph.edges[edge as usize], condition);
    };
    let read = taken(flags(prepared, edge), condition);
    if compare(graph) {
        assert_eq!(
            read,
            components::row_matches(&graph.edges[edge as usize], condition),
            "the taken flag differs at edge {edge}"
        );
    }
    read
}

pub(super) fn taken(flags: u64, condition: &FairCondition<'_>) -> bool {
    flags & (1 << (1 + condition.position)) != 0
}

pub(super) fn enabled<'a>(graph: &Graph<'a>, state: u32, condition: &FairCondition<'a>) -> bool {
    let Some(prepared) = live(graph) else {
        return !no_rows(graph) && components::row_enabled(graph, state, condition);
    };
    let read = prepared
        .enabled(state, condition.position)
        .unwrap_or_else(|error| {
            prepared.read_failed(error);
            false
        });
    if compare(graph) {
        assert_eq!(
            read,
            components::row_enabled(graph, state, condition),
            "ENABLED differs at state {state}"
        );
    }
    read
}

pub(super) fn edge_count(graph: &Graph<'_>) -> usize {
    graph.edge_ids()
}
