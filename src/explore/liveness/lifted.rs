use super::*;
use crate::explore::worker_panic::LockAny;

#[allow(clippy::too_many_arguments)]
pub(super) fn add_lifted_vertex<'a>(
    product: &mut Product<'a>,
    coordinates: &mut Vec<BTreeMap<(SymbolId, usize), usize>>,
    ids: &mut HashMap<(u32, BTreeMap<(SymbolId, usize), usize>), u32>,
    queue: &mut VecDeque<u32>,
    state: u32,
    coordinate: BTreeMap<(SymbolId, usize), usize>,
    parent: Option<(u32, u32)>,
    distance: u32,
) -> Result<u32, String> {
    let id = crate::explore::id_limit::product_vertex_id(product.vertices.len())?;
    ids.insert((state, coordinate.clone()), id);
    product.vertices.push(ProductVertex {
        state,
        automaton: 0,
        index: None,
    });
    coordinates.push(coordinate);
    product.adjacency.push(vec![]);
    product.parents.push(parent);
    product.distances.push(distance);
    queue.push_back(id);
    Ok(id)
}

pub(super) fn lifted_state<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    product: &Product<'a>,
    coordinates: &[BTreeMap<(SymbolId, usize), usize>],
    vertex: u32,
) -> Result<State<'a>, RuntimeError> {
    let representative = super::graph_state(
        explorer,
        graph,
        product.vertices[vertex as usize].state as usize,
    )?;
    Ok(SymmetryGroup::permute_state(
        &representative,
        &coordinates[vertex as usize],
    ))
}

pub(super) fn lifted_refinement_guard_enabled<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    product: &Product<'a>,
    coordinates: &[BTreeMap<(SymbolId, usize), usize>],
    vertex: u32,
    condition: &RefinementFairCondition<'a>,
) -> Result<bool, RuntimeError> {
    let state = lifted_state(explorer, graph, product, coordinates, vertex)?;
    let mut environment = explorer.scenario_environment(&graph.scenario)?;
    for (parameter, argument) in condition.guard_parameters.iter().zip(&condition.arguments) {
        environment[parameter.0] = Some(*argument);
    }
    explorer.eval_bool(condition.guard, Some(&state), &mut environment)
}

pub(super) fn lifted_refinement_edge_matches<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    product: &Product<'a>,
    coordinates: &[BTreeMap<(SymbolId, usize), usize>],
    source: u32,
    edge: u32,
    condition: &RefinementFairCondition<'a>,
) -> Result<bool, RuntimeError> {
    let before = lifted_state(explorer, graph, product, coordinates, source)?;
    let after = lifted_state(
        explorer,
        graph,
        product,
        coordinates,
        product.edges[edge as usize].target,
    )?;
    let mut environment = explorer.scenario_environment(&graph.scenario)?;
    for (parameter, argument) in condition.parameters.iter().zip(&condition.arguments) {
        environment[parameter.0] = Some(*argument);
    }
    explorer.eval_step_bool(condition.action, &before, &after, &mut environment)
}

pub(super) fn timed_out<'a>(graph: &Graph<'a>) -> bool {
    timed_out_parts(
        graph.deadline,
        &graph.liveness_deadline,
        graph.liveness_poll,
    )
}

pub(super) fn timed_out_parts(
    deadline: Option<Instant>,
    cell: &std::sync::OnceLock<Option<crate::budget::DeadlineFlag>>,
    poll: bool,
) -> bool {
    crate::trace::interrupted()
        || deadline.is_some_and(|deadline| {
            let flag = cell.get_or_init(|| {
                poll.then(|| crate::budget::DeadlineFlag::new(deadline))
                    .flatten()
            });
            match flag {
                Some(flag) => flag.reached(),
                None => Instant::now() >= deadline,
            }
        })
}

pub(super) fn timeout() -> LivenessResult {
    LivenessResult {
        actual: Actual::Timeout,
        trace: None,
        diagnosis: None,
        depends_on: vec![],
        dependency_note: None,
        error: Some("native liveness checking timed out".into()),
        reason: None,
    }
}

pub(super) fn unsupported(reason: &str) -> LivenessResult {
    LivenessResult {
        actual: Actual::NotChecked,
        trace: None,
        diagnosis: None,
        depends_on: vec![],
        dependency_note: None,
        error: Some(reason.into()),
        reason: None,
    }
}

pub(super) fn body_failed(graph: &Graph<'_>, error: RuntimeError) -> LivenessResult {
    failed(record_body_fault(graph, error))
}

pub(super) fn record_body_fault(graph: &Graph<'_>, error: RuntimeError) -> String {
    let text = error.to_string();
    let mut fault = graph.body_fault.lock_any();
    if fault.is_none() {
        *fault = Some(error);
    }
    text
}

pub(super) fn failed(error: String) -> LivenessResult {
    LivenessResult {
        actual: Actual::ToolError,
        trace: None,
        diagnosis: None,
        depends_on: vec![],
        dependency_note: None,
        error: Some(error),
        reason: None,
    }
}
