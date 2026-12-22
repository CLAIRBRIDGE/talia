use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn append_annotated_edge<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    product: &Product<'a>,
    edge: u32,
    current_quotient: &mut u32,
    current_state: &mut State<'a>,
    coordinate: &mut BTreeMap<(SymbolId, usize), usize>,
    steps: &mut Vec<Step>,
    states: &mut Vec<BTreeMap<String, trace::Value>>,
) {
    let symmetry = graph.symmetry.as_ref().unwrap();
    let source_representative = graph_state(explorer, graph, *current_quotient as usize)
        .expect("annotated quotient source representative can be decoded");
    debug_assert_eq!(
        SymmetryGroup::permute_state(&source_representative, coordinate),
        *current_state
    );
    let system_edge = product.edges[edge as usize].system_edge;
    let graph_edge = graph.edge(system_edge);
    let target_representative = graph_state(explorer, graph, graph_edge.target as usize)
        .expect("annotated quotient target representative can be decoded");
    let decoded_target = SymmetryGroup::permute_state(
        &target_representative,
        symmetry.permutation(graph_edge.permutation),
    );
    let after = SymmetryGroup::permute_state(&decoded_target, coordinate);
    let transition = graph_edge
        .transition
        .map(|transition| &graph.labels[transition as usize]);
    debug_assert!(if transition.is_none() {
        after == *current_state
    } else {
        explorer
            .successors(&graph.scenario, current_state)
            .expect("lifted lasso source evaluates")
            .into_iter()
            .any(|candidate| candidate.successor == after)
    });
    let action = transition.map_or_else(
        || trace::Action {
            name: "stutter".into(),
            arguments: vec![],
            source: None,
        },
        |transition| trace::Action {
            name: transition.action_name(explorer).into(),
            arguments: transition
                .named_arguments(explorer)
                .map(|(name, value)| Argument {
                    name: name.into(),
                    value: trace_value(explorer, &SymmetryGroup::permute_value(value, coordinate)),
                })
                .collect(),
            source: Some((*transition.source).clone()),
        },
    );
    let mut changes = state_changes(explorer, Some(current_state), &after);
    let branch = transition.and_then(|transition| {
        super::annotate_changes(explorer.checked, &transition.edge, &mut changes)
    });
    steps.push(Step {
        fits: None,
        index: steps.len(),
        initial: false,
        action,
        branch,
        changes,
        mapped: super::mapped_state_values(explorer, &graph.scenario, &after)
            .ok()
            .flatten(),
    });
    *coordinate = symmetry.compose(coordinate, symmetry.permutation(graph_edge.permutation));
    *current_quotient = graph_edge.target;
    *current_state = after;
    states.push(state_values(explorer, current_state));
}

pub(super) fn append_edge<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    product: &Product<'a>,
    edge: u32,
    current_state: &mut u32,
    steps: &mut Vec<Step>,
    states: &mut Vec<BTreeMap<String, trace::Value>>,
) {
    let system_edge = product.edges[edge as usize].system_edge;
    let target = system::target(graph, system_edge);
    let before = graph_state(explorer, graph, *current_state as usize)
        .expect("stored native state can be reconstructed for liveness trace");
    let after = graph_state(explorer, graph, target as usize)
        .expect("stored native state can be reconstructed for liveness trace");
    let transition =
        system::label(graph, system_edge).map(|transition| &graph.labels[transition as usize]);
    let action = transition.map_or_else(
        || trace::Action {
            name: "stutter".into(),
            arguments: vec![],
            source: None,
        },
        |transition| trace::Action {
            name: transition.action_name(explorer).into(),
            arguments: transition
                .named_arguments(explorer)
                .map(|(name, value)| Argument {
                    name: name.into(),
                    value: trace_value(explorer, value),
                })
                .collect(),
            source: Some((*transition.source).clone()),
        },
    );
    let mut changes = state_changes(explorer, Some(&before), &after);
    let branch = transition.and_then(|transition| {
        super::annotate_changes(explorer.checked, &transition.edge, &mut changes)
    });
    steps.push(Step {
        fits: None,
        index: steps.len(),
        initial: false,
        action,
        branch,
        changes,
        mapped: super::mapped_state_values(explorer, &graph.scenario, &after)
            .ok()
            .flatten(),
    });
    *current_state = target;
    states.push(state_values(explorer, &after));
}

pub(super) fn state_values<'a>(
    explorer: &Explorer<'a>,
    state: &State<'a>,
) -> BTreeMap<String, trace::Value> {
    explorer
        .model
        .states
        .iter()
        .enumerate()
        .map(|(index, symbol)| {
            (
                explorer.model.symbol(*symbol).source_name.clone(),
                trace_value(explorer, &state.0[index]),
            )
        })
        .collect()
}
