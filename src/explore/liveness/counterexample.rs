use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn counterexample_trace<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    product: &Product<'a>,
    spec: &str,
    observer: Option<&view_trace::Observer<'_, '_, 'a>>,
    start: u32,
    prefix: &[u32],
    cycle: &[u32],
) -> Counterexample {
    if graph.symmetry.is_some() {
        return annotated_counterexample_trace(explorer, graph, product, start, prefix, cycle);
    }
    let initial_vertex = prefix.first().map_or(start, |edge| {
        let target = product.edges[*edge as usize].target;
        product.parents[target as usize].unwrap().0
    });
    let initial_state = product.vertices[initial_vertex as usize].state;
    let decoded_initial = graph_state(explorer, graph, initial_state as usize)
        .expect("stored native initial state can be reconstructed for liveness trace");
    let mut steps = vec![Step {
        fits: None,
        index: 0,
        initial: true,
        action: trace::Action {
            name: "init".into(),
            arguments: vec![],
            source: explorer
                .model
                .symbols
                .iter()
                .position(|symbol| symbol.source_name == "init")
                .map(SymbolId)
                .map(|symbol| explorer.model.symbol(symbol).origin.clone()),
        },
        branch: None,
        changes: state_changes(explorer, None, &decoded_initial),
        mapped: super::mapped_state_values(explorer, &graph.scenario, &decoded_initial)
            .ok()
            .flatten(),
    }];
    let mut states = vec![state_values(explorer, &decoded_initial)];
    if tlc_view_rule::applies(graph) {
        return view_trace::replay(
            explorer,
            graph,
            product,
            spec,
            observer,
            (steps, states),
            initial_state,
            prefix,
            cycle,
        );
    }
    let mut current_state = initial_state;
    let mut stored = graph
        .capture
        .is_some()
        .then(|| vec![Some(initial_state as usize)]);
    for edge in prefix {
        append_edge(
            explorer,
            graph,
            product,
            *edge,
            &mut current_state,
            &mut steps,
            &mut states,
        );
        if let Some(stored) = stored.as_mut() {
            stored.push(Some(current_state as usize));
        }
    }
    let loop_step = steps.len() - 1;
    let stuttering = cycle.iter().all(|edge| {
        let system = product.edges[*edge as usize].system_edge;
        !system::changes_state(graph, system)
    });
    let end = if stuttering {
        TraceEnd::Stuttering { step: loop_step }
    } else {
        for edge in cycle {
            append_edge(
                explorer,
                graph,
                product,
                *edge,
                &mut current_state,
                &mut steps,
                &mut states,
            );
            if let Some(stored) = stored.as_mut() {
                stored.push(Some(current_state as usize));
            }
        }
        TraceEnd::Loop { step: loop_step }
    };
    Counterexample {
        trace: Trace {
            steps,
            end: Some(end),
            stored: trace::StoredStates(stored),
        },
        states,
    }
}

pub(super) fn annotated_counterexample_trace<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    product: &Product<'a>,
    start: u32,
    prefix: &[u32],
    cycle: &[u32],
) -> Counterexample {
    let symmetry = graph.symmetry.as_ref().unwrap();
    let initial_vertex = prefix.first().map_or(start, |edge| {
        let target = product.edges[*edge as usize].target;
        product.parents[target as usize].unwrap().0
    });
    let initial_state_id = product.vertices[initial_vertex as usize].state;
    let initial = graph_state(explorer, graph, initial_state_id as usize)
        .expect("annotated quotient initial representative can be decoded");
    let mut steps = vec![Step {
        fits: None,
        index: 0,
        initial: true,
        action: trace::Action {
            name: "init".into(),
            arguments: vec![],
            source: explorer
                .model
                .symbols
                .iter()
                .position(|symbol| symbol.source_name == "init")
                .map(SymbolId)
                .map(|symbol| explorer.model.symbol(symbol).origin.clone()),
        },
        branch: None,
        changes: state_changes(explorer, None, &initial),
        mapped: super::mapped_state_values(explorer, &graph.scenario, &initial)
            .ok()
            .flatten(),
    }];
    let mut states = vec![state_values(explorer, &initial)];
    let mut current_state = initial;
    let mut current_quotient = initial_state_id;
    let mut coordinate = symmetry.identity();
    for edge in prefix {
        append_annotated_edge(
            explorer,
            graph,
            product,
            *edge,
            &mut current_quotient,
            &mut current_state,
            &mut coordinate,
            &mut steps,
            &mut states,
        );
    }
    let loop_step = steps.len() - 1;
    let loop_state = current_state.clone();
    let loop_coordinate = coordinate.clone();
    let stuttering = cycle.iter().all(|edge| {
        let system = product.edges[*edge as usize].system_edge;
        !system::changes_state(graph, system)
    });
    let end = if stuttering {
        TraceEnd::Stuttering { step: loop_step }
    } else {
        for _ in 0..symmetry.permutations.len() {
            for edge in cycle {
                append_annotated_edge(
                    explorer,
                    graph,
                    product,
                    *edge,
                    &mut current_quotient,
                    &mut current_state,
                    &mut coordinate,
                    &mut steps,
                    &mut states,
                );
            }
            if coordinate == loop_coordinate {
                break;
            }
        }
        debug_assert_eq!(current_state, loop_state);
        TraceEnd::Loop { step: loop_step }
    };
    Counterexample {
        trace: Trace {
            steps,
            end: Some(end),
            stored: Default::default(),
        },
        states,
    }
}
