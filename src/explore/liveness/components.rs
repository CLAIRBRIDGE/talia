use super::*;

pub(super) fn edge_matches<'a>(
    graph: &Graph<'a>,
    edge: u32,
    condition: &FairCondition<'a>,
) -> bool {
    system::matches(graph, edge, condition)
}

pub(super) fn row_matches<'a>(edge: &GraphEdge<'a>, condition: &FairCondition<'a>) -> bool {
    (if condition.variables.is_empty() {
        edge.changes_state
    } else {
        condition
            .variables
            .iter()
            .any(|variable| edge.changed_variables[*variable])
    }) && edge.fairness_instances.iter().any(|instance| {
        instance.symbol == condition.target && instance.arguments == condition.arguments
    })
}

pub(super) fn enabled<'a>(graph: &Graph<'a>, state: u32, condition: &FairCondition<'a>) -> bool {
    system::enabled(graph, state, condition)
}

pub(super) fn row_enabled<'a>(
    graph: &Graph<'a>,
    state: u32,
    condition: &FairCondition<'a>,
) -> bool {
    graph.fairness_adjacency[state as usize]
        .iter()
        .any(|edge| row_matches(&graph.edges[*edge as usize], condition))
}

pub(super) fn threaded_bad_vertices<'a>(
    product: &Product<'a>,
    graph: &Graph<'a>,
    component: &[u32],
    family: &ThreadFamily<'a>,
) -> HashSet<u32> {
    let symmetry = graph
        .symmetry
        .as_ref()
        .expect("threaded fairness runs on an annotated quotient");
    let members = component.iter().copied().collect::<HashSet<_>>();
    let indices = family.conditions.keys().cloned().collect::<Vec<_>>();
    let mut reverse = HashMap::<(u32, Value<'a>), Vec<(u32, Value<'a>)>>::default();
    let mut goals = HashSet::<(u32, Value<'a>)>::default();
    for vertex in component {
        let state = product.vertices[*vertex as usize].state;
        for index in &indices {
            let condition = &family.conditions[index];
            let executed = product.adjacency[*vertex as usize].iter().any(|edge| {
                let edge = &product.edges[*edge as usize];
                members.contains(&edge.target) && edge_matches(graph, edge.system_edge, condition)
            });
            if executed || (!family.strong && !enabled(graph, state, condition)) {
                goals.insert((*vertex, *index));
            }
            for edge in &product.adjacency[*vertex as usize] {
                let product_edge = &product.edges[*edge as usize];
                if !members.contains(&product_edge.target) {
                    continue;
                }
                let graph_edge = graph.edge(product_edge.system_edge);
                let next_index = SymmetryGroup::inverse_value(
                    index,
                    symmetry.permutation(graph_edge.permutation),
                );
                reverse
                    .entry((product_edge.target, next_index))
                    .or_default()
                    .push((*vertex, *index));
            }
        }
    }
    let mut reachable = goals.clone();
    let mut queue = goals.into_iter().collect::<VecDeque<_>>();
    while let Some(node) = queue.pop_front() {
        for predecessor in reverse.get(&node).into_iter().flatten() {
            if reachable.insert(*predecessor) {
                queue.push_back(*predecessor);
            }
        }
    }
    let mut bad = HashSet::default();
    for vertex in component {
        let state = product.vertices[*vertex as usize].state;
        for index in &indices {
            let condition = &family.conditions[index];
            let relevant = !family.strong || enabled(graph, state, condition);
            if relevant && !reachable.contains(&(*vertex, *index)) {
                bad.insert(*vertex);
            }
        }
    }
    bad
}

pub(super) fn strongly_connected(
    adjacency: &[Vec<u32>],
    edges: &[ProductEdge],
    allowed: &[bool],
    stopped: impl Fn() -> bool,
    compact: bool,
) -> Option<Vec<Vec<u32>>> {
    const NONE: u32 = u32::MAX;
    struct Frame {
        vertex: u32,
        next: usize,
        parent: u32,
    }
    let mut indices = vec![NONE; adjacency.len()];
    let mut low = vec![0u32; adjacency.len()];
    let mut on_stack = vec![false; adjacency.len()];
    let mut stack = Vec::new();
    let mut frames = Vec::new();
    let mut next_index = 0u32;
    let mut components = Vec::new();
    for root in 0..adjacency.len() as u32 {
        if stopped() {
            return None;
        }
        if !allowed[root as usize] || indices[root as usize] != NONE {
            continue;
        }
        indices[root as usize] = next_index;
        low[root as usize] = next_index;
        next_index += 1;
        stack.push(root);
        on_stack[root as usize] = true;
        frames.push(Frame {
            vertex: root,
            next: 0,
            parent: NONE,
        });
        while let Some(frame) = frames.last_mut() {
            if stopped() {
                return None;
            }
            let vertex = frame.vertex;
            if frame.next < adjacency[vertex as usize].len() {
                let edge = adjacency[vertex as usize][frame.next];
                frame.next += 1;
                let target = edges[edge as usize].target;
                if !allowed[target as usize] {
                    continue;
                }
                if indices[target as usize] == NONE {
                    indices[target as usize] = next_index;
                    low[target as usize] = next_index;
                    next_index += 1;
                    stack.push(target);
                    on_stack[target as usize] = true;
                    frames.push(Frame {
                        vertex: target,
                        next: 0,
                        parent: vertex,
                    });
                } else if on_stack[target as usize] {
                    low[vertex as usize] = low[vertex as usize].min(indices[target as usize]);
                }
                continue;
            }
            let frame = frames.pop().unwrap();
            if frame.parent != NONE {
                low[frame.parent as usize] =
                    low[frame.parent as usize].min(low[frame.vertex as usize]);
            }
            if low[frame.vertex as usize] == indices[frame.vertex as usize] {
                let component = if compact {
                    let start = stack
                        .iter()
                        .rposition(|member| *member == frame.vertex)
                        .unwrap();
                    let mut component = stack.split_off(start);
                    for member in &component {
                        on_stack[*member as usize] = false;
                    }
                    component.reverse();
                    component
                } else {
                    let mut component = Vec::new();
                    loop {
                        let member = stack.pop().unwrap();
                        on_stack[member as usize] = false;
                        component.push(member);
                        if member == frame.vertex {
                            break;
                        }
                    }
                    component
                };
                components.push(component);
            }
        }
    }
    Some(components)
}

pub(super) fn has_cycle<'a>(product: &Product<'a>, component: &[u32]) -> bool {
    if component.len() > 1 {
        return true;
    }
    let vertex = component[0];
    product.adjacency[vertex as usize]
        .iter()
        .any(|edge| product.edges[*edge as usize].target == vertex)
}
