use super::*;

pub(super) fn lasso_edges_with_conditions<'a>(
    store: &FormulaStore<'_, 'a>,
    automaton: &Automaton,
    product: &Product<'a>,
    graph: &Graph<'a>,
    conditions: &[FairCondition<'a>],
    threaded: &[ThreadFamily<'a>],
    component: &[u32],
    recurring: &[Vec<bool>],
    entry: acceptance::Entry,
) -> Option<(u32, Vec<u32>, Vec<u32>)> {
    let members: HashSet<_> = component.iter().copied().collect();
    let (start, prefix) = entry.unwrap_or_else(|| {
        let start = *component
            .iter()
            .min_by_key(|vertex| product.distances[**vertex as usize])
            .unwrap();
        let mut prefix = Vec::new();
        let mut current = start;
        while let Some((parent, edge)) = product.parents[current as usize] {
            prefix.push(edge);
            current = parent;
        }
        prefix.reverse();
        (start, prefix)
    });
    let mut current = start;
    let mut cycle = Vec::new();
    for until in &automaton.untils {
        let Formula::Until(_, right) = store.formula(*until) else {
            unreachable!()
        };
        let (_, path) = shortest_path(
            product,
            &members,
            current,
            |vertex| {
                let state = product.vertices[vertex as usize].automaton;
                let old = &automaton.states[state as usize].old;
                !old.contains(until) || old.contains(right)
            },
            None,
        )
        .ok()?
        .expect("accepting component contains every acceptance set");
        for edge in path {
            current = product.edges[edge as usize].target;
            cycle.push(edge);
        }
    }
    for witness in recurring {
        let matching_edge = |vertex: u32| {
            product.adjacency[vertex as usize]
                .iter()
                .copied()
                .find(|edge| {
                    witness[*edge as usize]
                        && members.contains(&product.edges[*edge as usize].target)
                })
        };
        let (source, path) = shortest_path(
            product,
            &members,
            current,
            |vertex| matching_edge(vertex).is_some(),
            graph.deadline,
        )
        .ok()??;
        cycle.extend(path);
        let edge = matching_edge(source)?;
        current = product.edges[edge as usize].target;
        cycle.push(edge);
    }
    for condition in conditions {
        let internal_match = |vertex: u32| {
            product.adjacency[vertex as usize]
                .iter()
                .copied()
                .find(|edge| {
                    let edge = &product.edges[*edge as usize];
                    members.contains(&edge.target)
                        && edge_matches(graph, edge.system_edge, condition)
                })
        };
        if !component
            .iter()
            .any(|vertex| internal_match(*vertex).is_some())
        {
            if !condition.strong {
                let (_, path) = shortest_path(
                    product,
                    &members,
                    current,
                    |vertex| {
                        let state = product.vertices[vertex as usize].state;
                        !enabled(graph, state, condition)
                    },
                    None,
                )
                .ok()?
                .expect("weakly fair component contains a disabled state");
                for edge in path {
                    current = product.edges[edge as usize].target;
                    cycle.push(edge);
                }
            }
            continue;
        }
        let (source, path) = shortest_path(
            product,
            &members,
            current,
            |vertex| internal_match(vertex).is_some(),
            None,
        )
        .ok()?
        .expect("fair component contains required fair edge");
        for edge in path {
            cycle.push(edge);
        }
        let edge = internal_match(source).unwrap();
        current = product.edges[edge as usize].target;
        cycle.push(edge);
    }
    if let Some(symmetry) = &graph.symmetry {
        let mut coordinate = symmetry.identity();
        for edge in &cycle {
            let system = product.edges[*edge as usize].system_edge;
            coordinate = symmetry.compose(
                &coordinate,
                symmetry.permutation(graph.edge(system).permutation),
            );
        }
        for family in threaded {
            for original in family.conditions.keys() {
                let index = SymmetryGroup::inverse_value(original, &coordinate);
                let path =
                    threaded_requirement_path(product, graph, &members, current, index, family)?;
                for edge in path {
                    let system = product.edges[edge as usize].system_edge;
                    coordinate = symmetry.compose(
                        &coordinate,
                        symmetry.permutation(graph.edge(system).permutation),
                    );
                    current = product.edges[edge as usize].target;
                    cycle.push(edge);
                }
            }
        }
    }
    let (_, path) = shortest_path(product, &members, current, |vertex| vertex == start, None)
        .ok()?
        .expect("strongly connected component returns to its entry");
    cycle.extend(path);
    if cycle.is_empty() {
        let outgoing = &product.adjacency[start as usize];
        let edge = outgoing
            .iter()
            .copied()
            .find(|edge| product.edges[*edge as usize].target == start)
            .or_else(|| {
                outgoing
                    .iter()
                    .copied()
                    .find(|edge| members.contains(&product.edges[*edge as usize].target))
            })
            .expect("cyclic component has an internal edge");
        cycle.push(edge);
        let target = product.edges[edge as usize].target;
        let (_, path) = shortest_path(
            product,
            &members,
            target,
            |vertex| vertex == start,
            graph.deadline,
        )
        .ok()??;
        cycle.extend(path);
    }
    Some((start, prefix, cycle))
}

pub(super) fn threaded_requirement_path<'a>(
    product: &Product<'a>,
    graph: &Graph<'a>,
    members: &HashSet<u32>,
    start: u32,
    start_index: Value<'a>,
    family: &ThreadFamily<'a>,
) -> Option<Vec<u32>> {
    let symmetry = graph.symmetry.as_ref().unwrap();
    let start_key = (start, start_index);
    let mut queue = VecDeque::from([start_key]);
    let mut parent = HashMap::<(u32, Value<'a>), ((u32, Value<'a>), u32)>::default();
    let mut seen = HashSet::from_iter([start_key]);
    let mut enabled_reachable = false;
    let mut goal = None;
    while let Some((vertex, index)) = queue.pop_front() {
        let condition = family.conditions.get(&index)?;
        let state = product.vertices[vertex as usize].state;
        enabled_reachable |= enabled(graph, state, condition);
        let execution = product.adjacency[vertex as usize]
            .iter()
            .copied()
            .find(|edge| {
                let product_edge = &product.edges[*edge as usize];
                members.contains(&product_edge.target)
                    && edge_matches(graph, product_edge.system_edge, condition)
            });
        if let Some(execution) = execution {
            goal = Some(((vertex, index), Some(execution)));
            break;
        }
        if !family.strong && !enabled(graph, state, condition) {
            goal = Some(((vertex, index), None));
            break;
        }
        for edge in &product.adjacency[vertex as usize] {
            let product_edge = &product.edges[*edge as usize];
            if !members.contains(&product_edge.target) {
                continue;
            }
            let graph_edge = graph.edge(product_edge.system_edge);
            let next_index =
                SymmetryGroup::inverse_value(&index, symmetry.permutation(graph_edge.permutation));
            let next = (product_edge.target, next_index);
            if seen.insert(next) {
                parent.insert(next, ((vertex, index), *edge));
                queue.push_back(next);
            }
        }
    }
    if goal.is_none() && family.strong && !enabled_reachable {
        return Some(vec![]);
    }
    let (mut node, execution) = goal?;
    let mut path = Vec::new();
    while node != start_key {
        let (previous, edge) = *parent.get(&node)?;
        path.push(edge);
        node = previous;
    }
    path.reverse();
    if let Some(execution) = execution {
        path.push(execution);
    }
    Some(path)
}
