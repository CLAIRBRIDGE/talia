use super::*;

mod prefix;
use prefix::{CLEAR, Reach, clear_reach, joined_prefix, prefix_answers};

#[cfg(test)]
pub(super) fn accepting_component<'a>(
    store: &FormulaStore<'_, 'a>,
    automaton: &Automaton,
    product: &Product<'a>,
    graph: &Graph<'a>,
    conditions: &[FairCondition<'a>],
    threaded: &[ThreadFamily<'a>],
) -> Result<Option<Vec<u32>>, ()> {
    Ok(accepting_component_with_conditions(
        store,
        automaton,
        product,
        &product.adjacency,
        graph,
        conditions,
        threaded,
        &[],
        &[],
        &mut PrefixStats::default(),
    )?
    .map(|(component, _)| component))
}

#[derive(Default)]
pub(super) struct PrefixStats {
    pub components: u64,
    pub canonical_failures: u64,
    pub clear_rejects: u64,
    pub joined: u64,
    pub canonical_failed: bool,
    pub unanswered: bool,
}

pub(super) type Entry = Option<(u32, Vec<u32>)>;

pub(super) fn accepting_component_with_conditions<'a>(
    store: &FormulaStore<'_, 'a>,
    automaton: &Automaton,
    product: &Product<'a>,
    full: &[Vec<u32>],
    graph: &Graph<'a>,
    conditions: &[FairCondition<'a>],
    threaded: &[ThreadFamily<'a>],
    recurring: &[Vec<bool>],
    responses: &[acceptance_conditions::Response],
    stats: &mut PrefixStats,
) -> Result<Option<(Vec<u32>, Entry)>, ()> {
    if !store.explorer.no_liveness_search {
        let (accepted, unanswered) = super::cycle_search::search(
            store, automaton, product, graph, conditions, threaded, recurring, responses,
        )?;
        let mut fair: Vec<(Vec<u32>, Entry)> = accepted
            .into_iter()
            .map(|component| (component, None))
            .collect();
        let mut deferred = Vec::new();
        for (component, unanswered) in unanswered {
            stats.components += 1;
            if prefix_answers(product, &component, responses, &unanswered) {
                fair.push((component, None));
            } else {
                stats.canonical_failures += 1;
                stats.canonical_failed = true;
                deferred.push((component, unanswered));
            }
        }
        let chosen = prefix_stage(product, full, graph, responses, stats, fair, deferred, true)?;
        return Ok(chosen.map(|(mut component, entry)| {
            let first = (0..component.len())
                .min_by_key(|position| component[*position])
                .unwrap();
            component.swap(0, first);
            (component, entry)
        }));
    }
    let mut queue = VecDeque::new();
    let allowed = vec![true; product.vertices.len()];
    queue.extend(
        strongly_connected(
            &product.adjacency,
            &product.edges,
            &allowed,
            || timed_out(graph),
            graph.liveness_reserve,
        )
        .ok_or(())?,
    );
    let mut fair = Vec::new();
    let mut deferred = Vec::new();
    while let Some(component) = queue.pop_front() {
        if timed_out(graph) {
            return Err(());
        }
        if component.is_empty() || !has_cycle(product, &component) {
            continue;
        }
        let members: HashSet<_> = component.iter().copied().collect();
        if !recurring.iter().all(|witness| {
            component.iter().any(|vertex| {
                product.adjacency[*vertex as usize].iter().any(|edge| {
                    witness[*edge as usize]
                        && members.contains(&product.edges[*edge as usize].target)
                })
            })
        }) {
            continue;
        }
        if !automaton.untils.iter().all(|until| {
            let Formula::Until(_, right) = store.formula(*until) else {
                unreachable!()
            };
            component.iter().any(|vertex| {
                let automaton_state = product.vertices[*vertex as usize].automaton;
                let old = &automaton.states[automaton_state as usize].old;
                !old.contains(until) || old.contains(right)
            })
        }) {
            continue;
        }
        let unanswered: Vec<usize> = (0..responses.len())
            .filter(|clause| !answered(product, &component, &members, &responses[*clause]))
            .collect();
        if unanswered.iter().any(|clause| {
            component
                .iter()
                .any(|vertex| responses[*clause].trigger[*vertex as usize])
        }) {
            let mut refined = vec![false; product.vertices.len()];
            for vertex in &component {
                refined[*vertex as usize] = !unanswered
                    .iter()
                    .any(|clause| responses[*clause].trigger[*vertex as usize]);
            }
            queue.extend(
                strongly_connected(
                    &product.adjacency,
                    &product.edges,
                    &refined,
                    || timed_out(graph),
                    graph.liveness_reserve,
                )
                .ok_or(())?,
            );
            continue;
        }
        let threaded_bad = threaded
            .iter()
            .flat_map(|family| threaded_bad_vertices(product, graph, &component, family))
            .collect::<HashSet<_>>();
        if !threaded_bad.is_empty() {
            let mut refined = vec![false; product.vertices.len()];
            for vertex in &component {
                refined[*vertex as usize] = !threaded_bad.contains(vertex);
            }
            queue.extend(
                strongly_connected(
                    &product.adjacency,
                    &product.edges,
                    &refined,
                    || timed_out(graph),
                    graph.liveness_reserve,
                )
                .ok_or(())?,
            );
            continue;
        }
        let taken = |condition: &FairCondition<'a>| {
            component.iter().any(|vertex| {
                product.adjacency[*vertex as usize].iter().any(|edge| {
                    let product_edge = &product.edges[*edge as usize];
                    members.contains(&product_edge.target)
                        && edge_matches(graph, product_edge.system_edge, condition)
                })
            })
        };
        let weak_failed =
            conditions
                .iter()
                .filter(|condition| !condition.strong)
                .any(|condition| {
                    !taken(condition)
                        && component.iter().all(|vertex| {
                            let state = product.vertices[*vertex as usize].state;
                            enabled(graph, state, condition)
                        })
                });
        if weak_failed {
            continue;
        }
        let strong_failed =
            conditions
                .iter()
                .filter(|condition| condition.strong)
                .find(|condition| {
                    !taken(condition)
                        && component.iter().any(|vertex| {
                            let state = product.vertices[*vertex as usize].state;
                            enabled(graph, state, condition)
                        })
                });
        if let Some(condition) = strong_failed {
            let mut refined = vec![false; product.vertices.len()];
            for vertex in &component {
                let state = product.vertices[*vertex as usize].state;
                refined[*vertex as usize] = !enabled(graph, state, condition);
            }
            queue.extend(
                strongly_connected(
                    &product.adjacency,
                    &product.edges,
                    &refined,
                    || timed_out(graph),
                    graph.liveness_reserve,
                )
                .ok_or(())?,
            );
        } else if unanswered.is_empty() {
            fair.push((component, None));
        } else {
            stats.components += 1;
            if prefix_answers(product, &component, responses, &unanswered) {
                fair.push((component, None));
            } else {
                stats.canonical_failures += 1;
                stats.canonical_failed = true;
                deferred.push((component, unanswered));
            }
        }
    }
    prefix_stage(
        product, full, graph, responses, stats, fair, deferred, false,
    )
}

#[allow(clippy::too_many_arguments)]
fn prefix_stage<'a>(
    product: &Product<'a>,
    full: &[Vec<u32>],
    graph: &Graph<'a>,
    responses: &[acceptance_conditions::Response],
    stats: &mut PrefixStats,
    mut fair: Vec<(Vec<u32>, Entry)>,
    deferred: Vec<(Vec<u32>, Vec<usize>)>,
    nearest_vertex: bool,
) -> Result<Option<(Vec<u32>, Entry)>, ()> {
    if fair.is_empty() && !deferred.is_empty() {
        let mut reach: Vec<Option<Reach>> = (0..responses.len()).map(|_| None).collect();
        for (component, unanswered) in deferred {
            if timed_out(graph) {
                return Err(());
            }
            let impossible = unanswered.iter().any(|clause| {
                let reach = reach[*clause]
                    .get_or_insert_with(|| clear_reach(product, full, &responses[*clause]));
                !component
                    .iter()
                    .any(|vertex| reach.states[*vertex as usize] & CLEAR != 0)
            });
            if impossible {
                stats.clear_rejects += 1;
                continue;
            }
            let members: HashSet<_> = component.iter().copied().collect();
            match joined_prefix(
                product,
                full,
                &component,
                &members,
                responses,
                &unanswered,
                &reach,
                graph,
            )? {
                Some(entry) => {
                    stats.joined += 1;
                    fair.push((component, Some(entry)));
                }
                None => stats.unanswered = true,
            }
        }
    }
    if nearest_vertex {
        return Ok(fair
            .into_iter()
            .min_by_key(|(component, _)| component.iter().min().copied().unwrap_or(u32::MAX)));
    }
    Ok(fair.into_iter().min_by_key(|(component, _)| {
        component
            .iter()
            .map(|vertex| product.distances[*vertex as usize])
            .min()
            .unwrap_or(u32::MAX)
    }))
}

pub(super) fn shortest_path<'a>(
    product: &Product<'a>,
    members: &HashSet<u32>,
    start: u32,
    goal: impl Fn(u32) -> bool,
    deadline: Option<Instant>,
) -> Result<Option<(u32, Vec<u32>)>, ()> {
    let mut queue = VecDeque::from([start]);
    let mut parent = HashMap::default();
    parent.insert(start, (u32::MAX, u32::MAX));
    while let Some(vertex) = queue.pop_front() {
        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            return Err(());
        }
        if goal(vertex) {
            let mut edges = Vec::new();
            let mut current = vertex;
            while let Some((previous, edge)) = parent.get(&current).copied() {
                if previous == u32::MAX {
                    break;
                }
                edges.push(edge);
                current = previous;
            }
            edges.reverse();
            return Ok(Some((vertex, edges)));
        }
        for edge in &product.adjacency[vertex as usize] {
            let target = product.edges[*edge as usize].target;
            if members.contains(&target) && !parent.contains_key(&target) {
                parent.insert(target, (vertex, *edge));
                queue.push_back(target);
            }
        }
    }
    Ok(None)
}

pub(super) fn answered(
    product: &Product<'_>,
    component: &[u32],
    members: &HashSet<u32>,
    response: &acceptance_conditions::Response,
) -> bool {
    component.iter().any(|vertex| {
        product.adjacency[*vertex as usize].iter().any(|edge| {
            response.answer[*edge as usize]
                && members.contains(&product.edges[*edge as usize].target)
        })
    })
}
