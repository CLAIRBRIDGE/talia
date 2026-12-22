use super::*;

pub(in crate::explore) fn refinement_fairness_counterexample<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &crate::artifact::Job,
    rule: Option<&TlcViewRule>,
) -> Result<Option<Trace>, RuntimeError> {
    if graph.symmetry.is_some() {
        return annotated_refinement_fairness_counterexample(explorer, graph, job);
    }
    let conditions = refinement_fair_conditions(explorer, job)?;
    let (concrete_fairness, _) = fairness(explorer, &job.scenario, &job.spec)?;
    let edges = (0..graph.edge_ids())
        .map(|edge| ProductEdge {
            target: graph.edge(edge as u32).target,
            system_edge: edge as u32,
        })
        .collect::<Vec<_>>();
    let (parents, distances) =
        breadth_first_tree(graph).map_err(|error| engine_error(explorer, error))?;
    let store = FormulaStore::new(explorer, &job.scenario);
    let automaton = one_state_automaton();
    for condition in &conditions {
        let enabled = (0..graph.states.len())
            .map(|state| refinement_guard_enabled(explorer, graph, state, condition))
            .collect::<Result<Vec<_>, _>>()?;
        let mut adjacency = vec![vec![]; graph.states.len()];
        let mut from_enabled = vec![false; graph.edge_ids()];
        let mut kept = HashMap::default();
        for source in 0..graph.states.len() {
            let outgoing = graph.out_edges(source as u32);
            if !condition.strong && !enabled[source] {
                continue;
            }
            kept.clear();
            for edge in &outgoing {
                if rule
                    .is_some_and(|rule| !rule.keep_edge(explorer, graph, source, *edge, &mut kept))
                {
                    continue;
                }
                let target = graph.edge(*edge).target as usize;
                if (!condition.strong && !enabled[target])
                    || refinement_edge_matches(explorer, graph, source, *edge, condition)?
                {
                    continue;
                }
                adjacency[source].push(*edge);
                from_enabled[*edge as usize] = enabled[source];
            }
        }
        let product = Product {
            vertices: (0..graph.states.len())
                .map(|state| ProductVertex {
                    state: state as u32,
                    automaton: 0,
                    index: None,
                })
                .collect(),
            adjacency,
            edges: edges.clone(),
            parents: parents.clone(),
            distances: distances.clone(),
        };
        let recurring = if condition.strong {
            vec![from_enabled]
        } else {
            vec![]
        };
        if let Some(trace) = fair_counterexample(
            explorer,
            graph,
            &job.spec,
            &store,
            &automaton,
            &product,
            &concrete_fairness,
            &[],
            &recurring,
        )? {
            return Ok(Some(trace));
        }
    }
    Ok(None)
}

fn one_state_automaton() -> Automaton {
    Automaton {
        states: vec![AutomatonState {
            old: BTreeSet::new(),
            successors: vec![0],
        }],
        initial: vec![0],
        untils: vec![],
    }
}

fn breadth_first_tree(graph: &Graph<'_>) -> Result<(Vec<Option<(u32, u32)>>, Vec<u32>), String> {
    let mut parents = vec![None; graph.states.len()];
    let mut distances = vec![u32::MAX; graph.states.len()];
    let mut queue = VecDeque::new();
    for (state, parent) in graph.parents.rows().enumerate() {
        if parent?.is_none() {
            distances[state] = 0;
            queue.push_back(state);
        }
    }
    while let Some(state) = queue.pop_front() {
        for edge in &graph.out_edges(state as u32) {
            let target = graph.edge(*edge).target as usize;
            if distances[target] == u32::MAX {
                distances[target] = distances[state] + 1;
                parents[target] = Some((state as u32, *edge));
                queue.push_back(target);
            }
        }
    }
    Ok((parents, distances))
}

#[allow(clippy::too_many_arguments)]
fn fair_counterexample<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    spec: &str,
    store: &FormulaStore<'_, 'a>,
    automaton: &Automaton,
    product: &Product<'a>,
    conditions: &[FairCondition<'a>],
    threaded: &[ThreadFamily<'a>],
    recurring: &[Vec<bool>],
) -> Result<Option<Trace>, RuntimeError> {
    let timed_out = || engine_error(explorer, "native liveness checking timed out".into());
    let Some((component, _)) = acceptance::accepting_component_with_conditions(
        store,
        automaton,
        product,
        &product.adjacency,
        graph,
        conditions,
        threaded,
        recurring,
        &[],
        &mut acceptance::PrefixStats::default(),
    )
    .map_err(|()| timed_out())?
    else {
        return Ok(None);
    };
    let (start, prefix, cycle) = lasso::lasso_edges_with_conditions(
        store, automaton, product, graph, conditions, threaded, &component, recurring, None,
    )
    .ok_or_else(timed_out)?;
    Ok(Some(
        counterexample_trace(explorer, graph, product, spec, None, start, &prefix, &cycle).trace,
    ))
}

pub(super) fn annotated_refinement_fairness_counterexample<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &crate::artifact::Job,
) -> Result<Option<Trace>, RuntimeError> {
    let symmetry = graph.symmetry.as_ref().unwrap();
    let identity = symmetry.identity();
    let mut product = Product {
        vertices: vec![],
        adjacency: vec![],
        edges: vec![],
        parents: vec![],
        distances: vec![],
    };
    let mut coordinates = Vec::<BTreeMap<(SymbolId, usize), usize>>::new();
    let mut ids = HashMap::<(u32, BTreeMap<(SymbolId, usize), usize>), u32>::default();
    let mut queue = VecDeque::new();
    for (state, parent) in graph.parents.rows().enumerate() {
        if parent
            .map_err(|error| engine_error(explorer, error))?
            .is_some()
        {
            continue;
        }
        add_lifted_vertex(
            &mut product,
            &mut coordinates,
            &mut ids,
            &mut queue,
            state as u32,
            identity.clone(),
            None,
            0,
        )
        .map_err(|error| engine_error(explorer, error))?;
    }
    while let Some(vertex) = queue.pop_front() {
        if timed_out(graph) {
            return Err(engine_error(
                explorer,
                "native liveness checking timed out".into(),
            ));
        }
        let state = product.vertices[vertex as usize].state;
        let coordinate = coordinates[vertex as usize].clone();
        let distance = product.distances[vertex as usize];
        for system_edge in &graph.out_edges(state) {
            let graph_edge = graph.edge(*system_edge);
            let next_coordinate =
                symmetry.compose(&coordinate, symmetry.permutation(graph_edge.permutation));
            let key = (graph_edge.target, next_coordinate.clone());
            let edge = crate::explore::id_limit::product_edge_id(product.edges.len())
                .map_err(|error| engine_error(explorer, error))?;
            let target = if let Some(target) = ids.get(&key) {
                *target
            } else {
                add_lifted_vertex(
                    &mut product,
                    &mut coordinates,
                    &mut ids,
                    &mut queue,
                    graph_edge.target,
                    next_coordinate,
                    Some((vertex, edge)),
                    distance + 1,
                )
                .map_err(|error| engine_error(explorer, error))?
            };
            product.edges.push(ProductEdge {
                target,
                system_edge: *system_edge,
            });
            product.adjacency[vertex as usize].push(edge);
        }
    }

    let concrete_plan = classify_fairness(explorer, job, symmetry)?
        .expect("annotated refinement fairness preflight accepted concrete fairness");
    let store = FormulaStore::new(explorer, &job.scenario);
    let automaton = one_state_automaton();
    for condition in refinement_fair_conditions(explorer, job)? {
        let enabled = (0..product.vertices.len())
            .map(|vertex| {
                lifted_refinement_guard_enabled(
                    explorer,
                    graph,
                    &product,
                    &coordinates,
                    vertex as u32,
                    &condition,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut matching = vec![false; product.edges.len()];
        for (source, edges) in product.adjacency.iter().enumerate() {
            for edge in edges {
                matching[*edge as usize] = lifted_refinement_edge_matches(
                    explorer,
                    graph,
                    &product,
                    &coordinates,
                    source as u32,
                    *edge,
                    &condition,
                )?;
            }
        }
        let allowed = if condition.strong {
            vec![true; product.vertices.len()]
        } else {
            enabled.clone()
        };
        let filtered = product
            .adjacency
            .iter()
            .map(|edges| {
                edges
                    .iter()
                    .copied()
                    .filter(|edge| {
                        !matching[*edge as usize]
                            && allowed[product.edges[*edge as usize].target as usize]
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let filtered_product = Product {
            vertices: product.vertices.clone(),
            adjacency: filtered,
            edges: product.edges.clone(),
            parents: product.parents.clone(),
            distances: product.distances.clone(),
        };
        let mut from_enabled = vec![false; filtered_product.edges.len()];
        for (source, edges) in filtered_product.adjacency.iter().enumerate() {
            for edge in edges {
                from_enabled[*edge as usize] = enabled[source];
            }
        }
        let recurring = if condition.strong {
            vec![from_enabled]
        } else {
            vec![]
        };
        if let Some(trace) = fair_counterexample(
            explorer,
            graph,
            &job.spec,
            &store,
            &automaton,
            &filtered_product,
            &concrete_plan.direct,
            &concrete_plan.threaded,
            &recurring,
        )? {
            return Ok(Some(trace));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{backend, check, parser};

    #[test]
    fn the_breadth_first_tree_is_equal_with_the_parent_links_on_disk() {
        let source = include_str!("../../../tests/fixtures/level_disk/grid.tal");
        let checked = check::check(parser::parse("grid.tal", source).unwrap()).unwrap();
        let compilation = backend::compile(&checked, "Grid").unwrap();
        let arena = ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let jobs: Vec<_> = compilation
            .artifacts
            .jobs
            .iter()
            .filter(|job| job.spec == "live")
            .cloned()
            .collect();
        assert!(!jobs.is_empty());
        let scenario = jobs[0].scenario.clone();
        let options = Options {
            deterministic: true,
            ..Options::default()
        };
        let folder = std::env::temp_dir().join(format!(
            "talia-refinement-parents-{}-{}",
            std::process::id(),
            SPILL_ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&folder).unwrap();
        for direct in [false, true] {
            let mut graph = explore_graph(&explorer, &scenario, &jobs, None, None, &options);
            assert!(graph.error.is_none() && !graph.incomplete);
            assert_eq!(graph.states.len(), 1681);
            assert!(matches!(graph.parents, ParentTable::Memory(_)));
            let ram = breadth_first_tree(&graph).unwrap();
            let mut seen_edges = 0;
            for state in 0..graph.states.len() {
                for edge in graph.out_edges(state as u32) {
                    assert!(graph.edge(edge).target < graph.states.len() as u32);
                    assert!((edge as usize) < graph.edge_ids());
                    seen_edges += 1;
                }
            }
            assert!(seen_edges > 0, "the states have edges");
            for edge in 0..graph.edge_ids() {
                assert!(graph.edge(edge as u32).target < graph.states.len() as u32);
            }
            assert_eq!(ram.0.len(), 1681);
            assert!(ram.1.iter().all(|distance| *distance != u32::MAX));
            let plain = |parent: Option<Parent>| parent.map(|p| (p.state.get(), p.label));
            let links: Vec<_> = graph.parents.iter_in_memory().map(|p| plain(*p)).collect();
            graph
                .parents
                .move_to_disk(folder.join(format!("parents-{direct}.col")), direct)
                .unwrap();
            assert!(matches!(graph.parents, ParentTable::Disk(_)));
            assert_eq!(breadth_first_tree(&graph).unwrap(), ram, "direct {direct}");
            let disk: Vec<_> = graph
                .parents
                .rows()
                .map(|row| plain(row.unwrap()))
                .collect();
            assert_eq!(disk, links, "direct {direct}");
        }
        fs::remove_dir_all(folder).unwrap();
    }
}
