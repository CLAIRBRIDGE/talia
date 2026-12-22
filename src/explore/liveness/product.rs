use super::lifted::record_body_fault;
use super::*;

pub(super) enum ProductFailure {
    Timeout,
    ToolError(String),
}

impl ProductFailure {
    pub(super) fn verdict(self) -> LivenessResult {
        match self {
            Self::Timeout => timeout(),
            Self::ToolError(error) => failed(error),
        }
    }
}

pub(super) fn initial_states<'g, 'a>(graph: &'g Graph<'a>) -> impl Iterator<Item = u32> + 'g {
    (0..graph.initial_count)
        .filter(|id| !graph.constraint_stopped.contains(id))
        .map(|id| id as u32)
}

pub(super) fn product<'a>(
    store: &FormulaStore<'_, 'a>,
    automaton: &Automaton,
    graph: &Graph<'a>,
    thread: Option<&PropertyThread<'a>>,
    atoms: &AtomValues<'a>,
    steps: &StepValues<'a>,
    rule: Option<&TlcViewRule>,
) -> Result<Product<'a>, RuntimeError> {
    let indices = thread.map_or_else(
        || vec![None],
        |thread| {
            symmetry_domains(graph.symmetry.as_ref().unwrap())
                .into_iter()
                .find(|domain| domain.contains(&thread.initial))
                .expect("indexed property domain is symmetric")
                .into_iter()
                .map(Some)
                .collect()
        },
    );
    let width = automaton.states.len();
    let cache_literals = rule.is_none()
        && graph.liveness_product
        && thread.is_none()
        && width >= 16
        && graph
            .states
            .len()
            .checked_add(system::edge_count(graph))
            .and_then(|rows| rows.checked_mul(width))
            .is_some_and(|slots| slots <= 64 * 1024 * 1024);
    let matches = if cache_literals {
        let mut states = Vec::with_capacity(graph.states.len() * width);
        let edge_count = system::edge_count(graph);
        let mut edges = Vec::with_capacity(edge_count * width);
        for state in 0..graph.states.len() {
            if timed_out(graph) {
                return Err(engine_error(
                    store.explorer,
                    "native liveness checking timed out".into(),
                ));
            }
            states.extend((0..width).map(|auto| atoms.matches(state as u32, &None, auto as u32)));
        }
        for edge in 0..edge_count {
            if timed_out(graph) {
                return Err(engine_error(
                    store.explorer,
                    "native liveness checking timed out".into(),
                ));
            }
            edges.extend((0..width).map(|auto| steps.matches(auto as u32, &None, edge as u32)));
        }
        Some((states, edges))
    } else {
        None
    };
    let atom_matches = |state: u32, index: &Option<Value<'a>>, auto: u32| {
        matches.as_ref().map_or_else(
            || atoms.matches(state, index, auto),
            |(states, _)| states[state as usize * width + auto as usize],
        )
    };
    let step_matches = |auto: u32, index: &Option<Value<'a>>, edge: u32| {
        matches.as_ref().map_or_else(
            || steps.matches(auto, index, edge),
            |(_, edges)| edges[edge as usize * width + auto as usize],
        )
    };

    let mut product = Product {
        vertices: vec![],
        adjacency: vec![],
        edges: vec![],
        parents: vec![],
        distances: vec![],
    };
    if graph.liveness_reserve
        && thread.is_none()
        && automaton.states.len() >= 16
        && let Some(vertices) = graph
            .states
            .len()
            .checked_mul(automaton.states.len())
            .filter(|slots| *slots <= 16 * 1024 * 1024)
    {
        let vertices = vertices.min(1024 * 1024);
        product.vertices.reserve(vertices);
        product.adjacency.reserve(vertices);
        product.parents.reserve(vertices);
        product.distances.reserve(vertices);
        let transitions = automaton
            .states
            .iter()
            .map(|state| state.successors.len())
            .sum::<usize>();
        let edges = system::edge_count(graph)
            .saturating_mul(transitions)
            .min(8 * 1024 * 1024);
        product.edges.reserve(edges);
    }
    let mut ids = ProductIds::new(thread.is_some(), graph.states.len(), automaton.states.len());
    let mut queue = VecDeque::new();
    let initial_states = initial_states(graph);
    for state in initial_states {
        for automaton_state in &automaton.initial {
            for index in &indices {
                let vertex = ProductVertex {
                    state,
                    automaton: *automaton_state,
                    index: *index,
                };
                if !atom_matches(vertex.state, &vertex.index, vertex.automaton) {
                    continue;
                }
                add_product_vertex(&mut product, &mut ids, &mut queue, vertex, None, 0)
                    .map_err(|error| engine_error(store.explorer, error))?;
            }
        }
    }
    let tableau = atoms.literals.iter().any(|row| !row.is_empty());
    let mut kept = HashMap::default();
    let mut system_edges = Vec::new();
    while let Some(vertex) = queue.pop_front() {
        if timed_out(graph) {
            return Err(engine_error(
                store.explorer,
                "native liveness checking timed out".into(),
            ));
        }
        kept.clear();
        let source = product.vertices[vertex as usize].clone();
        let state = source.state;
        let automaton_state = source.automaton;
        let distance = product.distances[vertex as usize];
        system::successors(graph, state, &mut system_edges);
        for (system_edge, target_state) in &system_edges {
            let target_state = *target_state;
            if !step_matches(automaton_state, &source.index, *system_edge) {
                continue;
            }
            for target_automaton in &automaton.states[automaton_state as usize].successors {
                let index = source.index.as_ref().map(|index| {
                    let symmetry = graph.symmetry.as_ref().unwrap();
                    SymmetryGroup::inverse_value(
                        index,
                        symmetry.permutation(graph.edge(*system_edge).permutation),
                    )
                });
                let key = ProductVertex {
                    state: target_state,
                    automaton: *target_automaton,
                    index,
                };
                let consistent = match rule.and_then(|rule| rule.successor(*system_edge)) {
                    Some(values) => atoms.matches_values(values, key.automaton),
                    None => atom_matches(key.state, &key.index, key.automaton),
                };
                if !consistent
                    || rule.is_some_and(|rule| {
                        !rule.keep(
                            store.explorer,
                            graph,
                            steps,
                            tableau,
                            (state, automaton_state),
                            (key.state, key.automaton),
                            *system_edge,
                            &mut kept,
                        )
                    })
                {
                    continue;
                }
                let edge = crate::explore::id_limit::product_edge_id(product.edges.len())
                    .map_err(|error| engine_error(store.explorer, error))?;
                let target = if let Some(target) = ids.get(&key) {
                    target
                } else {
                    add_product_vertex(
                        &mut product,
                        &mut ids,
                        &mut queue,
                        key,
                        Some((vertex, edge)),
                        distance + 1,
                    )
                    .map_err(|error| engine_error(store.explorer, error))?
                };
                product.edges.push(ProductEdge {
                    target,
                    system_edge: *system_edge,
                });
                product.adjacency[vertex as usize].push(edge);
                if product.parents[target as usize].is_none()
                    && product.distances[target as usize] != 0
                {
                    product.parents[target as usize] = Some((vertex, edge));
                }
            }
        }
    }
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    crate::observe::engine_event("liveness", || {
        serde_json::json!({
            "system_states": graph.states.len(),
            "system_edges": system::edge_count(graph),
            "automaton": width,
            "product_vertices": product.vertices.len(),
            "product_edges": product.edges.len(),
            "literal_cache": cache_literals,
            "system_terminals": if system::live(graph).is_some() {
                graph.constraint_stopped.len()
            } else {
                graph.adjacency.iter().filter(|edges| edges.is_empty()).count()
            },
        })
    });
    Ok(product)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn residual_product<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    store: &mut FormulaStore<'_, 'a>,
    property_thread: Option<&PropertyThread<'a>>,
    indices: &[Option<Value<'a>>],
    atoms: &mut AtomValues<'a>,
    steps: &mut StepValues<'a>,
    root: FormulaId,
    rule: Option<&mut TlcViewRule>,
) -> Result<(Automaton, Product<'a>, Vec<Vec<u32>>), ProductFailure> {
    let (automaton, rule) = residual_automaton(
        explorer,
        graph,
        store,
        property_thread,
        indices,
        atoms,
        steps,
        root,
        rule,
    )?;
    let product = built_product(
        store,
        &automaton,
        graph,
        property_thread,
        atoms,
        steps,
        rule,
    )?;
    let adjacency = product.adjacency.clone();
    Ok((automaton, product, adjacency))
}

pub(super) fn built_product<'a>(
    store: &FormulaStore<'_, 'a>,
    automaton: &Automaton,
    graph: &Graph<'a>,
    property_thread: Option<&PropertyThread<'a>>,
    atoms: &AtomValues<'a>,
    steps: &StepValues<'a>,
    rule: Option<&TlcViewRule>,
) -> Result<Product<'a>, ProductFailure> {
    let product = match product(store, automaton, graph, property_thread, atoms, steps, rule) {
        Ok(product) => product,
        Err(_) if timed_out(graph) => return Err(ProductFailure::Timeout),
        Err(error) => return Err(ProductFailure::ToolError(record_body_fault(graph, error))),
    };
    if timed_out(graph) {
        return Err(ProductFailure::Timeout);
    }
    Ok(product)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn residual_automaton<'a, 'r>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    store: &mut FormulaStore<'_, 'a>,
    property_thread: Option<&PropertyThread<'a>>,
    indices: &[Option<Value<'a>>],
    atoms: &mut AtomValues<'a>,
    steps: &mut StepValues<'a>,
    root: FormulaId,
    rule: Option<&'r mut TlcViewRule>,
) -> Result<(Automaton, Option<&'r TlcViewRule>), ProductFailure> {
    let root = if explorer.no_tableau_merge {
        root
    } else {
        store.merge_eventually_always(root)
    };
    let Some(mut automaton) = tableau(store, root, graph.deadline, !explorer.no_tableau_memo)
    else {
        return Err(ProductFailure::Timeout);
    };
    if !atoms.bind(store, &automaton) {
        match AtomValues::evaluate(store, graph, property_thread) {
            Ok(fresh) => *atoms = fresh,
            Err(_) if timed_out(graph) => return Err(ProductFailure::Timeout),
            Err(error) => return Err(ProductFailure::ToolError(record_body_fault(graph, error))),
        }
        atoms.bind(store, &automaton);
    }
    if !steps.bind(store, &automaton) {
        match StepValues::evaluate(store, graph, property_thread, indices) {
            Ok(fresh) => *steps = fresh,
            Err(_) if timed_out(graph) => return Err(ProductFailure::Timeout),
            Err(error) => return Err(ProductFailure::ToolError(record_body_fault(graph, error))),
        }
        steps.bind(store, &automaton);
    }
    let rule = match rule {
        Some(rule) => match rule.evaluate(store, graph, atoms) {
            Ok(()) => {
                let rule: &'r TlcViewRule = rule;
                Some(rule)
            }
            Err(_) if timed_out(graph) => return Err(ProductFailure::Timeout),
            Err(error) => return Err(ProductFailure::ToolError(error.to_string())),
        },
        None => None,
    };
    automaton.untils.retain(|until| {
        automaton
            .states
            .iter()
            .any(|state| state.old.contains(until))
    });
    Ok((automaton, rule))
}

fn add_product_vertex<'a>(
    product: &mut Product<'a>,
    ids: &mut ProductIds<'a>,
    queue: &mut VecDeque<u32>,
    key: ProductVertex<'a>,
    parent: Option<(u32, u32)>,
    distance: u32,
) -> Result<u32, String> {
    let id = crate::explore::id_limit::product_vertex_id(product.vertices.len())?;
    ids.insert(&key, id);
    product.vertices.push(key);
    product.adjacency.push(vec![]);
    product.parents.push(parent);
    product.distances.push(distance);
    queue.push_back(id);
    Ok(id)
}

enum ProductIds<'a> {
    Dense { width: usize, ids: Vec<u32> },
    Plain(HashMap<(u32, u32), u32>),
    Indexed(HashMap<ProductVertex<'a>, u32>),
}

impl<'a> ProductIds<'a> {
    fn new(indexed: bool, states: usize, automaton: usize) -> Self {
        if indexed {
            return Self::Indexed(HashMap::default());
        }
        match states.checked_mul(automaton) {
            Some(slots) if slots <= 16 * 1024 * 1024 => Self::Dense {
                width: automaton,
                ids: vec![u32::MAX; slots],
            },
            _ => Self::Plain(HashMap::default()),
        }
    }

    fn get(&self, key: &ProductVertex<'a>) -> Option<u32> {
        match self {
            Self::Dense { width, ids } => {
                let id = ids[key.state as usize * *width + key.automaton as usize];
                (id != u32::MAX).then_some(id)
            }
            Self::Plain(ids) => ids.get(&(key.state, key.automaton)).copied(),
            Self::Indexed(ids) => ids.get(key).copied(),
        }
    }

    fn insert(&mut self, key: &ProductVertex<'a>, id: u32) {
        match self {
            Self::Dense { width, ids } => {
                debug_assert!(key.index.is_none());
                ids[key.state as usize * *width + key.automaton as usize] = id;
            }
            Self::Plain(ids) => {
                debug_assert!(key.index.is_none());
                ids.insert((key.state, key.automaton), id);
            }
            Self::Indexed(ids) => {
                ids.insert(key.clone(), id);
            }
        }
    }
}

#[cfg(test)]
#[path = "product_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "product_initial_tests.rs"]
mod initial_tests;
