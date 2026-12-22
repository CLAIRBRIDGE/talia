use super::*;
use crate::{backend, check, parser};

#[test]
fn plain_orbits_are_wrong_for_per_process_fairness() {
    let source = include_str!("../../../tests/fixtures/symmetry/plain-orbit-wrong.tal");
    let checked = check::check(parser::parse("plain-orbit-wrong.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "PlainOrbitWrongUnit").unwrap();
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.spec == "quotient" && job.property == "impossible")
        .unwrap();
    let group = SymmetryGroup::from_job(&explorer, job, true).unwrap();
    let graph = explore_graph(
        &explorer,
        &job.scenario,
        std::slice::from_ref(job),
        Some(&group),
        None,
        &Options::default(),
    );
    let property = explorer
        .model
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == job.property)
        .unwrap();
    let Some(DefinitionKind::Value(expression)) = explorer.definitions[property] else {
        panic!("temporal property is a value")
    };
    let mut store = FormulaStore::new(&explorer, &job.scenario);
    let root = store
        .build(ExpressionRef::plain(*expression), true)
        .unwrap();
    let automaton = tableau(&mut store, root, None, true).unwrap();
    let mut atoms = AtomValues::evaluate(&store, &graph, None).unwrap();
    assert!(atoms.bind(&store, &automaton));
    let mut steps = StepValues::evaluate(&store, &graph, None, &[None]).unwrap();
    assert!(steps.bind(&store, &automaton));
    let product = product(&store, &automaton, &graph, None, &atoms, &steps, None).unwrap();
    let (plain_conditions, _) = fairness(&explorer, &job.scenario, &job.spec).unwrap();

    assert!(
        accepting_component(&store, &automaton, &product, &graph, &plain_conditions, &[],)
            .unwrap()
            .is_none()
    );
    let annotated = check(&explorer, &graph, job, false);
    assert_eq!(annotated.actual, Actual::Counterexample);
}

fn product_graph<'a>(adjacency: &[&[u32]]) -> Product<'a> {
    let mut edges = Vec::new();
    let mut compact = vec![vec![]; adjacency.len()];
    for (source, targets) in adjacency.iter().enumerate() {
        for target in *targets {
            compact[source].push(edges.len() as u32);
            edges.push(ProductEdge {
                target: *target,
                system_edge: 0,
            });
        }
    }
    Product {
        vertices: (0..adjacency.len())
            .map(|id| ProductVertex {
                state: id as u32,
                automaton: 0,
                index: None,
            })
            .collect(),
        adjacency: compact,
        edges,
        parents: vec![None; adjacency.len()],
        distances: vec![0; adjacency.len()],
    }
}

fn model() -> (check::Checked, backend::Compilation) {
    let source = r#"
state ready: Bool
init { ready = False }
action advance { next { ready' = True } }
action idle { next {} }
step {
  choose {
    advance
    idle
  }
}
temporal progress { eventually { ready } }
spec main {}
"#;
    let checked = check::check(parser::parse("unit.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

#[test]
fn iterative_tarjan_finds_nested_components_and_self_loops() {
    let graph = product_graph(&[&[1], &[0, 2], &[2], &[4], &[3]]);
    let mut components = strongly_connected(
        &graph.adjacency,
        &graph.edges,
        &vec![true; graph.vertices.len()],
        || false,
        false,
    )
    .unwrap();
    for component in &mut components {
        component.sort_unstable();
    }
    components.sort();
    assert_eq!(components, vec![vec![0, 1], vec![2], vec![3, 4]]);
    assert!(has_cycle(&graph, &[2]));
}

#[test]
fn tableau_tracks_eventuality_acceptance() {
    let (checked, compilation) = model();
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let property = compilation
        .source
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == "progress")
        .unwrap();
    let DefinitionKind::Value(expression) = explorer.definitions[property].unwrap() else {
        panic!("progress is a value")
    };
    let mut store = FormulaStore::new(&explorer, "main");
    let root = store
        .build(ExpressionRef::plain(*expression), true)
        .unwrap();
    let automaton = tableau(&mut store, root, None, true).unwrap();
    assert!(!automaton.initial.is_empty());
    assert!(!automaton.states.is_empty());
    assert!(
        store
            .formulas
            .iter()
            .any(|formula| matches!(formula, Formula::Release(..)))
    );
}

#[test]
fn liveness_phases_observe_an_expired_deadline_inside_their_loops() {
    let (checked, compilation) = model();
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let property = compilation
        .source
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == "progress")
        .unwrap();
    let DefinitionKind::Value(expression) = explorer.definitions[property].unwrap() else {
        panic!("progress is a value")
    };
    let mut store = FormulaStore::new(&explorer, "main");
    let root = store
        .build(ExpressionRef::plain(*expression), true)
        .unwrap();
    let expired = Some(Instant::now() - Duration::from_millis(1));
    assert!(tableau(&mut store, root, expired, true).is_none());

    let graph = product_graph(&[&[0]]);
    assert!(
        strongly_connected(
            &graph.adjacency,
            &graph.edges,
            &[true],
            || { expired.is_some_and(|end| Instant::now() >= end) },
            false
        )
        .is_none()
    );
}

fn fairness_graph<'a>(arena: &'a ValueArena, action: SymbolId) -> Graph<'a> {
    let transition = |symbol: Option<SymbolId>| TransitionLabel {
        action,
        arguments: vec![],
        source: Arc::new(Span {
            file: "unit.tal".into(),
            line: 1,
            column: 1,
            start: 0,
            end: 1,
            node: None,
        }),
        edge: Arc::new(Span {
            file: "unit.tal".into(),
            line: 1,
            column: 1,
            start: 0,
            end: 1,
            node: None,
        }),
        instances: symbol
            .map(|symbol| ActionInstance {
                symbol,
                arguments: vec![],
            })
            .into_iter()
            .collect(),
    };
    Graph {
        arena,
        capture: None,
        initial_count: 2,
        states: StateTable::Memory(vec![
            EncodedState::encode(&State(vec![Value::Bool(false)])),
            EncodedState::encode(&State(vec![Value::Bool(true)])),
        ]),
        keys: StateTable::Memory(vec![
            EncodedState::encode(&State(vec![Value::Bool(false)])),
            EncodedState::encode(&State(vec![Value::Bool(true)])),
        ]),
        parents: ParentTable::Memory(vec![None, None]),
        adjacency: vec![vec![0, 1, 3], vec![2, 4]],
        fairness_adjacency: vec![vec![0, 1], vec![2]],
        edges: vec![
            GraphEdge {
                target: 1,
                transition: Some(0),
                changes_state: true,
                changed_variables: vec![true],
                fairness_instances: vec![],
                concrete_successor: None,
                permutation: 0,
            },
            GraphEdge {
                target: 0,
                transition: Some(1),
                changes_state: true,
                changed_variables: vec![true],
                fairness_instances: vec![ActionInstance {
                    symbol: action,
                    arguments: vec![],
                }],
                concrete_successor: None,
                permutation: 0,
            },
            GraphEdge {
                target: 0,
                transition: Some(0),
                changes_state: true,
                changed_variables: vec![true],
                fairness_instances: vec![],
                concrete_successor: None,
                permutation: 0,
            },
            GraphEdge {
                target: 0,
                transition: None,
                changes_state: false,
                changed_variables: vec![false],
                fairness_instances: vec![],
                concrete_successor: None,
                permutation: 0,
            },
            GraphEdge {
                target: 1,
                transition: None,
                changes_state: false,
                changed_variables: vec![false],
                fairness_instances: vec![],
                concrete_successor: None,
                permutation: 0,
            },
        ],
        labels: vec![transition(None), transition(Some(action))],
        transitions: 3,
        transitions_by_site: SiteCounts {
            chooses: vec![],
            actions: vec![],
        },
        structural_failure: None,
        deadlock: None,
        properties: HashMap::default(),
        stopped_always: HashMap::default(),
        step_properties: HashMap::default(),
        error: None,
        error_rank: None,
        body_fault: Default::default(),
        incomplete: false,
        timed_out: false,
        interrupted: false,
        configured_memory_stop: None,
        liveness_cut: false,
        state_bytes: 0,
        shared_bytes: 0,
        deadline: None,
        liveness_poll: true,
        atom_workers: 1,
        liveness_deadline: std::sync::OnceLock::new(),
        liveness_reserve: true,
        liveness_product: true,
        liveness_atoms: None,
        edge_rows_dropped: false,
        scenario: "main".into(),
        fingerprint_only: false,
        longest_key: Default::default(),
        stopped_job: None,
        edge_heap_bytes: 0,
        symmetry: None,
        spill: None,
        constraint_counts: BTreeMap::new(),
        prepared_metadata: Default::default(),
        constraint_stopped: HashSet::default(),
        action_stopped: HashSet::default(),
        view_witness: None,
    }
}

fn fairness_product<'a>(disabled_self_loop: bool) -> Product<'a> {
    let mut product = if disabled_self_loop {
        product_graph(&[&[1], &[0, 1]])
    } else {
        product_graph(&[&[1], &[0]])
    };
    let forward = product.adjacency[0][0];
    product.edges[forward as usize].system_edge = 0;
    let backward = product.adjacency[1][0];
    product.edges[backward as usize].system_edge = 2;
    if disabled_self_loop {
        let edge = *product.adjacency[1].last().unwrap();
        product.edges[edge as usize].system_edge = 4;
    }
    product
}

#[test]
fn weak_strong_and_emerson_lei_refinement_use_enabled_states() {
    let (checked, compilation) = model();
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let action = compilation
        .source
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == "advance")
        .map(SymbolId)
        .unwrap();
    let graph = fairness_graph(&arena, action);
    let store = FormulaStore::new(&explorer, "main");
    let automaton = Automaton {
        states: vec![AutomatonState {
            old: BTreeSet::new(),
            successors: vec![0],
        }],
        initial: vec![0],
        untils: vec![],
    };
    let weak = FairCondition {
        strong: false,
        target: action,
        arguments: vec![],
        variables: vec![],
        group: 0,
        position: 0,
    };
    let strong = FairCondition {
        strong: true,
        ..weak.clone()
    };
    let intermittent = fairness_product(false);
    assert!(
        accepting_component(&store, &automaton, &intermittent, &graph, &[weak], &[])
            .unwrap()
            .is_some()
    );
    assert!(
        accepting_component(
            &store,
            &automaton,
            &intermittent,
            &graph,
            std::slice::from_ref(&strong),
            &[],
        )
        .unwrap()
        .is_none()
    );
    let refined = fairness_product(true);
    let component = accepting_component(&store, &automaton, &refined, &graph, &[strong], &[]);
    assert_eq!(component, Ok(Some(vec![1])));
}
