use super::*;

#[test]
fn run_metadata_charge_follows_owned_capacities() {
    let _slabs = row_slab::test_pin::pin(0);
    let mut files = Files::default();
    files.runs.reserve_exact(2);
    let mut partition = Vec::with_capacity(3);
    let mut prefixes = Vec::with_capacity(4);
    prefixes.push(1);
    let mut offsets = Vec::with_capacity(5);
    offsets.push(2);
    partition.push(RunMeta {
        path: PathBuf::from("run-000"),
        kind: KIND_FP,
        partition: 0,
        entries: 1,
        bytes: 1,
        tier: 0,
        prefixes,
        offsets,
    });
    files.runs.push(partition);
    let run = &files.runs[0][0];
    let expected = files.runs.capacity() * std::mem::size_of::<Vec<RunMeta>>()
        + files.runs[0].capacity() * std::mem::size_of::<RunMeta>()
        + run.path.capacity()
        + (run.prefixes.capacity() + run.offsets.capacity()) * std::mem::size_of::<u64>();
    assert_eq!(files.runs_memory_bytes(), expected);
    assert!(
        files.runs_growth_reserve()
            >= files.runs[0].capacity() * 2 * std::mem::size_of::<RunMeta>()
    );
}

#[test]
fn pending_record_charge_includes_spare_capacity_and_key_payload() {
    let _slabs = row_slab::test_pin::pin(0);
    let mut files = Files::default();
    files.records.reserve_exact(4);
    let mut name = String::with_capacity(100);
    name.push_str("failure");
    let successor = EncodedState::from_bytes(vec![7; 20_000]);
    let expected_record = name.capacity() + successor.allocated_bytes();
    files.records.push(records::Record::new(
        1,
        Some(2),
        3,
        records::Kind::Step {
            name,
            successor,
            label: 0,
        },
    ));
    let expected =
        files.records.capacity() * std::mem::size_of::<records::Record>() + expected_record;
    assert_eq!(files.pending_memory_bytes(), expected);
}

#[test]
fn exact_move_cap_excludes_live_level_charge_and_honors_overrides() {
    let _slabs = row_slab::test_pin::pin(0);
    let source = include_str!("../../../tests/fixtures/seen_disk/order.tal");
    let checked = check::check(parser::parse("order.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Seen").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let jobs = &compilation.artifacts.jobs;

    for budget_is_smaller in [false, true] {
        for disabled in [false, true] {
            for entries in [None, Some(7), Some(200_000)] {
                let options = Options {
                    workers: 1,
                    fingerprint: false,
                    recent_states: entries,
                    disk_limit_bytes: Some(64 << 20),
                    disabled_optimizations: DisabledOptimizations {
                        recent_budget: disabled,
                        ..Default::default()
                    },
                    ..Options::default()
                };
                let started = Instant::now();
                let prepared =
                    search_setup::prepare(&explorer, "main", jobs, None, &options, started, None)
                        .unwrap_or_else(|_| panic!("preparation failed"));
                let table = prepared.seen.old_table_bytes();
                assert!(table > 1, "fixture needs a nonempty exact table");
                assert!(table < 200_000, "fixture needs a small exact table");
                let limit = table
                    .checked_mul(if budget_is_smaller { 8 } else { 32 })
                    .unwrap();
                let level_bytes = limit.checked_add(table).unwrap();
                let level = prepared.seen.level_live_charge();
                level.set(level_bytes);
                assert!(prepared.seen.estimated_bytes() >= table + level_bytes);
                assert!(prepared.seen.estimated_bytes() > limit / 16);
                let search = Search {
                    edges: None,
                    explorer: &explorer,
                    scenario: "main",
                    jobs,
                    spec: "main",
                    symmetry: None,
                    limit: None,
                    options: &options,
                    started,
                    deadline: None,
                    properties: &prepared.property_expressions,
                    step_properties: &prepared.step_property_expressions,
                    seen: &prepared.seen,
                    uses_keys: prepared.uses_keys,
                    has_constraints: prepared.has_constraints,
                    has_action_constraints: false,
                    classifies: false,
                    memory_limit: Some(limit),
                    sweep_ceiling: Some(limit),
                    at_once: false,
                    renum: None,
                    stopped: AtomicBool::new(false),
                    error_place: std::sync::atomic::AtomicU64::new(u64::MAX),
                    keep_values: AtomicBool::new(true),
                    next_id: AtomicUsize::new(1),
                    disk: Default::default(),
                    seen_disk: Default::default(),
                    analysis: Default::default(),
                    check_counts: std::array::from_fn(|_| AtomicU64::new(0)),
                    shared: Mutex::new(Shared {
                        graph: prepared.graph,
                        labels: HashMap::default(),
                        next: Vec::new(),
                        next_parts: Vec::new(),
                        frontier_bytes: Default::default(),
                        worker_pending: Vec::new(),
                        candidate_parts: Vec::new(),
                        candidate_guesses: 0,
                        at_once_edges: Vec::new(),
                        joined: Default::default(),
                    }),
                };
                assert!(search.seen.is_exact());
                assert_eq!(table < limit / 16, !budget_is_smaller);
                let expected = match entries {
                    Some(n) => n,
                    None if disabled => table,
                    None => table.min(limit / 16),
                };
                {
                    let mut shared = search.shared.lock().unwrap();
                    assert!(shared.graph.states.len() > 0);
                    shared.graph.spill = Some(NativeSpill::new(&options).unwrap());
                    search.move_seen(&mut shared, "test").unwrap();
                }
                assert!(search.seen_disk.is_on(), "move must complete");
                let files = search.seen_disk.files.lock().unwrap();
                assert_eq!(
                    files.cap, expected,
                    "budget_is_smaller={budget_is_smaller}, disabled={disabled}, entries={entries:?}"
                );
                assert!(files.runs.iter().flatten().any(|run| run.entries > 0));
            }
        }
    }
}

#[test]
fn the_exact_cap_is_the_smaller_of_the_table_and_a_sixteenth_of_the_limit() {
    let _slabs = row_slab::test_pin::pin(0);
    let source = include_str!("../../../tests/fixtures/seen_disk/order.tal");
    let checked = check::check(parser::parse("order.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Seen").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let jobs = &compilation.artifacts.jobs;
    for exact in [true, false] {
        for disabled in [false, true] {
            for entries in [None, Some(7), Some(200_000)] {
                let options = Options {
                    workers: 1,
                    fingerprint: !exact,
                    recent_states: entries,
                    disabled_optimizations: DisabledOptimizations {
                        recent_budget: disabled,
                        ..Default::default()
                    },
                    ..Options::default()
                };
                let started = Instant::now();
                let prepared =
                    search_setup::prepare(&explorer, "main", jobs, None, &options, started, None)
                        .unwrap_or_else(|_| panic!("preparation failed"));
                let mut search = Search {
                    edges: None,
                    explorer: &explorer,
                    scenario: "main",
                    jobs,
                    spec: "main",
                    symmetry: None,
                    limit: None,
                    options: &options,
                    started,
                    deadline: None,
                    properties: &prepared.property_expressions,
                    step_properties: &prepared.step_property_expressions,
                    seen: &prepared.seen,
                    uses_keys: prepared.uses_keys,
                    has_constraints: prepared.has_constraints,
                    has_action_constraints: false,
                    classifies: false,
                    memory_limit: Some(1 << 20),
                    sweep_ceiling: Some(1 << 20),
                    at_once: false,
                    renum: None,
                    stopped: AtomicBool::new(false),
                    error_place: std::sync::atomic::AtomicU64::new(u64::MAX),
                    keep_values: AtomicBool::new(true),
                    next_id: AtomicUsize::new(1),
                    disk: Default::default(),
                    seen_disk: Default::default(),
                    analysis: Default::default(),
                    check_counts: std::array::from_fn(|_| AtomicU64::new(0)),
                    shared: Mutex::new(Shared {
                        graph: prepared.graph,
                        labels: HashMap::default(),
                        next: Vec::new(),
                        next_parts: Vec::new(),
                        frontier_bytes: Default::default(),
                        worker_pending: Vec::new(),
                        candidate_parts: Vec::new(),
                        candidate_guesses: 0,
                        at_once_edges: Vec::new(),
                        joined: Default::default(),
                    }),
                };
                assert_eq!(search.seen.is_exact(), exact);
                for (table, budget_cap) in [(32_768, 32_768), (131_072, 65_536)] {
                    let expected = match entries {
                        Some(n) if exact => n,
                        Some(n) => n.min(table),
                        None if exact && !disabled => budget_cap,
                        None => table,
                    };
                    assert_eq!(
                        search.recent_cap(table),
                        expected,
                        "exact={exact}, disabled={disabled}, entries={entries:?}, table={table}"
                    );
                }
                search.memory_limit = None;
                search.sweep_ceiling = search.memory_limit;
                assert_eq!(
                    search.recent_cap(131_072),
                    match entries {
                        Some(n) if exact => n,
                        Some(n) => n.min(131_072),
                        None => 131_072,
                    }
                );
                {
                    let shared = search.shared.lock().unwrap();
                    let before =
                        estimated_graph_bytes(&shared.graph, search.seen, shared.frontier_bytes);
                    let reserve = search.reserve_sweep_temp(&shared).unwrap();
                    let held = search
                        .seen
                        .recent_sweep_reservation()
                        .load(Ordering::Acquire);
                    assert!(held >= 41 * std::mem::size_of::<usize>());
                    assert!(
                        estimated_graph_bytes(&shared.graph, search.seen, shared.frontier_bytes)
                            >= before.saturating_add(held)
                    );
                    drop(reserve);
                    assert_eq!(
                        search
                            .seen
                            .recent_sweep_reservation()
                            .load(Ordering::Acquire),
                        0
                    );
                }
                let (base, additional) = {
                    let shared = search.shared.lock().unwrap();
                    let base = memory::estimated_parked_graph_bytes(
                        &shared.graph,
                        search.seen,
                        shared.frontier_bytes,
                    ) + std::mem::size_of::<Search<'_, '_>>()
                        + search.explorer.parked_evaluator_bytes()
                        + shared.graph.prepared_metadata.worker_property_bytes
                        + memory::parked_thread_bytes();
                    let reserve = search.reserve_sweep_temp(&shared).unwrap();
                    let additional = search
                        .seen
                        .recent_sweep_reservation()
                        .load(Ordering::Acquire);
                    drop(reserve);
                    (base, additional)
                };
                search.memory_limit = Some(base.checked_add(additional).unwrap());
                search.sweep_ceiling = search.memory_limit;
                let phase = search.seen.phase_b_live_charge();
                phase.set(1);
                {
                    let shared = search.shared.lock().unwrap();
                    assert!(search.reserve_sweep_temp(&shared).is_err());
                }
                drop(phase);
                {
                    let mut shared = search.shared.lock().unwrap();
                    let saved_state = shared.graph.state_bytes;
                    let saved_shared = shared.graph.shared_bytes;
                    shared.graph.state_bytes = usize::MAX;
                    shared.graph.shared_bytes = 1;
                    assert_eq!(
                        estimated_graph_bytes(&shared.graph, search.seen, shared.frontier_bytes),
                        usize::MAX
                    );
                    assert!(search.reserve_sweep_temp(&shared).is_err());
                    assert_eq!(
                        search
                            .seen
                            .recent_sweep_reservation()
                            .load(Ordering::Acquire),
                        0
                    );
                    shared.graph.state_bytes = saved_state;
                    shared.graph.shared_bytes = saved_shared;
                }
                search.memory_limit = Some(1);
                search.sweep_ceiling = search.memory_limit;
                let shared = search.shared.lock().unwrap();
                assert!(search.reserve_sweep_temp(&shared).is_err());
                assert_eq!(
                    search
                        .seen
                        .recent_sweep_reservation()
                        .load(Ordering::Acquire),
                    0
                );
            }
        }
    }
}
