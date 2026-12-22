use super::*;

pub(super) fn parked_key(search: &Search<'_, '_>, digit: char) -> EncodedState {
    let tagged = search
        .seen
        .longest_key
        .parts()
        .is_some_and(|parts| parts.tagged);
    let arena = ValueArena::default();
    let text = digit.to_string().repeat(29 - usize::from(tagged));
    let key = EncodedState::encode(&State(vec![Value::String(arena.string(&text))]));
    let key = if tagged { key.tagged(0) } else { key };
    assert_eq!(key.as_bytes().len(), 32);
    key
}

pub(super) fn assert_seen_mode(seen: &Visited, fingerprint: bool, symmetric: bool) {
    assert_eq!(seen.is_exact(), !fingerprint);
    assert_eq!(seen.is_flat(), fingerprint);
    assert_eq!(
        seen.longest_key.parts().is_some(),
        fingerprint && !symmetric && !incremental_encoding_disabled_for_fixture()
    );
}

pub(super) fn parked_owner_refusal(
    symmetry: Option<&SymmetryGroup>,
    grow: impl Fn(&mut Shared<'_>) -> (usize, usize),
) {
    with_parked_search(symmetry, false, |search| {
        assert_parked_owner_refusal(search, |_, shared| grow(shared));
    });
}

pub(super) fn assert_parked_owner_refusal<'model>(
    search: &mut Search<'_, 'model>,
    grow: impl FnOnce(&Explorer<'model>, &mut Shared<'model>) -> (usize, usize),
) {
    let mut shared = search.shared.lock().unwrap();
    assert_eq!(shared.graph.labels.capacity(), 0);
    assert_eq!(shared.labels.capacity(), 0);
    let base =
        memory::estimated_parked_graph_bytes(&shared.graph, search.seen, shared.frontier_bytes)
            + std::mem::size_of::<Search<'_, '_>>()
            + search.explorer.parked_evaluator_bytes()
            + shared.graph.prepared_metadata.worker_property_bytes
            + memory::parked_thread_bytes();
    assert_eq!(
        search
            .seen_disk
            .files
            .lock()
            .unwrap()
            .pending_memory_bytes(),
        0
    );
    let reserve = search.reserve_sweep_temp(&shared).unwrap();
    let extra = search
        .seen
        .recent_sweep_reservation()
        .load(Ordering::Acquire);
    drop(reserve);
    assert_eq!(
        search
            .seen
            .recent_sweep_reservation()
            .load(Ordering::Acquire),
        0
    );

    let (already_counted, additional) = grow(search.explorer, &mut shared);
    let lower = base
        .checked_add(extra)
        .unwrap()
        .checked_add(already_counted)
        .unwrap();
    let upper = lower.checked_add(additional).unwrap();
    let limit = lower + (upper - lower) / 2;
    assert!(lower < limit && limit < upper);
    let folder = shared.graph.spill.as_ref().unwrap().path.clone();
    let filenames = || {
        let mut names: Vec<_> = fs::read_dir(&folder)
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .collect();
        names.sort();
        names
    };
    let before_files = filenames();
    let before_runs: usize = search
        .seen_disk
        .files
        .lock()
        .unwrap()
        .runs
        .iter()
        .map(Vec::len)
        .sum();
    drop(shared);
    search.memory_limit = Some(limit);
    search.sweep_ceiling = search.memory_limit;
    let mut shared = search.shared.lock().unwrap();
    let error = search.sweep(&mut shared).unwrap_err().to_string();
    assert!(
        error.contains("reservation exceeds the memory limit"),
        "{error}"
    );
    assert_eq!(
        search
            .seen
            .recent_sweep_reservation()
            .load(Ordering::Acquire),
        0
    );
    assert_eq!(search.seen.recent_pinned(), 1);
    assert_eq!(
        search
            .seen_disk
            .files
            .lock()
            .unwrap()
            .runs
            .iter()
            .map(Vec::len)
            .sum::<usize>(),
        before_runs
    );
    assert_eq!(filenames(), before_files);
}

pub(super) fn with_parked_search(
    symmetry: Option<&SymmetryGroup>,
    cache_off: bool,
    run: impl Fn(&mut Search<'_, '_>),
) {
    let source = include_str!("../../../tests/fixtures/seen_disk/order.tal");
    with_parked_search_source(source, "main", symmetry, cache_off, |search, _, _| {
        run(search)
    });
}

pub(super) fn with_parked_search_source(
    source: &str,
    scenario: &str,
    symmetry: Option<&SymmetryGroup>,
    cache_off: bool,
    run: impl Fn(&mut Search<'_, '_>, &Vec<(String, String, ExprId)>, &Vec<(String, ExprId, bool)>),
) {
    with_parked_search_transport(source, scenario, symmetry, cache_off, true, run);
}

pub(super) fn with_parked_search_transport(
    source: &str,
    scenario: &str,
    symmetry: Option<&SymmetryGroup>,
    cache_off: bool,
    direct: bool,
    run: impl Fn(&mut Search<'_, '_>, &Vec<(String, String, ExprId)>, &Vec<(String, ExprId, bool)>),
) {
    with_unmoved_search_transport(
        source,
        scenario,
        symmetry,
        cache_off,
        direct,
        &[false, true],
        |search, properties, step_properties| {
            let mut shared = search.shared.lock().unwrap();
            search.move_seen(&mut shared, "test").unwrap();
            assert!(search.seen_disk.is_on());
            let key = parked_key(search, '7');
            search.recent_insert(search.seen.key_fingerprint(&key), &key);
            assert_eq!(search.seen.recent_pinned(), 1);
            drop(shared);
            run(search, properties, step_properties);
        },
    )
}

pub(super) fn with_unmoved_flat_search(cache_off: bool, run: impl Fn(&mut Search<'_, '_>)) {
    with_unmoved_search_transport(
        include_str!("../../../tests/fixtures/seen_disk/order.tal"),
        "main",
        None,
        cache_off,
        false,
        &[true],
        |search, _, _| run(search),
    )
}

pub(super) fn with_unmoved_search_transport(
    source: &str,
    scenario: &str,
    symmetry: Option<&SymmetryGroup>,
    cache_off: bool,
    direct: bool,
    modes: &[bool],
    run: impl Fn(&mut Search<'_, '_>, &Vec<(String, String, ExprId)>, &Vec<(String, ExprId, bool)>),
) {
    let checked = check::check(parser::parse("order.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Seen").unwrap();
    let jobs: Vec<_> = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| job.scenario == scenario)
        .cloned()
        .collect();
    assert!(!jobs.is_empty());
    for &fingerprint in modes {
        let arena = ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let mut options = Options {
            workers: 1,
            fingerprint,
            disk_limit_bytes: Some(64 << 20),
            ..Options::default()
        };
        options.disabled_optimizations.recent_cache = cache_off;
        options.direct_io = direct;
        options.disabled_optimizations.direct_io = !direct;
        options.disabled_optimizations.incremental_state_encoding =
            incremental_encoding_disabled_for_fixture();
        let started = Instant::now();
        let prepared = search_setup::prepare(
            &explorer, scenario, &jobs, symmetry, &options, started, None,
        )
        .unwrap_or_else(|_| panic!("preparation failed"));
        assert!(prepared.worker_path);
        let mut search = Search {
            edges: None,
            explorer: &explorer,
            scenario,
            jobs: &jobs,
            spec: "main",
            symmetry,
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
            memory_limit: Some(usize::MAX),
            sweep_ceiling: Some(usize::MAX),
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
        assert_seen_mode(search.seen, fingerprint, symmetry.is_some());
        let mut shared = search.shared.lock().unwrap();
        shared.graph.spill = Some(NativeSpill::new(&options).unwrap());
        drop(shared);
        run(
            &mut search,
            &prepared.property_expressions,
            &prepared.step_property_expressions,
        );
    }
}
