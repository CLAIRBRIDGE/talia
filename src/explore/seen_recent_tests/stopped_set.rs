use super::*;

#[test]
fn stopped_set_ledger_refuses_parked_sweep_before_publication_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    fn ledger(capacity: usize) -> usize {
        if capacity == 0 {
            return 0;
        }
        let buckets = if capacity <= 3 {
            4
        } else if capacity <= 7 {
            8
        } else {
            (capacity * 8 / 7).next_power_of_two()
        };
        let offset = (buckets * std::mem::size_of::<usize>() + 15) & !15;
        offset + buckets + 16
    }

    let source = include_str!("../../../tests/fixtures/seen_disk/order.tal");
    let checked = check::check(parser::parse("order.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Seen").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let jobs = &compilation.artifacts.jobs;
    for fingerprint in [false, true] {
        let options = Options {
            workers: 1,
            fingerprint,
            disk_limit_bytes: Some(64 << 20),
            disabled_optimizations: DisabledOptimizations {
                incremental_state_encoding: incremental_encoding_disabled_for_fixture(),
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
        assert_seen_mode(search.seen, fingerprint, false);
        let mut shared = search.shared.lock().unwrap();
        shared.graph.spill = Some(NativeSpill::new(&options).unwrap());
        search.move_seen(&mut shared, "test").unwrap();
        assert!(search.seen_disk.is_on());
        let key = parked_key(&search, '7');
        search.recent_insert(search.seen.key_fingerprint(&key), &key);
        assert_eq!(search.seen.recent_pinned(), 1);
        assert_eq!(shared.graph.constraint_stopped.capacity(), 0);
        assert_eq!(shared.graph.action_stopped.capacity(), 0);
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

        shared.graph.constraint_stopped.extend(0..20_000);
        shared.graph.action_stopped.extend(20_000..25_000);
        let c = shared.graph.constraint_stopped.capacity();
        let a = shared.graph.action_stopped.capacity();
        let old = (c + a) * (std::mem::size_of::<usize>() + 1);
        let independent = ledger(c) + ledger(a);
        assert!(independent > old);
        let lower = base.checked_add(extra).unwrap().checked_add(old).unwrap();
        let upper = base
            .checked_add(extra)
            .unwrap()
            .checked_add(independent)
            .unwrap();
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
}
