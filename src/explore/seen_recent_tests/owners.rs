use super::*;

#[test]
fn label_ledger_refuses_parked_sweep_before_publication_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    parked_owner_refusal(None, |shared| {
        fn index_ledger(capacity: usize) -> usize {
            type Entry<'a> = (TransitionLabel<'a>, u32);
            let buckets = (capacity * 8 / 7).next_power_of_two();
            let align = std::mem::align_of::<Entry<'_>>().max(16);
            let offset = (buckets * std::mem::size_of::<Entry<'_>>() + align - 1) & !(align - 1);
            offset + buckets + 16
        }
        let span = Arc::new(Span {
            file: "fixture.tal".to_string(),
            line: 1,
            column: 1,
            start: 0,
            end: 1,
            node: None,
        });
        for i in 0..256 {
            let label = TransitionLabel {
                action: SymbolId(i),
                arguments: vec![(SymbolId(0), Value::Int(1)); 64],
                source: Arc::clone(&span),
                edge: Arc::clone(&span),
                instances: Arc::from(vec![ActionInstance {
                    symbol: SymbolId(0),
                    arguments: vec![Value::Int(2); 8],
                }]),
            };
            shared.graph.labels.push(label.clone());
            shared.labels.insert(label, i as u32);
        }
        let old_outer = shared.graph.labels.capacity() * std::mem::size_of::<TransitionLabel<'_>>();
        let argument_bytes = |label: &TransitionLabel<'_>| {
            label.arguments.capacity() * std::mem::size_of::<(SymbolId, Value<'_>)>()
        };
        let independent = index_ledger(shared.labels.capacity())
            + shared.labels.keys().map(argument_bytes).sum::<usize>()
            + shared
                .graph
                .labels
                .iter()
                .map(argument_bytes)
                .sum::<usize>();
        (old_outer, independent)
    });
}

#[test]
fn inline_search_sets_the_parked_sweep_boundary_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    use std::mem::{size_of, size_of_val};

    with_parked_search(None, false, |search| {
        let shared = search.shared.lock().unwrap();
        let base =
            memory::estimated_parked_graph_bytes(&shared.graph, search.seen, shared.frontier_bytes);
        let shared_and_graph = size_of_val(&search.shared);
        let other_search_fields = size_of::<Search<'_, '_>>() - shared_and_graph;
        assert!(shared_and_graph >= size_of::<Graph<'_>>());
        assert!(other_search_fields > 0);
        let current = base
            + search.explorer.parked_evaluator_bytes()
            + memory::parked_thread_bytes()
            + shared_and_graph
            + other_search_fields
            + shared.graph.prepared_metadata.worker_property_bytes;
        drop(shared);
        assert_parked_sweep_threshold(search, current);
    });
}

#[test]
fn prepared_property_buffers_set_parked_sweep_threshold_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    use std::mem::size_of;

    let source = include_str!("../../../tests/fixtures/seen_disk/order.tal");
    with_parked_search_source(
        source,
        "main",
        None,
        false,
        |search, properties, step_properties| {
            assert!(!properties.is_empty() && !step_properties.is_empty());
            assert!(properties.capacity() > properties.len());
            assert!(step_properties.capacity() > step_properties.len());
            let slots = properties.capacity() * size_of::<(String, String, ExprId)>()
                + step_properties.capacity() * size_of::<(String, ExprId, bool)>();
            let strings = properties
                .iter()
                .map(|(name, kind, _)| name.capacity() + kind.capacity())
                .sum::<usize>()
                + step_properties
                    .iter()
                    .map(|(name, _, _)| name.capacity())
                    .sum::<usize>();
            assert!(strings > 0);
            let shared = search.shared.lock().unwrap();
            let current = memory::estimated_parked_graph_bytes(
                &shared.graph,
                search.seen,
                shared.frontier_bytes,
            ) + size_of::<Search<'_, '_>>()
                + search.explorer.parked_evaluator_bytes()
                + memory::parked_thread_bytes()
                + slots
                + strings;
            drop(shared);
            assert_parked_sweep_threshold(search, current);
        },
    );
}

fn assert_parked_sweep_threshold(search: &mut Search<'_, '_>, current: usize) {
    let shared = search.shared.lock().unwrap();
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

    search.memory_limit = Some(current + extra - 1);
    search.sweep_ceiling = search.memory_limit;
    let mut shared = search.shared.lock().unwrap();
    let error = search.sweep(&mut shared).unwrap_err().to_string();
    assert_eq!(
        error,
        format!(
            "seen sweep temporary reservation exceeds the memory limit: {current} + {extra} bytes"
        )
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
    drop(shared);

    search.memory_limit = Some(current + extra);
    search.sweep_ceiling = search.memory_limit;
    let shared = search.shared.lock().unwrap();
    let reserve = search.reserve_sweep_temp(&shared).unwrap();
    assert_eq!(
        search
            .seen
            .recent_sweep_reservation()
            .load(Ordering::Acquire),
        extra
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

#[test]
fn one_worker_plan_per_search_sets_parked_sweep_threshold_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    with_parked_search(None, false, |search| {
        assert!(search.analysis.get().is_none());
        let before = {
            let shared = search.shared.lock().unwrap();
            memory::estimated_parked_graph_bytes(&shared.graph, search.seen, shared.frontier_bytes)
                + std::mem::size_of_val(search)
                + search.explorer.parked_evaluator_bytes()
                + memory::parked_thread_bytes()
                + shared.graph.prepared_metadata.worker_property_bytes
        };
        let plans = std::thread::scope(|scope| {
            let first = scope.spawn(|| checks::analysis(search));
            let second = scope.spawn(|| checks::analysis(search));
            [first.join().unwrap(), second.join().unwrap()]
        });
        assert!(std::ptr::eq(plans[0], plans[1]));
        assert!(std::ptr::eq(plans[0], search.analysis.get().unwrap()));
        let bytes = plans[0].owned_bytes();
        assert!(bytes > 0);
        assert_parked_sweep_threshold(search, before + bytes);
    });
}

#[test]
fn retained_arena_table_refuses_parked_sweep_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    with_parked_search(None, false, |search| {
        assert_parked_owner_refusal(search, |explorer, _| {
            let arena = explorer.arena;
            let ordinary = arena.allocated_bytes();
            let previously_covered = ordinary.saturating_sub(arena.parked_bytes());
            let retained = value_arena::retain_test_shard_capacity(arena);
            assert_eq!(arena.allocated_bytes(), ordinary);
            (0, retained.checked_sub(previously_covered).unwrap())
        });
    });
}

#[test]
fn parked_vector_capacity_refuses_sweep_before_publication_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    parked_owner_refusal(None, |shared| {
        shared.next.reserve_exact(256);
        shared.next_parts.reserve_exact(256);
        shared.worker_pending.reserve_exact(256);
        shared.candidate_parts.reserve_exact(256);
        let bytes = shared.next.capacity() * std::mem::size_of::<LevelEntry<'_>>()
            + shared.next_parts.capacity() * std::mem::size_of::<Vec<FrontierEntry<'_>>>()
            + shared.worker_pending.capacity() * std::mem::size_of::<Vec<PendingState>>()
            + shared.candidate_parts.capacity() * std::mem::size_of::<Buffers>();
        (0, bytes)
    });
}

#[test]
fn graph_metadata_refuses_sweep_before_publication_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    parked_owner_refusal(None, |shared| {
        let graph = &mut shared.graph;
        let old = graph.transitions_by_site.actions.capacity() * std::mem::size_of::<usize>()
            + graph.scenario.capacity();
        graph.transitions_by_site.actions.reserve(2048);
        graph.scenario.reserve(4096);
        let new = graph.transitions_by_site.actions.capacity() * std::mem::size_of::<usize>()
            + graph.scenario.capacity();
        (0, new - old)
    });
}

#[test]
fn joined_worker_keeps_nested_cache_allocations_at_the_sweep_boundary() {
    let _slabs = row_slab::test_pin::pin(0);
    use std::mem::size_of;

    with_parked_search(None, false, |search| {
        let explorer = search.explorer;
        std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    explorer.with_worker_caches(|| {
                        explorer.action_relations.with(|table| {
                            table.values.clear();
                            table.values.reserve(1);
                        });
                    })
                })
                .join()
                .unwrap();
        });

        let before = explorer.parked_worker_caches_bytes();
        let shared = search.shared.lock().unwrap();
        let base =
            memory::estimated_parked_graph_bytes(&shared.graph, search.seen, shared.frontier_bytes)
                + size_of::<Search<'_, '_>>()
                + explorer.parked_evaluator_bytes()
                + shared.graph.prepared_metadata.worker_property_bytes
                + memory::parked_thread_bytes();
        let reserve = search.reserve_sweep_temp(&shared).unwrap();
        let extra = search
            .seen
            .recent_sweep_reservation()
            .load(Ordering::Acquire);
        drop(reserve);
        drop(shared);

        let fields = 8192;
        let capture_bytes = fields * size_of::<(SymbolId, Value<'_>)>();
        search.memory_limit = Some(base + extra + capture_bytes - 1);
        search.sweep_ceiling = search.memory_limit;
        let shared = search.shared.lock().unwrap();
        let reserve = search.reserve_sweep_temp(&shared).unwrap();
        drop(reserve);
        drop(shared);

        std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    explorer.with_worker_caches(|| {
                        explorer.action_relations.with(|table| {
                            let key = EvalCacheKey {
                                symbol: SymbolId(0),
                                arguments: Vec::new(),
                                captures: vec![(SymbolId(7), Value::Int(7)); fields],
                            };
                            table.values.insert(key, HashSet::default());
                        });
                    })
                })
                .join()
                .unwrap();
        });
        assert_eq!(
            explorer.parked_worker_caches_bytes(),
            before + capture_bytes
        );

        let mut shared = search.shared.lock().unwrap();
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
        let runs = || {
            search
                .seen_disk
                .files
                .lock()
                .unwrap()
                .runs
                .iter()
                .map(Vec::len)
                .sum::<usize>()
        };
        let before_runs = runs();
        let error = search.sweep(&mut shared).unwrap_err().to_string();
        assert!(
            error.contains("reservation exceeds the memory limit"),
            "{error}"
        );
        assert_eq!(search.seen.recent_pinned(), 1);
        assert_eq!(
            search
                .seen
                .recent_sweep_reservation()
                .load(Ordering::Acquire),
            0
        );
        assert_eq!(runs(), before_runs);
        assert_eq!(filenames(), before_files);
    });
}
