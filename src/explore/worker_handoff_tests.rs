use super::*;

fn with_search(
    fingerprint: bool,
    unordered: bool,
    test: impl for<'a, 'model> FnOnce(Search<'a, 'model>, Vec<LevelEntry<'model>>),
) {
    let source = include_str!("../../tests/fixtures/level_disk/midlevel.tal");
    let checked = check::check(parser::parse("handoff.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Handoff").unwrap();
    let options = Options {
        workers: 4,
        disabled_optimizations: DisabledOptimizations {
            direct_io: true,
            frontier_order: unordered,
            ..Default::default()
        },
        fingerprint,
        ..Options::default()
    };
    let arena = ValueArena::default();
    let mut explorer = Explorer::new(&compilation.source, &checked, &arena);
    explorer.value_collection = true;
    let started = Instant::now();
    let jobs = &compilation.artifacts.jobs;
    let prepared = search_setup::prepare(&explorer, "main", jobs, None, &options, started, None)
        .unwrap_or_else(|_| panic!("preparation failed"));
    let initial_count = prepared.graph.states.len();
    let cancelled = AtomicBool::new(false);
    let search = Search {
        edges: None,
        explorer: &explorer,
        scenario: "main",
        jobs,
        spec: "main",
        symmetry: None,
        limit: Some(ExploreLimit {
            max_duration: Duration::MAX,
            max_states: usize::MAX,
            cancelled: &cancelled,
        }),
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
        next_id: AtomicUsize::new(initial_count),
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
    let initial = prepared.initial_frontier;
    let _ = initial::check(&search, &initial);
    let entries = initial
        .into_iter()
        .map(|(id, encoded)| LevelEntry::new((id, encoded, None)))
        .collect();
    test(search, entries);
}

fn exercise_handoff(fingerprint: bool, unordered: bool) {
    with_search(fingerprint, unordered, |search, entries| {
        let probe = frontier::KeptProbe::new();
        assert!(
            search
                .expand_ram_level(
                    entries,
                    0,
                    &mut |work, _| {
                        search.expand_level(&work);
                        work
                    },
                    &mut None,
                )
                .is_none()
        );
        let entries = std::mem::take(&mut search.shared.lock().unwrap().next);
        assert_eq!(probe.live(), 8);
        let entries = if unordered {
            let mut indexed: Vec<_> = entries.into_iter().enumerate().collect();
            indexed.sort_by_key(|(index, _)| index % 2);
            indexed.into_iter().map(|(_, entry)| entry).collect()
        } else {
            entries
        };
        let taken = if unordered { 4 } else { 1 };
        let file = search
            .expand_ram_level(
                entries,
                1,
                &mut |mut work, count| {
                    assert_eq!(count, 4);
                    work.join_after = Some(taken);
                    search.expand_level(&work);
                    assert_eq!(work.cursor.load(Ordering::Relaxed), taken);
                    assert!(work.spill_requested.load(Ordering::Relaxed));
                    let shared = search.shared.lock().unwrap();
                    assert!(
                        shared
                            .next_parts
                            .iter()
                            .flatten()
                            .any(|entry| entry.2.is_some())
                    );
                    assert!(
                        work.frontier[taken..]
                            .iter_mut()
                            .all(|entry| entry.get().2.is_some())
                    );
                    work
                },
                &mut None,
            )
            .expect("an interior join moves its suffix");
        assert!(search.disk.is_on());
        assert_eq!(
            probe.live(),
            0,
            "the merge must not keep decoded successors"
        );
        assert_eq!(file.waiting(), 8 - taken);
        if unordered {
            assert_eq!(file.records(), 7, "four queued odds and three gaps");
            let mut reader = level_file::LevelReader::open(&file).unwrap();
            let mut ids = Vec::new();
            loop {
                match reader.next_block(&|| false).unwrap() {
                    level_file::LevelRead::Block(states) => {
                        ids.extend(states.into_iter().map(|(id, _)| id));
                    }
                    level_file::LevelRead::End => break,
                    level_file::LevelRead::Stopped => panic!("unexpected stop"),
                }
            }
            assert_eq!(ids, [9, 11, 13, 15]);
        }
        let explorer = search.explorer;
        explorer.next_value_collection.store(0, Ordering::Relaxed);
        let mut next = Some(file);
        let mut level = 1;
        while let Some(file) = next.take() {
            next = search.expand_disk_level(file, level, &mut |work, _| {
                search.expand_level(&work);
                work
            });
            level += 1;
            let mut shared = search.shared.lock().unwrap();
            assert!(shared.next.is_empty());
            assert!(shared.next_parts.is_empty());
            assert!(shared.graph.error.is_none());
            if next.as_ref().is_some_and(|file| file.waiting() == 0) {
                let file = next.take().unwrap();
                shared.graph.spill.as_mut().unwrap().release(file.remove());
            }
            drop(shared);
            explorer.next_value_collection.store(0, Ordering::Relaxed);
        }
        assert!(probe.collections() > 0);
        assert_eq!(probe.live(), 0);
        let shared = search.shared.lock().unwrap();
        assert_eq!(shared.graph.states.len(), 18);
        assert_eq!(shared.graph.transitions, 17);
        assert!(!shared.graph.incomplete);
        for id in 0..shared.graph.states.len() {
            let state = graph_state(explorer, &shared.graph, id).unwrap();
            let encoded = EncodedState::encode(&state);
            assert!(!encoded.as_bytes().is_empty());
            if let Some(parent) = shared.graph.parents.get(id).unwrap().unwrap() {
                assert!(parent.state() < id);
            }
        }
    });
}

#[test]
fn midlevel_handoff_drops_kept_values_before_collection() {
    for fingerprint in [false, true] {
        exercise_handoff(fingerprint, false);
    }
}

#[test]
fn midlevel_unordered_suffix_with_gaps_preserves_counts_and_replays() {
    for fingerprint in [false, true] {
        exercise_handoff(fingerprint, true);
    }
}

#[test]
fn midlevel_stop_at_join_never_moves_or_holds() {
    for fingerprint in [false, true] {
        for cancel in [false, true] {
            with_search(fingerprint, false, |search, entries| {
                let file = search.expand_ram_level(
                    entries,
                    0,
                    &mut |mut work, _| {
                        work.join_after = Some(1);
                        search.expand_level(&work);
                        assert_eq!(work.cursor.load(Ordering::Relaxed), 1);
                        if cancel {
                            search
                                .limit
                                .unwrap()
                                .cancelled
                                .store(true, Ordering::Relaxed);
                        } else {
                            search.stop_at_limit();
                        }
                        work
                    },
                    &mut None,
                );
                assert!(file.is_none());
                assert!(!search.disk.is_on());
                let shared = search.shared.lock().unwrap();
                assert!(shared.graph.spill.is_none());
                assert!(shared.graph.incomplete);
                assert!(search.stopped.load(Ordering::Relaxed));
                assert!(shared.worker_pending.is_empty());
                assert_eq!(shared.graph.states.len(), 9);
                assert_eq!(shared.graph.transitions, 1);
            });
        }
    }
}

#[cfg(feature = "native")]
#[test]
fn rejected_ids_leave_the_next_id_at_the_ceiling() {
    for early in [false, true] {
        for bounded in [false, true] {
            with_search(false, false, |search, entries| {
                let mut options = search.options.clone();
                options.disabled_optimizations.edge_ids_at_once = !early;
                let search = Search {
                    options: &options,
                    limit: search.limit.filter(|_| bounded),
                    ..search
                };
                assert_eq!(search.claim_ids(), early);
                let ceiling = crate::explore::id_limit::max_ids();
                search.next_id.store(ceiling, Ordering::Relaxed);
                search.expand_level(&LevelWork::new(entries));
                let shared = search.shared.lock().unwrap();
                let error = shared.graph.error.as_ref().unwrap().to_string();
                assert!(crate::explore::id_limit::is_limit_error(&error), "{error}");
                assert!(search.stopped.load(Ordering::Relaxed));
                assert!(shared.worker_pending.is_empty());
                assert_eq!(search.next_id.load(Ordering::Relaxed), ceiling);
            });
        }
    }
}

#[cfg(feature = "native")]
#[test]
fn concurrent_rejected_claims_keep_the_valid_id_prefix() {
    let ceiling = crate::explore::id_limit::max_ids();
    for cap in [None, Some(ceiling - 1), Some(ceiling), Some(ceiling + 1)] {
        with_search(false, false, |mut search, _| {
            search.limit = cap.map(|max_states| ExploreLimit {
                max_states,
                ..search.limit.unwrap()
            });
            search.next_id.store(ceiling - 2, Ordering::Relaxed);
            let start = std::sync::Barrier::new(8);
            let mut accepted = thread::scope(|scope| {
                let handles: Vec<_> = (0..8)
                    .map(|_| {
                        scope.spawn(|| {
                            start.wait();
                            search.with_claim_id(|take_id| take_id())
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .filter_map(|handle| handle.join().unwrap())
                    .collect::<Vec<_>>()
            });
            accepted.sort_unstable();
            let end = cap.unwrap_or(ceiling).min(ceiling);
            assert_eq!(accepted, (ceiling - 2..end).collect::<Vec<_>>());
            let exhausted = cap.is_none_or(|limit| limit > ceiling);
            assert_eq!(search.stopped.load(Ordering::Relaxed), exhausted);
            assert_eq!(search.next_id.load(Ordering::Relaxed), end);
        });
    }
}

#[cfg(feature = "native")]
#[test]
fn exhausted_claim_reports_only_after_leaving_the_shard() {
    for provisional in [false, true] {
        with_search(false, false, |mut search, _| {
            let ceiling = if provisional {
                search.renum = Some(renumber::LevelKeys::new());
                crate::explore::id_limit::MAX_IDS
            } else {
                crate::explore::id_limit::max_ids()
            };
            assert_eq!(search.limit_deferred(), provisional);
            search.next_id.store(ceiling, Ordering::Relaxed);
            search.with_claim_id(|take_id| {
                assert!(take_id().is_none());
                assert_eq!(search.next_id.load(Ordering::Relaxed), ceiling);
                assert!(!search.stopped.load(Ordering::Relaxed));
                assert!(search.shared.lock().unwrap().graph.error.is_none());
            });
            assert!(search.stopped.load(Ordering::Relaxed));
            let shared = search.shared.lock().unwrap();
            let message = shared.graph.error.as_ref().unwrap().to_string();
            assert!(crate::explore::id_limit::is_limit_error(&message));
        });
    }
}
