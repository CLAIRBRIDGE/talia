use super::super::blocks::encode_blocks;
use super::*;

#[test]
fn phase_b_charge_covers_multiple_decoded_long_key_readers() {
    let seen = Visited::with_shards(Some(1), true);
    let charge = seen.phase_b_live_charge();
    let path = std::env::temp_dir().join(format!(
        "talia-phase-b-overlap-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    let entries: Vec<Cand> = (0..8u32)
        .map(|n| Cand {
            fp: u128::from(n),
            position: n,
            t: 0,
            token: u64::from(n),
            key: Some(EncodedState::from_bytes(vec![n as u8; 10_000])),
        })
        .collect();
    let mut bytes = Vec::new();
    let first = encode_blocks(&entries[..4], 0, &mut bytes);
    let one = Segment {
        offset: 0,
        bytes: bytes.len() as u64,
        first_block: 0,
        entries: 4,
    };
    let start = bytes.len() as u64;
    encode_blocks(&entries[4..], first, &mut bytes);
    let two = Segment {
        offset: start,
        bytes: bytes.len() as u64 - start,
        first_block: first,
        entries: 4,
    };
    fs::write(&path, &bytes).unwrap();
    let file = File::open(&path).unwrap();
    let mut streams = vec![
        SegmentReader::new(&file, &path, true, one),
        SegmentReader::new(&file, &path, true, two),
    ];
    let held: Vec<Option<Cand>> = streams
        .iter_mut()
        .map(|reader| reader.next().unwrap())
        .collect();
    let mut heap = BinaryHeap::new();
    for (index, cand) in held.iter().enumerate() {
        let cand = cand.as_ref().unwrap();
        heap.push(Reverse((cand.position, cand.t, index)));
    }
    let batch = vec![Cand {
        fp: 99,
        position: 99,
        t: 0,
        token: 99,
        key: Some(EncodedState::from_bytes(vec![9; 12_000])),
    }];
    let live = phase_b_owned_bytes(&streams, &heap, &held, &batch);
    let payload = 8 * 10_000 + 12_000;
    let arrays = streams.capacity() * std::mem::size_of::<SegmentReader<'_>>()
        + held.capacity() * std::mem::size_of::<Option<Cand>>()
        + batch.capacity() * std::mem::size_of::<Cand>()
        + heap.capacity() * std::mem::size_of::<Reverse<(u32, u32, usize)>>();
    assert!(live >= payload + arrays);
    charge.set(live);
    assert!(seen.estimated_bytes() >= live);
    drop(batch);
    drop(held);
    drop(heap);
    drop(streams);
    assert_eq!(seen.phase_b_live_bytes(), live);
    drop(charge);
    assert_eq!(seen.phase_b_live_bytes(), 0);
    drop(file);
    fs::remove_file(path).unwrap();
}

fn with_late_search(
    source: &str,
    deterministic: bool,
    timeout: Option<Duration>,
    run: impl FnOnce(&mut Search<'_, '_>, &level_file::LevelFile, &EncodedState),
) {
    let checked = crate::check::check(crate::parser::parse("late.tal", source).unwrap()).unwrap();
    let compilation = crate::backend::compile(&checked, "Late").unwrap();
    let jobs: Vec<_> = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| job.scenario == "main")
        .cloned()
        .collect();
    let arena = ValueArena::default();
    let prepare_options = Options {
        workers: 1,
        deterministic,
        disk_limit_bytes: Some(64 << 20),
        ..Options::default()
    };
    let options = Options {
        timeout,
        ..prepare_options.clone()
    };
    let mut explorer = Explorer::new(&compilation.source, &checked, &arena);
    let started = Instant::now();
    let prepared = search_setup::prepare(
        &explorer,
        "main",
        &jobs,
        None,
        &prepare_options,
        started,
        None,
    )
    .unwrap_or_else(|_| panic!("preparation failed"));
    let initial = prepared.initial_frontier[0].1.clone();
    explorer.stop = Some(StopContext::new(&options, started, None));
    let mut search = Search {
        edges: None,
        explorer: &explorer,
        scenario: "main",
        jobs: &jobs,
        spec: "main",
        symmetry: None,
        limit: None,
        options: &options,
        started,
        deadline: options.timeout.map(|duration| started + duration),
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
        keep_values: AtomicBool::new(false),
        next_id: AtomicUsize::new(prepared.graph.states.len()),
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
    let folder = {
        let mut shared = search.shared.lock().unwrap();
        shared.graph.spill = Some(NativeSpill::new(&options).unwrap());
        shared.graph.spill.as_ref().unwrap().path.clone()
    };
    let mut writer =
        level_file::LevelWriter::create(folder.join("level-000000.log"), 0, false).unwrap();
    writer
        .push(0, level_file::QUEUED, initial.as_bytes(), &mut |_| Ok(()))
        .unwrap();
    let file = writer.finish(&mut |_| Ok(())).unwrap();
    run(&mut search, &file, &initial);
    let _ = file.remove();
}

#[test]
fn make_late_preserves_evaluation_timeout_without_empty_tool_error() {
    let source = "state x: Int\ninit { x = 0 }\naction a {\n  require any i in 0..128 { i == x + 1000 } || x >= 0\n  next { x' = x + 1 }\n}\nstep { a }\ninvariant ok { x >= 0 }\nspec main {}\n";
    with_late_search(source, false, Some(Duration::ZERO), |search, file, _| {
        let batch = [Cand {
            fp: 0,
            position: 0,
            t: 0,
            token: 0,
            key: None,
        }];
        let error = match search.make_late(file, &batch) {
            Err(error) => error,
            Ok(_) => panic!("expired timeout must stop make_late"),
        };
        assert!(matches!(
            &error,
            SeenError::Runtime(runtime)
                if runtime.stop == Some(StopCause::Timeout) && runtime.message.is_empty()
        ));
        let mut shared = search.shared.lock().unwrap();
        search.stop_seen(&mut shared, error);
        assert!(search.stopped.load(Ordering::Relaxed));
        assert!(shared.graph.timed_out);
        assert!(shared.graph.error.is_none());
        assert!(matches!(
            reporting::Stop::of(&shared.graph, None),
            Some(reporting::Stop::Timeout)
        ));
    });
}

#[test]
fn make_late_preserves_runtime_error_source_span() {
    let source = "state x: Int\ninit {\n  x = 0\n}\naction boom {\n  require x == 0\n  next { x' = 1 // x }\n}\nstep { boom }\ninvariant ok { x >= 0 }\nspec main {}\n";
    with_late_search(source, false, None, |search, file, _| {
        let batch = [Cand {
            fp: 0,
            position: 0,
            t: 0,
            token: 0,
            key: None,
        }];
        let error = match search.make_late(file, &batch) {
            Err(error) => error,
            Ok(_) => panic!("division by zero must fail make_late"),
        };
        assert!(matches!(
            &error,
            SeenError::Runtime(runtime)
                if runtime.stop.is_none()
                    && !runtime.message.is_empty()
                    && runtime.source.line == 7
        ));
        let mut shared = search.shared.lock().unwrap();
        search.stop_seen(&mut shared, error);
        assert!(search.stopped.load(Ordering::Relaxed));
        assert!(!shared.graph.timed_out);
        let stored = shared.graph.error.as_ref().expect("stored runtime error");
        assert_eq!(stored.source.line, 7);
        assert!(!stored.message.is_empty());
    });
}

#[test]
fn store_late_records_stop_cause_from_checked_invariant() {
    let source = "state x: Int\ninit { x = 0 }\nstep { next { x' = x + 1 } }\ninvariant ok { x >= 0 }\nspec main {}\n";
    for deterministic in [false, true] {
        with_late_search(source, deterministic, None, |search, _, initial| {
            let parent = initial.decode_in(search.explorer);
            let mut transitions = Vec::new();
            search
                .explorer
                .successors_into("main", &parent, None, &mut transitions)
                .unwrap();
            let mut env = search.explorer.scenario_environment("main").unwrap();
            let classified = successor::classify(
                search,
                &parent,
                transitions.remove(0),
                &mut env,
                &mut Vec::new(),
            )
            .unwrap();
            let fingerprint = search.seen.key_fingerprint(&classified.key);
            let cand = Cand {
                fp: fp_word(fingerprint),
                position: 0,
                t: 0,
                token: 0,
                key: None,
            };
            let made = Made {
                parent: 0,
                classified,
                fingerprint,
                checked: Err(StopCause::Timeout.error()),
            };
            let mut shared = search.shared.lock().unwrap();
            let folder = shared.graph.spill.as_ref().unwrap().path.clone();
            let mut writer =
                level_file::LevelWriter::create(folder.join("next-level.log"), 1, false).unwrap();
            search
                .store_late(&mut shared, &mut writer, &cand, made, false)
                .unwrap();
            assert!(search.stopped.load(Ordering::Relaxed));
            assert!(shared.graph.timed_out);
            assert!(shared.graph.error.is_none());
            let _ = writer.abandon();
        });
    }
}

#[test]
fn publish_late_preserves_earlier_error_before_later_checked_timeout() {
    let source = "state x: Int\ninit {\n  x = 0\n}\nstep {\n  choose {\n    next { x' = x + 1 }\n    next { x' = x + 2 }\n  }\n}\ninvariant ok { x >= 0 }\nspec main {}\n";
    for deterministic in [false, true] {
        with_late_search(source, deterministic, None, |search, _, initial| {
            let parent = initial.decode_in(search.explorer);
            let mut transitions = Vec::new();
            search
                .explorer
                .successors_into("main", &parent, None, &mut transitions)
                .unwrap();
            assert_eq!(transitions.len(), 2);
            let mut env = search.explorer.scenario_environment("main").unwrap();
            let first = successor::classify(
                search,
                &parent,
                transitions.remove(0),
                &mut env,
                &mut Vec::new(),
            )
            .unwrap();
            let second = successor::classify(
                search,
                &parent,
                transitions.remove(0),
                &mut env,
                &mut Vec::new(),
            )
            .unwrap();
            let first_fp = search.seen.key_fingerprint(&first.key);
            let second_fp = search.seen.key_fingerprint(&second.key);
            let batch = [
                Cand {
                    fp: fp_word(first_fp),
                    position: 0,
                    t: 0,
                    token: 0,
                    key: None,
                },
                Cand {
                    fp: fp_word(second_fp),
                    position: 0,
                    t: 1,
                    token: 1,
                    key: None,
                },
            ];
            let earlier = RuntimeError {
                stop: None,
                message: "division by zero".into(),
                source: Span {
                    file: "late.tal".into(),
                    line: 11,
                    column: 16,
                    start: 0,
                    end: 0,
                    node: None,
                },
            };
            let made = vec![
                Some(Made {
                    parent: 0,
                    classified: first,
                    fingerprint: first_fp,
                    checked: Err(earlier),
                }),
                Some(Made {
                    parent: 0,
                    classified: second,
                    fingerprint: second_fp,
                    checked: Err(StopCause::Timeout.error()),
                }),
            ];
            let folder = search
                .shared
                .lock()
                .unwrap()
                .graph
                .spill
                .as_ref()
                .unwrap()
                .path
                .clone();
            let mut writer =
                level_file::LevelWriter::create(folder.join("next-level.log"), 1, false).unwrap();
            let end = search.publish_late(&mut writer, &batch, made, 0).unwrap();
            assert!(matches!(end, LateEnd::Stopped));
            let shared = search.shared.lock().unwrap();
            assert!(!shared.graph.timed_out);
            let stored = shared.graph.error.as_ref().expect("earlier error kept");
            assert_eq!(stored.message, "division by zero");
            assert_eq!(stored.source.line, 11);
            let _ = writer.abandon();
        });
    }
}
