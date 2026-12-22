use super::*;
use crate::{backend, check, parser};

#[path = "seen_disk_test_report.rs"]
mod report;

#[cfg(unix)]
#[test]
fn seen_file_names_keep_non_utf8_path_and_sequence_width() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let folder = Path::new(OsStr::from_bytes(b"/work/spill-\xff"));
    let mut files = Files::default();
    let run = files.try_file_name(folder, "run", 7).unwrap();
    assert_eq!(
        run.as_os_str().as_bytes(),
        b"/work/spill-\xff/run-007-00000001"
    );
    assert_eq!(try_clone_path(&run).unwrap(), run);

    files.next_file = u64::MAX - 1;
    let bucket = files.try_file_name(folder, "move", 255).unwrap();
    assert_eq!(
        bucket.as_os_str().as_bytes(),
        b"/work/spill-\xff/move-255-18446744073709551615"
    );
    assert_eq!(
        files.try_file_name(folder, "run", 0).unwrap_err(),
        "the seen file sequence is exhausted"
    );
}

fn compiled(name: &str, source: &str) -> (crate::check::Checked, backend::Compilation) {
    let checked = check::check(parser::parse(name, source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Seen").unwrap();
    (checked, compilation)
}

fn successor_list<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    state: &State<'a>,
) -> Vec<(String, EncodedState)> {
    explorer
        .successors(scenario, state)
        .unwrap()
        .into_iter()
        .map(|transition| {
            (
                format!("{:?}", transition.label()),
                EncodedState::encode(&transition.successor),
            )
        })
        .collect()
}

#[test]
fn successor_order_threads() {
    let models = [
        (
            "ring.tal",
            include_str!("../../tests/fixtures/seen_disk/ring.tal"),
            "main",
        ),
        (
            "paxos.tal",
            include_str!("../../tests/fixtures/symmetry/paxos-shaped.tal"),
            "b1",
        ),
        (
            "grid.tal",
            include_str!("../../tests/fixtures/level_disk/grid.tal"),
            "main",
        ),
    ];
    for (name, source, scenario) in models {
        let (checked, compilation) = compiled(name, source);
        let arena = ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let mut seen = std::collections::HashSet::new();
        let mut queue: std::collections::VecDeque<EncodedState> = explorer
            .initial_states(scenario)
            .unwrap()
            .iter()
            .map(EncodedState::encode)
            .collect();
        let mut lists = Vec::new();
        while let Some(encoded) = queue.pop_front() {
            if lists.len() == 300 || !seen.insert(encoded.clone()) {
                continue;
            }
            let state = encoded.decode_in(&explorer);
            let made = explorer.with_worker_caches(|| successor_list(&explorer, scenario, &state));
            queue.extend(made.iter().map(|(_, next)| next.clone()));
            lists.push((encoded, made));
        }
        thread::scope(|scope| {
            for _ in 0..3 {
                scope.spawn(|| {
                    explorer.with_worker_caches(|| {
                        for (encoded, made) in lists.iter().rev() {
                            let state = encoded.decode_in(&explorer);
                            assert_eq!(
                                &successor_list(&explorer, scenario, &state),
                                made,
                                "{name}"
                            );
                        }
                    })
                });
            }
        });
        assert!(lists.len() > 3, "{name}");
    }
}

const RULE_MODEL: &str = r#"
state a: Int
state b: Int
init {
  a = 0
  b = 0
}
action a_up {
  require a < 259
  next { a' = a + 1 }
}
action b_up {
  require b < 259
  next { b' = b + 1 }
}
step {
  choose {
    a_up
    b_up
  }
}
invariant corner { !(a == 259 && b == 259) }
spec main { allow Deadlock }
"#;

static ENGINE_LOG_TESTS: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[test]
fn the_move_rule_moves_a_table_over_the_floor() {
    let _log = ENGINE_LOG_TESTS.lock().unwrap_or_else(|e| e.into_inner());
    let (checked, compilation) = compiled("rule.tal", RULE_MODEL);
    let run = |options: &Options| {
        check_with_options(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            options,
            true,
        )
        .json()
    };
    let mut options = Options {
        workers: 1,
        fingerprint: true,
        visited_shards: Some(1),
        disabled_optimizations: DisabledOptimizations {
            incremental_state_encoding: incremental_encoding_disabled_for_fixture(),
            level_block_compression: level_compression_disabled_for_fixture(),
            ..Default::default()
        },
        ..Default::default()
    };
    let ram = run(&options);
    let before = MOVES.load(Ordering::Relaxed);
    options.memory_limit_mb = Some(0);
    let folder = crate::explore::storage::SpillDirectory(
        std::env::temp_dir().join(format!("talia-encoding-rule-{}", std::process::id())),
    );
    fs::create_dir(&folder.0).unwrap();
    let log = folder.0.join("engine.jsonl");
    crate::observe::begin_engine_log(&log, "encoding-library-fixture", true).unwrap();
    let disk = run(&options);
    crate::observe::end_engine_log().unwrap();
    let legacy = options.disabled_optimizations.incremental_state_encoding;
    let report = report::with_checked_fingerprint_risk(&disk, legacy);
    assert_eq!(report, report::with_checked_fingerprint_risk(&ram, legacy));
    assert!(
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .any(|job| { job["actual"] == "Counterexample" && job["trace"]["steps"].is_array() })
    );
    let events: Vec<serde_json::Value> = fs::read_to_string(&log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert!(
        events
            .iter()
            .any(|event| event["event"] == "spill" && event["complete"] == true)
    );
    assert!(events.iter().any(|event| {
        event["event"] == "level_file_written" && event["physical_bytes"].as_u64().unwrap() > 0
    }));
    assert!(events.iter().any(|event| event["event"] == "seen_move"));
    let total = |field: &str| {
        events
            .iter()
            .filter(|event| event["event"] == "incremental_encoding")
            .map(|event| event[field].as_u64().unwrap())
            .sum::<u64>()
    };
    let successors = total("successors");
    let materialized = total("materialized");
    let bytes = total("materialized_bytes");
    let classifications = total("classification_lookups");
    assert_eq!(successors > 0, !incremental_encoding_disabled_for_fixture());
    eprintln!(
        "library incremental: successors={successors} materialized={materialized} bytes={bytes} classifications={classifications}"
    );
    assert!(
        MOVES.load(Ordering::Relaxed) > before,
        "the rule did not move the seen set"
    );
}

#[test]
fn direct_filter_admits_covered_misses_after_the_move() {
    let _log = ENGINE_LOG_TESTS.lock().unwrap_or_else(|e| e.into_inner());
    let source = RULE_MODEL.replace("!(a == 259 && b == 259)", "a <= 259 && b <= 259");
    let (checked, compilation) = compiled("filter-rule.tal", &source);
    let folder = crate::explore::storage::SpillDirectory(
        std::env::temp_dir().join(format!("talia-filter-rule-{}", std::process::id())),
    );
    fs::create_dir(&folder.0).unwrap();
    let log = folder.0.join("engine.jsonl");
    let mut options = Options {
        workers: 1,
        fingerprint: true,
        visited_shards: Some(1),
        memory_limit_mb: Some(0),
        disabled_optimizations: DisabledOptimizations {
            incremental_state_encoding: incremental_encoding_disabled_for_fixture(),
            level_block_compression: level_compression_disabled_for_fixture(),
            ..Default::default()
        },
        ..Default::default()
    };
    let run = |options: &Options| {
        crate::observe::begin_engine_log(&log, "filter-library-fixture", true).unwrap();
        let report = check_with_options(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            options,
            true,
        )
        .json();
        crate::observe::end_engine_log().unwrap();
        let events: Vec<serde_json::Value> = fs::read_to_string(&log)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let total = |field: &str| {
            events
                .iter()
                .filter(|event| event["event"] == "level_file_written")
                .map(|event| event[field].as_u64().unwrap())
                .sum::<u64>()
        };
        let blocks = total("compressed_blocks");
        let logical = total("logical_bytes");
        let physical = total("physical_bytes");
        assert!(logical > 0);
        if options.disabled_optimizations.level_block_compression {
            assert_eq!((blocks, physical), (0, logical));
        } else {
            assert!(blocks > 0 && physical < logical);
        }
        eprintln!(
            "library level storage: compressed_blocks={blocks} logical={logical} physical={physical}"
        );
        let stored = events
            .iter()
            .filter(|event| event["event"] == "filter_direct")
            .map(|event| event["stored"].as_u64().unwrap())
            .sum::<u64>();
        (report, stored)
    };
    let (off, off_stored) = run(&options);
    assert_eq!(off_stored, 0);
    match std::env::var("TALIA_TEST_STORAGE_FILTER_ARM").as_deref() {
        Ok("off") => eprintln!("library filter_direct.stored: OFF={off_stored}"),
        Ok("a") | Err(std::env::VarError::NotPresent) => {
            options.seen_filter_entries = Some(131_072);
            options.seen_filter_direct = true;
            let (on, on_stored) = run(&options);
            assert!(on_stored > 0);
            assert_eq!(on, off);
            eprintln!("library filter_direct.stored: OFF={off_stored} A={on_stored}");
        }
        arm => panic!("invalid storage filter arm: {arm:?}"),
    }
}

#[test]
fn the_disk_limit_ends_a_moved_search_with_an_error() {
    let (checked, compilation) = compiled("rule.tal", RULE_MODEL);
    let run = |options: &Options| {
        check_with_options(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            options,
            true,
        )
        .json()
    };
    let mut options = Options {
        workers: 1,
        fingerprint: true,
        visited_shards: Some(1),
        disabled_optimizations: DisabledOptimizations {
            incremental_state_encoding: incremental_encoding_disabled_for_fixture(),
            ..Default::default()
        },
        ..Default::default()
    };
    let ram = run(&options);
    options.memory_limit_mb = Some(0);
    options.disk_limit_bytes = Some(2 << 20);
    options.disabled_optimizations.seen_disk = true;
    assert_eq!(
        run(&options),
        ram,
        "the search without the move fits the limit"
    );
    options.disabled_optimizations.seen_disk = false;
    let moved: serde_json::Value = serde_json::from_str(&run(&options)).unwrap();
    let jobs = moved["jobs"].as_array().unwrap();
    assert_eq!(jobs.len(), 2);
    let move_at = 57_093;
    for job in jobs {
        assert_eq!(job["actual"], "ToolError", "{job}");
        assert!(job["reason"].is_null(), "{job}");
        let error = job["error"].as_str().unwrap();
        assert!(
            error.contains(&format!("spill disk limit reached at {move_at} states")),
            "{job}"
        );
    }
}

#[test]
fn the_late_buffer_counts_the_bytes_of_its_keys() {
    use late::LateBuffer;
    let cand = |key: Option<usize>| Cand {
        token: 0,
        fp: 1,
        position: 0,
        t: 0,
        key: key.map(|bytes| EncodedState::from_bytes(vec![7; bytes])),
    };
    let entry = std::mem::size_of::<Cand>();
    let mut late = LateBuffer::new(4 * entry + 1);
    for _ in 0..4 {
        assert!(!late.push(cand(None)));
    }
    assert!(late.push(cand(None)));
    late.flush(&mut |entries| {
        assert_eq!(entries.len(), 5);
        entries.clear();
        Ok(())
    })
    .unwrap();
    assert!(!late.push(cand(None)));
    assert!(late.push(cand(Some(5_900))));
    assert!(LateBuffer::held(&cand(Some(5_900))) >= entry + 5_900);
}

#[test]
fn the_records_of_the_stopping_key_are_all_applied() {
    let source = include_str!("../../tests/fixtures/seen_disk/order.tal");
    let (checked, compilation) = compiled("order.tal", source);
    let options = Options {
        workers: 1,
        fingerprint: true,
        stop_at_first: true,
        ..Options::default()
    };
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let started = Instant::now();
    let jobs = &compilation.artifacts.jobs;
    let prepared = search_setup::prepare(&explorer, "main", jobs, None, &options, started, None)
        .unwrap_or_else(|_| panic!("preparation failed"));
    let (id, successor) = prepared.initial_frontier[0].clone();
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
        memory_limit: None,
        sweep_ceiling: None,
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
    let step = |name: &str| records::Kind::Step {
        name: name.to_string(),
        successor: successor.clone(),
        label: 0,
    };
    let late = checks::Checked {
        structural: true,
        properties: vec!["late_bad".to_string()],
    };
    search.defer_record(records::Record::new(9, Some(0), id, step("step_bad")));
    search.defer_record(records::Record::new(0, Some(7), id, step("into_bad")));
    search.defer_record(records::Record::new(
        0,
        Some(7),
        id,
        records::Kind::State(late),
    ));
    assert!(search.seen_disk.pending_stop());
    let mut shared = search.shared.lock().unwrap();
    search.apply_records(&mut shared);
    let graph = &shared.graph;
    assert!(graph.properties.contains_key("late_bad"));
    assert!(
        graph.step_properties.contains_key("into_bad"),
        "the same key"
    );
    assert!(
        !graph.step_properties.contains_key("step_bad"),
        "a key after the stop"
    );
    assert!(search.stopped.load(Ordering::Relaxed));
}
