use super::checking::shared_graph_options;
use super::*;
use crate::{backend, check, parser};

fn model() -> (check::Checked, backend::Compilation) {
    let source = r#"
state n: Int
init { n = 0 }
action advance {
  require n < 2
  next { n' = n + 1 }
}
step { advance }
invariant below_two { n < 2 }
reach two { n == 2 }
temporal eventually_two { eventually { n == 2 } }
temporal always_below_two { always { n < 2 } }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("engine-fixes.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

#[test]
fn verdicts_found_before_timeout_keep_their_shortest_traces() {
    let (checked, compilation) = model();
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        None,
        &Options::default(),
    );
    graph.timed_out = true;
    for property in ["below_two", "two"] {
        let job = compilation
            .artifacts
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        let report = report_job(
            &explorer, &checked, job, &graph, true, false, None, false, None,
        );
        assert!(
            matches!(report.actual, Actual::Counterexample | Actual::Witness),
            "{report:#?}"
        );
        assert_eq!(report.trace.as_ref().unwrap().steps.len(), 3);
    }
}

#[test]
fn fingerprint_graph_stores_only_fingerprints_and_replays_states() {
    let (checked, compilation) = model();
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let exact = explore_graph(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        None,
        &Options::default(),
    );
    let compact = explore_graph(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        None,
        &Options {
            fingerprint: true,
            ..Options::default()
        },
    );
    assert_eq!(compact.states.len(), exact.states.len());
    assert!(
        (0..compact.states.len()).all(|id| compact.states.get(id).unwrap().as_bytes().len() == 16)
    );
    for id in 0..exact.states.len() {
        assert_eq!(
            graph_state(&explorer, &compact, id).unwrap(),
            graph_state(&explorer, &exact, id).unwrap()
        );
    }
    let exact_report = check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &Options::default(),
        true,
    );
    let compact_report = check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &Options {
            fingerprint: true,
            ..Options::default()
        },
        true,
    );
    for (exact, compact) in exact_report.jobs.iter().zip(&compact_report.jobs) {
        assert_eq!(compact.actual, exact.actual);
        assert_eq!(compact.states, exact.states);
        assert_eq!(compact.transitions, exact.transitions);
        assert_eq!(compact.trace, exact.trace);
    }
    let warning = compact_report
        .warnings
        .iter()
        .filter(|warning| warning.kind == trace::WarningKind::FingerprintCollision)
        .map(|warning| serde_json::to_value(warning).unwrap())
        .next()
        .expect("fingerprint reference warning");
    assert_eq!(warning["fingerprint_algorithm"], "polyval_fields");
    let longest = (0..exact.states.len())
        .map(|id| exact.states.get(id).unwrap().as_bytes().len())
        .max()
        .unwrap();
    assert_eq!(warning["states"], 3);
    assert!(longest > 0);
    assert_eq!(
        warning["reference_scope"],
        "fixed_seen_keys_with_observed_dimensions"
    );
    assert!(warning["reference_bound"].is_number());
    assert!(warning.get("probability").is_none());
    assert!(
        exact_report
            .warnings
            .iter()
            .all(|warning| warning.kind != trace::WarningKind::FingerprintCollision)
    );
}

#[test]
fn spilled_state_table_matches_memory_and_is_cleaned_up() {
    let (checked, compilation) = model();
    let memory = check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &Options::default(),
        true,
    );
    let root = std::env::temp_dir().join(format!(
        "talia-native-spill-test-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&root).unwrap();
    let spilled = check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &Options {
            memory_limit_mb: Some(0),
            disk_limit_bytes: Some(1024 * 1024),
            spill_directory: Some(root.clone()),
            ..Options::default()
        },
        true,
    );
    for (memory, spilled) in memory.jobs.iter().zip(&spilled.jobs) {
        assert_eq!(spilled.actual, memory.actual);
        assert_eq!(spilled.states, memory.states);
        assert_eq!(spilled.transitions, memory.transitions);
        assert_eq!(spilled.trace, memory.trace);
    }
    assert_eq!(fs::read_dir(&root).unwrap().count(), 0);
    fs::remove_dir(root).unwrap();
}

#[test]
fn spilling_releases_claim_keys_and_reads_new_disk_entries() {
    let (checked, compilation) = model();
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let root = std::env::temp_dir().join(format!(
        "talia-native-claims-test-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    let options = Options {
        memory_limit_mb: Some(0),
        disk_limit_bytes: Some(1024 * 1024),
        spill_directory: Some(root.clone()),
        ..Options::default()
    };
    let mut prepared = search_setup::prepare(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        &options,
        Instant::now(),
        None,
    )
    .unwrap_or_else(|_| panic!("test model prepares successfully"));
    let key = prepared.graph.states.get(0).unwrap();
    let seen = &prepared.seen;
    assert!(seen.resident_key_count() > 0);
    spill_state_tables(&mut prepared.graph, &options, seen, prepared.uses_keys).unwrap();
    assert_eq!(seen.resident_key_count(), 0);
    assert_eq!(seen.claim(&key).unwrap().id(), Some(0));

    let next = EncodedState::from_bytes(vec![7; 64]);
    let claim = seen.claim(&next).unwrap();
    assert_eq!(seen.resident_key_count(), 1);
    let id = prepared.graph.states.len();
    push_spilled_state(
        &mut prepared.graph,
        Row::State(next.clone()),
        None,
        NO_INDEX,
    )
    .unwrap();
    seen.assign(&next, &claim, id);
    assert_eq!(seen.resident_key_count(), 0);
    assert!(Arc::ptr_eq(&claim, &seen.claim(&next).unwrap()));
    assert_eq!(seen.claim(&next).unwrap().id(), Some(id));
    let search_setup::Prepared { seen, graph, .. } = prepared;
    drop(seen);
    drop(graph);
    assert_eq!(fs::read_dir(&root).unwrap().count(), 0);
    fs::remove_dir(root).unwrap();
}

#[test]
fn retained_parallel_job_graphs_share_the_disk_budget_and_keep_the_run_memory_limit() {
    let shared = shared_graph_options(
        &Options {
            memory_limit_mb: Some(96),
            disk_limit_bytes: Some(9_600),
            ..Options::default()
        },
        3,
    );
    assert_eq!(shared.memory_limit_mb, Some(96));
    assert_eq!(shared.disk_limit_bytes, Some(3_200));
}

#[test]
fn exhausted_spill_names_the_disk_limit_and_cleans_up() {
    let (checked, compilation) = model();
    let root = std::env::temp_dir().join(format!(
        "talia-native-spill-full-test-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&root).unwrap();
    let report = check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &Options {
            memory_limit_mb: Some(0),
            disk_limit_bytes: Some(0),
            spill_directory: Some(root.clone()),
            ..Options::default()
        },
        true,
    );
    assert!(report.jobs.iter().all(|job| {
        job.error
            .as_deref()
            .is_some_and(|error| error.contains("spill disk limit reached at 1 states"))
    }));
    assert_eq!(fs::read_dir(&root).unwrap().count(), 0);
    fs::remove_dir(root).unwrap();
}

#[test]
fn stop_at_first_reports_one_job_and_leaves_the_rest_not_decided() {
    let (checked, compilation) = model();
    let report = check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &Options {
            stop_at_first: true,
            ..Options::default()
        },
        true,
    );
    let invariant = report
        .jobs
        .iter()
        .find(|job| job.property == "below_two")
        .unwrap();
    assert_eq!(invariant.actual, Actual::Counterexample);
    assert_eq!(invariant.trace.as_ref().unwrap().steps.len(), 3);
    for job in report.jobs.iter().filter(|job| job.property != "below_two") {
        assert_eq!(job.actual, Actual::NotChecked, "{job:#?}");
        assert!(job.error.as_deref().unwrap().starts_with("not decided:"));
    }
}

#[test]
fn expired_deadline_is_observed_inside_worker_expansion() {
    let (checked, compilation) = model();
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let initial = explorer.initial_states("main").unwrap();
    let frontier = vec![(0, EncodedState::encode(&initial[0]))];
    let expanded = expand_level(
        &explorer,
        "main",
        &frontier,
        "main",
        &HashSet::default(),
        1,
        Some(Instant::now() - Duration::from_millis(1)),
        None,
    );
    assert!(expanded.timed_out);
    assert!(expanded.expansions.is_empty());
}

#[test]
fn temporal_random_successor_permutations_have_the_same_canonical_form() {
    let source = include_str!("../../tests/fixtures/symmetry/paxos-shaped.tal");
    let checked = check::check(parser::parse("paxos-shaped.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "SymmetrySpotCheck").unwrap();
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.kind == "temporal")
        .unwrap();
    let group = SymmetryGroup::from_job(&explorer, job, true).unwrap();
    let initial = explorer.initial_states("b1").unwrap();
    let mut rng = SimulationRng::new(0x51_75);
    for state in initial {
        for transition in explorer.successors("b1", &state).unwrap() {
            for _ in 0..16 {
                let permutation = &group.permutations[rng.next(group.permutations.len())];
                let permuted = SymmetryGroup::permute_state(&transition.successor, permutation);
                assert_eq!(
                    group.canonical(&transition.successor),
                    group.canonical(&permuted)
                );
            }
        }
    }
}

#[test]
fn inline_and_heap_successors_keep_states_and_witnesses_across_workers() {
    for payload in ["0", "0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11"] {
        let source = format!(
            r#"
state n: Int
state payload: List(Int)
init {{
  n = 0
  payload = list.of({payload})
}}
action advance {{
  require n < 2
  next {{ n' = n + 1 }}
}}
step {{ advance }}
invariant bounded {{ n <= 2 }}
reach two {{ n == 2 }}
spec main {{ allow Deadlock }}
"#
        );
        let checked =
            check::check(parser::parse("encoded-successors.tal", &source).unwrap()).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let mut first_report = None;
        for workers in [1, 4] {
            let report = check_with_options(
                &compilation.source,
                &checked,
                &compilation.artifacts.jobs,
                &Options {
                    workers,
                    deterministic: true,
                    ..Options::default()
                },
                true,
            );
            for job in &report.jobs {
                assert_eq!(job.states, Some(3), "{job:#?}");
                if job.property == "two" {
                    assert_eq!(job.actual, Actual::Witness);
                    assert_eq!(job.trace.as_ref().unwrap().steps.len(), 3);
                } else {
                    assert_eq!(job.actual, Actual::Holds, "{job:#?}");
                }
            }
            let serialized = serde_json::to_string(&report).unwrap();
            if let Some(first) = &first_report {
                assert_eq!(first, &serialized);
            } else {
                first_report = Some(serialized);
            }
        }
    }
}

#[path = "resource_result_tests.rs"]
mod resource_results;
