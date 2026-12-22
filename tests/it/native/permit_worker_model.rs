use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

const SEARCH: &str = "tests/self/parallel_search/search.tal";
const POOL: &str = "tests/self/worker_pool/pool.tal";
const PRESSURE: &str = "tests/self/worker_pool/chunk_pressure.tal";
const WIDE_PARENT: &str = "tests/fixtures/permit/wide_parent.tal";

fn model_check(path: &Path, scenario: &str, properties: &[&str]) -> Value {
    model_check_with_args(path, scenario, properties, &[])
}

fn model_check_with_args(
    path: &Path,
    scenario: &str,
    properties: &[&str],
    extra: &[&str],
) -> Value {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check",
            path.to_str().unwrap(),
            "--engine",
            "native",
            "--workers",
            "4",
            "--json",
            "--timeout",
            "570",
            "--scenario",
            scenario,
        ])
        .args(extra)
        .current_dir(env!("CARGO_MANIFEST_DIR"));
    for property in properties {
        command.args(["--property", property]);
    }
    let output = command.output().unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{path:?} {scenario}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    for job in report["jobs"].as_array().unwrap() {
        assert!(job["error"].is_null(), "{path:?} {scenario}: {job}");
    }
    report
}

fn assert_hold(report: &Value, scenario: &str, properties: &[&str], witnesses: &[&str]) {
    for property in properties.iter().chain(witnesses) {
        let want = if witnesses.contains(property) {
            "Witness"
        } else {
            "Holds"
        };
        let jobs: Vec<&Value> = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["scenario"] == scenario && job["property"] == *property)
            .collect();
        assert!(!jobs.is_empty(), "{scenario}/{property}: no job: {report}");
        for job in jobs {
            assert_eq!(job["actual"], want, "{scenario}/{property}: {job}");
        }
    }
}

#[test]
fn claim_join_self_model_orders_the_frontier_and_returns_rejected_ids() {
    let path = Path::new("tests/self/parallel_search/claim_join.tal");
    let safety = [
        "tickets_accounted",
        "valid_ids_unique",
        "no_shard_when_reporting",
        "joined_prefix",
        "frontier_in_id_order",
        "rejection_reported",
        "cap_and_error",
    ];
    let overlap = ["overlap", "rejected_pair"];
    for (scenario, witnesses) in [
        ("claim_race", &["single_inversion"][..]),
        ("early_pressure", &overlap),
        ("late_pressure", &overlap),
        ("capped_pressure", &["cap_preempts"]),
        ("near_cap", &["cap_during_rejection"]),
    ] {
        let properties = [safety.as_slice(), witnesses].concat();
        let report = model_check(path, scenario, &properties);
        assert_hold(&report, scenario, &safety, witnesses);
    }
}

const PERMIT_SAFETY: [&str; 20] = [
    "join_only_when_quiescent",
    "reserve_never_overspent",
    "permits_match_in_flight",
    "no_lock_when_parked",
    "join_is_quiescent",
    "no_transition_repeated",
    "parked_position_is_saved",
    "no_parked_at_level_end",
    "no_double_claim",
    "complete_reachable",
    "unique_ids",
    "dense_ids",
    "frontier_in_id_order",
    "level_file_in_id_order",
    "level_file_is_the_level",
    "rows_before_next_chunk",
    "checked_before_expand",
    "each_position_once",
    "no_state_expanded_twice",
    "counts_and_verdict_equal_ram",
];

#[test]
fn permit_self_model_holds_and_its_witnesses_are_reached() {
    let flat = ["found_is_member", "inserted_is_member", "load_rule"];
    for scenario in [
        "permit_two",
        "permit_three",
        "permit_flat_two",
        "permit_stop",
    ] {
        let mut properties: Vec<&str> = PERMIT_SAFETY.to_vec();
        properties.extend([
            "counterexample_trace_replays",
            "current_file_is_the_suffix",
            "stopped_chunk_published",
        ]);
        if scenario == "permit_flat_two" {
            properties.extend(flat);
        }
        let mut all = properties.clone();
        all.extend(["worker_stops_inside_a_parent", "resumed_run_completes"]);
        let report = model_check(Path::new(SEARCH), scenario, &all);
        assert_hold(
            &report,
            scenario,
            &properties,
            &["worker_stops_inside_a_parent", "resumed_run_completes"],
        );
    }
    let mut all: Vec<&str> = PERMIT_SAFETY.to_vec();
    all.extend(["worker_keeps_fetched_positions", "resumed_run_completes"]);
    let report = model_check(Path::new(SEARCH), "permit_block", &all);
    assert_hold(
        &report,
        "permit_block",
        &PERMIT_SAFETY,
        &["worker_keeps_fetched_positions", "resumed_run_completes"],
    );
}

#[test]
fn permit_self_model_makes_progress_under_fairness() {
    for scenario in [
        "permit_two",
        "permit_three",
        "permit_flat_two",
        "permit_block",
    ] {
        let report = model_check(Path::new(SEARCH), scenario, &["every_worker_ends"]);
        assert_hold(&report, scenario, &["every_worker_ends"], &[]);
    }
}

fn mutants(script: &str, label: &str) -> (PathBuf, Vec<(String, String, String)>) {
    let folder = std::env::temp_dir().join(format!("talia-{label}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    let status = Command::new("python3")
        .args(["-I", script])
        .arg(&folder)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .status()
        .unwrap();
    assert!(status.success(), "{script}");
    let manifest = std::fs::read_to_string(folder.join("manifest.tsv")).unwrap();
    let rows = manifest
        .lines()
        .map(|line| {
            let mut parts = line.split('\t');
            (
                parts.next().unwrap().to_string(),
                parts.next().unwrap().to_string(),
                parts.next().unwrap().to_string(),
            )
        })
        .collect();
    (folder, rows)
}

fn assert_caught(folder: &Path, rows: &[(String, String, String)]) {
    for (name, scenario, property) in rows {
        let report = model_check(&folder.join(format!("{name}.tal")), scenario, &[property]);
        let jobs: Vec<&Value> = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["scenario"] == *scenario && job["property"] == *property)
            .collect();
        assert!(!jobs.is_empty(), "{name}: no job for {property}: {report}");
        assert!(
            jobs.iter()
                .any(|job| matches!(job["actual"].as_str(), Some("Counterexample" | "Deadlock"))),
            "{name} ({scenario}/{property}) is not caught: {report}"
        );
    }
}

#[test]
fn permit_self_model_mutants_are_caught() {
    let (folder, rows) = mutants(
        "tests/self/parallel_search/trace/permit_mutations.py",
        "permit-mutants",
    );
    assert_eq!(rows.len(), 16);
    assert_caught(&folder, &rows);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn discovery_numbering_self_model_holds_and_its_witnesses_are_reached() {
    let properties = [
        "discovery_numbers_are_serial",
        "discovery_key_is_a_real_transition",
        "candidate_mode_before_level_zero",
        "no_double_claim",
        "complete_reachable",
        "unique_ids",
        "dense_ids",
        "frontier_in_id_order",
        "level_file_in_id_order",
        "level_file_is_the_level",
        "rows_before_next_chunk",
        "checked_before_expand",
        "each_position_once",
        "no_state_expanded_twice",
        "counts_and_verdict_equal_ram",
        "counterexample_trace_replays",
        "parent_is_first_source",
        "every_worker_ends",
    ];
    for scenario in [
        "discovery_one",
        "discovery_two",
        "discovery_three",
        "discovery_four",
        "discovery_narrow",
        "discovery_concurrent",
        "discovery_concurrent_three",
    ] {
        let mut all = properties.to_vec();
        all.push("discovery_numbers_late_state");
        let mid_level = matches!(scenario, "discovery_two" | "discovery_four");
        if mid_level {
            all.push("discovery_chunk_join_numbers");
        }
        let report = model_check(Path::new(SEARCH), scenario, &all);
        let witnesses: &[&str] = if mid_level {
            &[
                "discovery_numbers_late_state",
                "discovery_chunk_join_numbers",
            ]
        } else {
            &["discovery_numbers_late_state"]
        };
        assert_hold(&report, scenario, &properties, witnesses);
    }
}

#[test]
fn discovery_numbering_self_model_mutants_are_caught() {
    let (folder, rows) = mutants(
        "tests/self/parallel_search/trace/discovery_mutations.py",
        "discovery-mutants",
    );
    assert_eq!(rows.len(), 6);
    assert_caught(&folder, &rows);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn pool_early_return_model_holds_and_its_witnesses_are_reached() {
    let properties = [
        "no_expand_during_collection",
        "run_returns_after_all_finished",
        "runs_once_per_generation",
        "unwanted_worker_does_not_run",
        "level_free_when_running_is_zero",
        "running_does_not_underflow",
        "no_stale_front_entry",
        "expand_sees_newest_epoch",
        "closing_only_between_levels",
        "no_collection_after_panic",
        "done_means_all_joined",
        "unfinished_level_is_resumed",
        "no_run_ends_with_a_level_unfinished",
        "early_return_after_all_finished",
        "move_when_no_worker_is_in_the_level",
        "started_level_has_work",
        "into_inner_is_some",
        "wanted_worker_runs",
        "run_returns",
        "drop_ends_with_all_joined",
        "scope_ends",
    ];
    let witnesses = [
        "worker_stops_while_peer_expands",
        "move_between_two_runs",
        "resumed_level_runs_to_the_end",
        "move_then_collection",
    ];
    for scenario in ["early_two", "early_stop_two"] {
        let mut all = properties.to_vec();
        if scenario != "early_stop_two" {
            all.extend(witnesses);
        }
        let report = model_check(Path::new(POOL), scenario, &all);
        let witnesses: &[&str] = if scenario == "early_stop_two" {
            &[]
        } else {
            &witnesses
        };
        assert_hold(&report, scenario, &properties, witnesses);
    }
}

#[test]
fn pool_early_return_model_mutants_are_caught() {
    let (folder, rows) = mutants("tests/self/worker_pool/early_mutations.py", "pool-mutants");
    assert_eq!(rows.len(), 4);
    assert_caught(&folder, &rows);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn disk_pressure_stops_new_work_but_allows_active_workers_to_finish() {
    let safety = [
        "pressure_stops_admission",
        "no_lost_positions",
        "only_renumbering_defers",
        "all_positions_merge",
    ];
    for scenario in ["ordinary", "renumbered"] {
        let mut witnesses = vec!["concurrent_overshoot", "resumed_after_pressure"];
        if scenario == "renumbered" {
            witnesses.push("ram_exception");
        }
        let report = model_check(
            Path::new(PRESSURE),
            scenario,
            &[&safety[..], &witnesses].concat(),
        );
        assert_hold(&report, scenario, &safety, &witnesses);
    }
}

#[test]
fn the_pool_joins_after_a_caught_panic_without_collecting() {
    let properties = [
        "no_collection_after_panic",
        "caught_exits_before_merge",
        "done_means_all_joined",
        "scope_ends",
    ];
    let witnesses = [
        "panic_while_peer_expands",
        "caught_while_peer_expands",
        "caught_panic_joins_all",
        "stopped_chunk_can_sweep",
        "external_stop_precedes_catch",
    ];
    let scenario = "panic_two";
    let report = model_check(
        Path::new(POOL),
        scenario,
        &[&properties[..], &witnesses[..]].concat(),
    );
    assert_hold(&report, scenario, &properties, &witnesses);
}

#[test]
fn the_worker_models_reject_the_old_pressure_and_panic_paths() {
    for (model, scenario, property, before, after) in [
        (
            PRESSURE,
            "renumbered",
            "pressure_stops_admission",
            "(disk || !renumber) && pending > budget",
            "!renumber && pending > budget",
        ),
        (
            POOL,
            "panic_two",
            "no_collection_after_panic",
            "when caught {",
            "when False {",
        ),
    ] {
        let original =
            std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(model)).unwrap();
        assert_eq!(original.matches(before).count(), 1, "{property}");
        let path =
            std::env::temp_dir().join(format!("talia-{property}-{}.tal", std::process::id()));
        std::fs::write(&path, original.replace(before, after)).unwrap();
        let report = model_check_with_args(&path, scenario, &[property], &["--stop-at-first"]);
        std::fs::remove_file(path).unwrap();
        let job = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == property && job["scenario"] == scenario)
            .unwrap();
        assert_eq!(job["actual"], "Counterexample", "{job}");
    }
}

#[test]
fn wide_parent_fixture_counts() {
    let report = fixture_run(&[], 1, &[]);
    let job = |spec: &str, property: &str| -> Value {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["spec"] == spec && job["property"] == property)
            .unwrap_or_else(|| panic!("{spec}/{property}: {report}"))
            .clone()
    };
    let holds = job("holds", "below_limit");
    assert_eq!(holds["actual"], "Holds");
    assert_eq!(
        (holds["states"].as_u64(), holds["transitions"].as_u64()),
        (Some(26), Some(37))
    );
    assert_eq!(job("fails", "never_forty")["actual"], "Counterexample");
}

fn fixture_run(extra: &[&str], workers: usize, env: &[(&str, &str)]) -> Value {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check",
            WIDE_PARENT,
            "--engine",
            "native",
            "--json",
            "--workers",
        ])
        .arg(workers.to_string())
        .args(extra)
        .current_dir(env!("CARGO_MANIFEST_DIR"));
    for (key, value) in env {
        command.env(key, value);
    }
    let output = command.output().unwrap();
    serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)))
}

fn counts(report: &Value) -> Vec<(String, String, String, Option<u64>, Option<u64>)> {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["actual"] != "NotChecked")
        .map(|job| {
            (
                job["spec"].as_str().unwrap().to_string(),
                job["property"].as_str().unwrap().to_string(),
                job["actual"].as_str().unwrap().to_string(),
                job["states"].as_u64(),
                job["transitions"].as_u64(),
            )
        })
        .collect()
}

const RESERVE: &str = "TALIA_TEST_PERMIT_RESERVE";
const NOT_BUILT: &str = "needs the worker code: TALIA_TEST_PERMIT_RESERVE and the early_join event";

fn run_with_reserve(workers: usize, reserve: &str, extra: &[&str]) -> (Value, Value) {
    let base = fixture_run(extra, workers, &[]);
    let stopped = fixture_run(extra, workers, &[(RESERVE, reserve)]);
    (base, stopped)
}

#[test]
#[ignore = "needs the worker code: TALIA_TEST_PERMIT_RESERVE and the early_join event"]
fn refused_permit_stops_inside_a_parent_and_resumes() {
    for workers in [1, 2, 4] {
        for mode in [&["--exact"][..], &[][..]] {
            let (base, stopped) = run_with_reserve(workers, "3", mode);
            assert_eq!(
                counts(&base),
                counts(&stopped),
                "{workers} workers {mode:?}"
            );
        }
    }
    let _ = NOT_BUILT;
}

#[test]
#[ignore = "needs the worker code: TALIA_TEST_PERMIT_RESERVE and the early_join event"]
fn fetched_positions_are_kept_across_the_join() {
    for reserve in ["1", "2", "5"] {
        let (base, stopped) = run_with_reserve(2, reserve, &[]);
        assert_eq!(counts(&base), counts(&stopped), "reserve {reserve}");
    }
}

#[test]
#[ignore = "needs the worker code: TALIA_TEST_PERMIT_RESERVE and the early_join event"]
fn issued_ticket_is_never_abandoned() {
    let (base, stopped) = run_with_reserve(4, "1", &[]);
    assert_eq!(counts(&base), counts(&stopped));
}

#[test]
#[ignore = "needs the worker code: TALIA_TEST_PERMIT_RESERVE and the early_join event"]
fn no_worker_parks_inside_a_shard_operation() {
    let (base, stopped) = run_with_reserve(4, "1", &["--visited-shards", "1", "--timeout", "120"]);
    assert_eq!(counts(&base), counts(&stopped));
}

#[test]
#[ignore = "needs the worker code: TALIA_TEST_PERMIT_RESERVE and the early_join event"]
fn join_publishes_rows_before_the_level_file_moves() {
    let (base, stopped) = run_with_reserve(2, "2", &[]);
    let trace_length = |report: &Value| -> Option<usize> {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "never_forty")
            .and_then(|job| job["trace"].as_array().map(|trace| trace.len()))
    };
    assert_eq!(trace_length(&base), trace_length(&stopped));
    assert_eq!(counts(&base), counts(&stopped));
}

#[test]
#[ignore = "needs the worker code: TALIA_TEST_PERMIT_RESERVE and the early_join event"]
fn permit_ledger_is_never_overspent() {
    let log = std::env::temp_dir().join(format!("talia-permit-log-{}.jsonl", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let report = fixture_run(
        &[
            "--engine-log",
            log.to_str().unwrap(),
            "--engine-log-counters",
        ],
        4,
        &[(RESERVE, "2")],
    );
    assert!(report["jobs"].as_array().is_some());
    let text = std::fs::read_to_string(&log).unwrap();
    let events: Vec<Value> = text
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let joins: Vec<&Value> = events
        .iter()
        .filter(|event| event["event"] == "early_join")
        .collect();
    assert!(
        !joins.is_empty(),
        "the reserve of 2 must force an early join: {text}"
    );
    for join in joins {
        assert_eq!(join["permits_out"], 0, "{join}");
        assert_eq!(join["locks_held"], 0, "{join}");
    }
    for ledger in events
        .iter()
        .filter(|event| event["event"] == "permit_ledger")
    {
        assert!(ledger["reserve_min"].as_i64().unwrap() >= 0, "{ledger}");
    }
    std::fs::remove_file(log).unwrap();
}
