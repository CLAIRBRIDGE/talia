use serde_json::Value;
use std::process::Command;

fn events(name: &str, model: &str, args: &[&str], settings: &[(&str, &str)]) -> Vec<Value> {
    checked(name, model, args, settings).1
}

fn checked(
    name: &str,
    model: &str,
    args: &[&str],
    settings: &[(&str, &str)],
) -> (Value, Vec<Value>, String) {
    let folder = crate::support::test_folder(name);
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    let log = folder.join("engine.jsonl");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            model,
            "--engine",
            "native",
            "--json",
            "--timeout",
            "120",
        ])
        .args(args)
        .arg("--engine-log")
        .arg(&log)
        .arg("--engine-log-counters")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("XDG_CACHE_HOME", &folder)
        .env_remove("TALIA_TEST_SPILL_AT_STATES")
        .env_remove("TALIA_TEST_SEEN_AT_STATES")
        .envs(settings.iter().copied())
        .output()
        .unwrap();
    assert!(output.status.code().is_some(), "{output:?}");
    let lines = std::fs::read_to_string(&log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let _ = std::fs::remove_dir_all(&folder);
    let report = serde_json::from_slice(&output.stdout).unwrap_or(Value::Null);
    (
        report,
        lines,
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

fn memory_events(lines: &[Value]) -> impl Iterator<Item = &Value> {
    lines.iter().filter(|line| line["event"] == "memory")
}

#[cfg(feature = "test-hooks")]
#[test]
fn a_graph_run_names_the_entry_ids_of_its_seen_set_move() {
    const MODEL: &str = "tests/fixtures/report-graph/move.tal";
    const SPILL: [(&str, &str); 1] = [("TALIA_TEST_SPILL_AT_STATES", "60")];
    let args = ["--workers", "2", "--memory-limit", "2048"];
    let graph = events(
        "ledger-graph",
        MODEL,
        &[&args[..], &["--graph"]].concat(),
        &SPILL,
    );
    let at_move: Vec<&Value> = memory_events(&graph)
        .filter(|event| event["sample"] == "seen_entry_ids")
        .collect();
    assert!(!at_move.is_empty(), "no memory event at the move");
    assert!(
        at_move
            .iter()
            .all(|event| event["seen_entry_ids"].as_u64().unwrap() > 0),
        "{at_move:?}"
    );
    let plain = events("ledger-plain", MODEL, &args, &SPILL);
    assert!(memory_events(&plain).count() > 0);
    for event in memory_events(&plain) {
        assert_eq!(event["seen_entry_ids"].as_u64().unwrap_or(0), 0, "{event}");
    }
}

#[test]
fn a_memory_event_stands_at_a_limit_stop() {
    let lines = events(
        "ledger-limit-stop",
        "tests/fixtures/observe/stop_wide.tal",
        &[
            "--workers",
            "2",
            "--memory-limit",
            "64",
            "--exact",
            "--disable-opt",
            "seen-disk",
        ],
        &[],
    );
    let stop = memory_events(&lines)
        .find(|event| event["sample"] == "limit_stop")
        .expect("a memory event at the limit stop");
    assert!(stop["resident"].as_u64().unwrap() > 0, "{stop}");
    assert!(stop["named_resident"].as_u64().unwrap() > 0, "{stop}");
}

const GRID: &str = "tests/fixtures/level_disk/grid_wide.tal";

fn stop_message(report: &Value) -> String {
    report["jobs"][0]["error"]
        .as_str()
        .unwrap_or_default()
        .to_string()
}

fn seen_locations(message: &str) -> (bool, bool) {
    let lists_seen = |label: &str| {
        message.split_once(label).is_some_and(|(_, items)| {
            items
                .split([';', '.'])
                .next()
                .unwrap()
                .split(", ")
                .any(|item| item == "the seen set")
        })
    };
    (lists_seen("; on disk: "), lists_seen("; in memory: "))
}

#[test]
fn a_graph_run_at_its_limit_meets_no_hard_stop_at_4_and_28_workers() {
    fn check_graph(workers: &str, extra: &[&str]) -> bool {
        let args = ["--graph", "--memory-limit", "190", "--workers", workers];
        let (report, lines, stderr) = checked(
            "ledger-graph-no-hard-stop",
            GRID,
            &[&args[..], extra].concat(),
            &[],
        );
        let name = format!("{workers} workers {extra:?}");
        assert!(!stderr.contains("hard limit"), "{name}: {stderr}");
        assert!(
            lines.iter().all(|line| line["event"] != "memory_hard_stop"),
            "{name}: a hard stop"
        );
        let moved = lines.iter().any(|line| line["event"] == "seen_move");
        let jobs = report["jobs"].as_array().unwrap();
        assert_eq!(jobs.len(), 3, "{name}: {report}");
        if jobs.iter().all(|job| job["actual"] != "ToolError") {
            let verdicts: Vec<&str> = jobs
                .iter()
                .map(|job| job["actual"].as_str().unwrap())
                .collect();
            assert_eq!(
                verdicts,
                ["Holds", "Holds", "Counterexample"],
                "{name}: {report}"
            );
            assert!(
                jobs.iter().all(|job| job["states"] == 2251501),
                "{name}: {report}"
            );
        } else {
            for job in jobs {
                let message = job["error"].as_str().unwrap_or_default();
                assert_eq!(job["actual"], "ToolError", "{name}: {job}");
                assert_eq!(job["reason"], "memory limit", "{name}: {job}");
                assert!(
                    message.contains("is over the limit of 190 MB")
                        && message.contains("on disk: the state table"),
                    "{name}: {message}"
                );
                assert_eq!(
                    seen_locations(message),
                    (moved, !moved),
                    "{name}: {message}"
                );
            }
        }
        moved
    }

    for workers in ["4", "28"] {
        if !check_graph(workers, &[]) {
            assert!(
                check_graph(workers, &["--eviction-threshold", "0.1"]),
                "{workers} workers: no move at 10% of the 190 MiB limit"
            );
        }
    }
}

#[test]
fn a_memory_stop_says_what_had_moved_to_disk() {
    let cases: [(&str, &[&str]); 3] = [
        (GRID, &["--memory-limit", "40", "--workers", "4"]),
        (
            "tests/fixtures/level_disk/grid_live.tal",
            &["--memory-limit", "48", "--workers", "4"],
        ),
        (GRID, &["--graph", "--memory-limit", "48", "--workers", "4"]),
    ];
    for (model, args) in cases {
        let (report, _, _) = checked("ledger-moved-words", model, args, &[]);
        let message = stop_message(&report);
        assert!(
            message.contains(". At the stop the search held "),
            "{message}"
        );
        assert!(!message.contains("a spill moves nothing else"), "{message}");
        let moved = message.contains("on disk: the state table");
        let nothing = message.contains("nothing had moved to disk");
        assert!(moved != nothing, "{model} {args:?}: {message}");
    }
}

#[cfg(feature = "test-hooks")]
const SMALL_GRID: &str = "tests/fixtures/report-graph/move_limit.tal";
const SMALL_VIOLATION: &str = "tests/fixtures/report-graph/move_limit_violation.tal";

#[cfg(feature = "test-hooks")]
fn without_times(mut report: Value) -> Value {
    for job in report["jobs"].as_array_mut().unwrap() {
        for key in ["elapsed_ms", "time_ms"] {
            job.as_object_mut().unwrap().remove(key);
        }
    }
    report
}

fn moved_with_sorted_ids(lines: &[Value]) -> bool {
    lines.iter().any(|line| line["event"] == "seen_move")
        && lines
            .iter()
            .any(|line| line["event"] == "seen_entry_lookups" && line["out_of_order"] == 0)
}

#[cfg(feature = "test-hooks")]
#[test]
fn a_deterministic_graph_run_gives_one_output_at_each_worker_count_and_move() {
    let base_args = [
        "--graph",
        "--deterministic",
        "--memory-limit",
        "2048",
        "--workers",
        "1",
    ];
    let (base, base_lines, _) = checked("ledger-det-base", SMALL_GRID, &base_args, &[]);
    assert!(
        base_lines.iter().all(|line| line["event"] != "seen_move"),
        "the base run moved"
    );
    let base = without_times(base);
    assert!(base["graph"].is_object(), "{base}");
    for at in ["500", "6000"] {
        for workers in ["1", "2", "4", "8", "28"] {
            for repeat in 0..2 {
                let args = [
                    "--graph",
                    "--deterministic",
                    "--memory-limit",
                    "2048",
                    "--workers",
                    workers,
                ];
                let settings = [("TALIA_TEST_SPILL_AT_STATES", at)];
                let (report, lines, _) = checked("ledger-det-move", SMALL_GRID, &args, &settings);
                let name = format!("move at {at} states, {workers} workers, repeat {repeat}");
                assert!(
                    moved_with_sorted_ids(&lines),
                    "{name}: no move with the sorted table"
                );
                assert_eq!(without_times(report), base, "{name}");
            }
        }
    }
}

#[test]
fn a_graph_run_finds_the_same_counterexample_after_a_move_at_its_limit() {
    let args = ["--graph", "--deterministic", "--workers", "1"];
    let (free, free_lines, _) = checked("ledger-violation-free", SMALL_VIOLATION, &args, &[]);
    let resident_mb = memory_events(&free_lines)
        .filter_map(|event| event["resident"].as_u64())
        .max()
        .filter(|&bytes| bytes > 0)
        .expect("no resident sample for the graph run")
        .div_ceil(1 << 20);
    let limit_mb = (2 * resident_mb).max(64).to_string();
    let limited_args = [
        &args[..],
        &["--memory-limit", &limit_mb, "--eviction-threshold", "0.1"],
    ]
    .concat();
    let (limited, lines, _) = checked(
        "ledger-violation-limit",
        SMALL_VIOLATION,
        &limited_args,
        &[],
    );
    assert!(
        free_lines.iter().all(|line| line["event"] != "seen_move"),
        "the run with no limit moved"
    );
    assert!(
        moved_with_sorted_ids(&lines),
        "no sorted move at 10% of {limit_mb} MiB (baseline {resident_mb} MiB)"
    );
    let found = |report: &Value| {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "before_corner")
            .unwrap()
            .clone()
    };
    let (free, limited) = (found(&free), found(&limited));
    assert_eq!(limited["actual"], "Counterexample", "{limited}");
    assert_eq!(limited["replay"]["checked"], true, "{limited}");
    assert_eq!(limited["replay"]["steps"], 80, "{limited}");
    assert_eq!(
        limited["trace"]["steps"].as_array().unwrap().len(),
        81,
        "{limited}"
    );
    assert_eq!(
        serde_json::to_string(&limited["trace"]).unwrap(),
        serde_json::to_string(&free["trace"]).unwrap()
    );
}

#[cfg(feature = "test-hooks")]
#[test]
fn the_entry_id_charge_changes_no_answer() {
    let run = |switch: &[&str]| {
        let mut args = vec!["--graph", "--memory-limit", "2048", "--workers", "4"];
        args.extend_from_slice(switch);
        let settings = [("TALIA_TEST_SPILL_AT_STATES", "500")];
        let (report, lines, _) = checked("ledger-charge-switch", SMALL_GRID, &args, &settings);
        let jobs = report["jobs"].as_array().unwrap().clone();
        assert!(
            jobs.iter().all(|job| job["actual"] != "ToolError"),
            "a run with the switch {switch:?} did not finish: {report}"
        );
        assert!(
            moved_with_sorted_ids(&lines),
            "no move with the switch {switch:?}"
        );
        jobs
    };
    let (on, off) = (run(&[]), run(&["--disable-opt", "entry-id-charge"]));
    assert_eq!(on.len(), off.len());
    for (on, off) in on.iter().zip(&off) {
        for key in ["property", "actual", "states", "transitions"] {
            assert_eq!(on[key], off[key], "{key}: {on} against {off}");
        }
    }
}
