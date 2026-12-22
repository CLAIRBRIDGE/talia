use super::*;

const SORTED: (&str, &str) = ("--disable-opt", "deterministic-at-once");
const STAGGER: (&str, &str) = ("TALIA_TEST_CLAIM_STAGGER_US", "200");
const MODES: [&str; 2] = ["--deterministic", "--tlc-parity"];
const WORKERS: [&str; 4] = ["1", "2", "4", "8"];
const STATE: &str = "tests/fixtures/seen_disk/u3_graph_state.tal";
const STEP: &str = "tests/fixtures/seen_disk/u3_graph_step.tal";
const CHECK: &str = "tests/fixtures/seen_disk/u3_graph_check.tal";
const GRID: &str = "tests/fixtures/seen_disk/u3_grid.tal";

fn whole(run: &Run) -> Value {
    fn strip(value: &Value) -> Value {
        match value {
            Value::Object(map) => Value::Object(
                map.iter()
                    .filter(|(key, _)| {
                        !["ms", "time", "seconds", "elapsed", "duration"]
                            .iter()
                            .any(|part| key.contains(part))
                    })
                    .map(|(key, value)| (key.clone(), strip(value)))
                    .collect(),
            ),
            Value::Array(items) => Value::Array(items.iter().map(strip).collect()),
            other => other.clone(),
        }
    }
    let mut report = strip(&run.report);
    report.as_object_mut().unwrap().remove("optimize");
    serde_json::json!({"code": run.code, "report": report})
}

fn no_error(run: &Run, name: &str) {
    for job in run.report["jobs"].as_array().unwrap() {
        assert_ne!(job["actual"], "ToolError", "{name}: {}", job["error"]);
    }
}

fn cuts(run: &Run) -> usize {
    run.events("renumber_cut").len()
}

fn compare(model: &str, mode: &str, workers: &str, extra: &[&str], cut: bool) {
    let name = format!("{model} {mode} {workers} {extra:?}");
    let mut args = vec!["--exact", mode, "--workers", workers];
    args.extend_from_slice(extra);
    let sorted = run(model, &args, &[SORTED]);
    let on = run(model, &args, &[STAGGER]);
    no_error(&sorted, &name);
    no_error(&on, &name);
    assert_eq!(whole(&on), whole(&sorted), "{name}: the report");
    assert!(
        sorted.events("renumber").is_empty(),
        "{name}: the sorted run renumbered"
    );
    assert!(
        !on.events("renumber").is_empty(),
        "{name}: the run did not number at the join"
    );
    if cut {
        assert!(cuts(&on) > 0, "{name}: no level was cut");
    }
}

#[test]
fn a_stop_at_the_first_failing_record_gives_the_report_of_the_sorted_protocol() {
    for model in [STATE, STEP, CHECK, GRID] {
        for workers in WORKERS {
            compare(
                model,
                "--deterministic",
                workers,
                &["--stop-at-first"],
                true,
            );
        }
    }
}

#[test]
fn a_state_limit_gives_the_report_of_the_sorted_protocol() {
    for limit in ["2", "3", "4", "5", "6", "7"] {
        for mode in MODES {
            for workers in WORKERS {
                compare(STATE, mode, workers, &["--max-states", limit], limit != "7");
            }
        }
    }
    for limit in ["10", "99", "500", "1599"] {
        for workers in WORKERS {
            compare(
                GRID,
                "--deterministic",
                workers,
                &["--max-states", limit],
                true,
            );
        }
    }
}

#[test]
fn a_stop_and_a_limit_together_cut_at_the_earlier() {
    for limit in ["60", "400", "1000"] {
        for workers in ["1", "4", "8"] {
            compare(
                GRID,
                "--deterministic",
                workers,
                &["--stop-at-first", "--max-states", limit],
                false,
            );
        }
    }
}

#[test]
fn repeated_runs_of_a_cut_give_one_report() {
    for extra in [&["--stop-at-first"][..], &["--max-states", "300"][..]] {
        let mut args = vec!["--exact", "--deterministic", "--workers", "8"];
        args.extend_from_slice(extra);
        let first = whole(&run(GRID, &args, &[STAGGER]));
        for round in 0..6 {
            let again = whole(&run(GRID, &args, &[STAGGER]));
            assert_eq!(again, first, "{extra:?} round {round}");
        }
    }
}

#[test]
fn a_deadline_ends_the_run_incomplete_on_the_new_route() {
    for workers in ["1", "4"] {
        let args = [
            "--exact",
            "--deterministic",
            "--workers",
            workers,
            "--max-millis",
            "700",
        ];
        let on = run("tests/fixtures/live_cov/cf1s_small.tal", &args, &[STAGGER]);
        assert!(
            !on.events("renumber").is_empty(),
            "{workers}: not numbered at the join"
        );
        for job in on.report["jobs"].as_array().unwrap() {
            assert!(
                job["actual"] != "Holds",
                "{workers}: a stopped run holds: {job}"
            );
        }
    }
}

#[test]
fn a_wide_level_is_cut_like_one_thread_at_every_worker_count() {
    const WIDE: &str = "tests/fixtures/seen_disk/u3_wide.tal";
    const CF1S: &str = "tests/fixtures/live_cov/cf1s_small.tal";
    let cases: [(&str, &[&str]); 4] = [
        (WIDE, &["--stop-at-first"]),
        (WIDE, &["--max-states", "2500"]),
        (CF1S, &["--max-states", "5000"]),
        (CF1S, &["--max-states", "50000"]),
    ];
    for (model, extra) in cases {
        let mut one = vec!["--exact", "--deterministic", "--workers", "1"];
        one.extend_from_slice(extra);
        let oracle = whole(&run(model, &one, &[SORTED]));
        for workers in WORKERS {
            let mut args = vec!["--exact", "--deterministic", "--workers", workers];
            args.extend_from_slice(extra);
            let on = run(model, &args, &[STAGGER]);
            assert!(
                !on.events("renumber_cut").is_empty(),
                "{model} {extra:?} {workers}: no cut"
            );
            assert_eq!(
                whole(&on),
                oracle,
                "{model} {extra:?} {workers}: not the one-thread report"
            );
        }
    }
}

#[test]
fn a_cut_in_fingerprint_mode_is_the_report_of_one_thread_at_every_worker_count() {
    const WIDE: &str = "tests/fixtures/seen_disk/u3_wide.tal";
    const CF1S: &str = "tests/fixtures/live_cov/cf1s_small.tal";
    let cases: [(&str, &[&str]); 5] = [
        (WIDE, &["--stop-at-first"]),
        (WIDE, &["--max-states", "2500"]),
        (GRID, &["--stop-at-first"]),
        (GRID, &["--max-states", "500"]),
        (CF1S, &["--max-states", "5000"]),
    ];
    for (model, extra) in cases {
        for mode in MODES {
            if mode == "--tlc-parity" && extra.contains(&"--stop-at-first") {
                continue;
            }
            let mut one = vec!["--fingerprint", mode, "--workers", "1"];
            one.extend_from_slice(extra);
            let oracle = whole(&run(model, &one, &[SORTED]));
            for workers in WORKERS {
                let mut args = vec!["--fingerprint", mode, "--workers", workers];
                args.extend_from_slice(extra);
                let on = run(model, &args, &[STAGGER]);
                assert!(
                    !on.events("renumber_cut").is_empty(),
                    "{model} {mode} {extra:?} {workers}: no cut"
                );
                assert_eq!(whole(&on), oracle, "{model} {mode} {extra:?} {workers}");
            }
        }
    }
}

#[test]
fn least_circular_substring_with_a_state_limit_is_cut_like_one_thread() {
    const LCS: &str = "examples/public/ports/LeastCircularSubstring/model.tal";
    for mode in ["", "--exact", "--fingerprint"] {
        for limit in ["127", "300"] {
            let mut common = vec!["--deterministic"];
            if !mode.is_empty() {
                common.push(mode);
            }
            common.extend(["--scenario", "small", "--max-states", limit]);
            let mut one = vec!["--workers", "1"];
            one.extend_from_slice(&common);
            let oracle = whole(&run(LCS, &one, &[SORTED]));
            for workers in WORKERS {
                let mut args = vec!["--workers", workers];
                args.extend_from_slice(&common);
                let on = run(LCS, &args, &[]);
                for job in on.report["jobs"].as_array().unwrap() {
                    assert_ne!(
                        job["actual"], "ToolError",
                        "{mode} {limit} {workers}: {}",
                        job["error"]
                    );
                }
                assert!(
                    !on.events("renumber_cut").is_empty(),
                    "{mode} {limit} {workers}: no cut"
                );
                assert_eq!(
                    whole(&on),
                    oracle,
                    "{mode} {limit} {workers}: not the one-thread report"
                );
            }
        }
    }
}

#[test]
fn the_sorted_protocol_counts_a_state_limit_like_one_thread_at_every_worker_count() {
    const EWD: &str = "examples/public/ports/ewd998/model.tal";
    for mode in ["--exact", "--fingerprint"] {
        for limit in ["7247", "6862"] {
            let common = [
                "--scenario",
                "async_termination_detection",
                "--no-assumption-check",
                "--deterministic",
                mode,
                "--memory-limit",
                "2048",
                "--max-states",
                limit,
                "--disable-opt",
                "deterministic-at-once",
            ];
            let mut one = vec!["--workers", "1"];
            one.extend_from_slice(&common);
            let oracle = whole(&run(EWD, &one, &[]));
            for workers in WORKERS {
                let mut args = vec!["--workers", workers];
                args.extend_from_slice(&common);
                assert_eq!(
                    whole(&run(EWD, &args, &[])),
                    oracle,
                    "{mode} {limit} {workers}"
                );
            }
        }
    }
}

#[test]
fn the_sorted_protocol_stops_a_wide_level_like_one_thread_at_every_worker_count() {
    const WIDE: &str = "tests/fixtures/seen_disk/u3_wide.tal";
    for mode in ["--exact", "--fingerprint"] {
        let common = [
            "--deterministic",
            mode,
            "--stop-at-first",
            "--disable-opt",
            "deterministic-at-once",
        ];
        let mut one = vec!["--workers", "1"];
        one.extend_from_slice(&common);
        let oracle = whole(&run(WIDE, &one, &[]));
        for workers in WORKERS {
            let mut args = vec!["--workers", workers];
            args.extend_from_slice(&common);
            assert_eq!(whole(&run(WIDE, &args, &[])), oracle, "{mode} {workers}");
        }
    }
}

#[test]
fn an_error_in_a_source_cuts_the_counts_of_the_level_like_one_thread() {
    const FAULTS: [(&str, &str); 2] = [
        ("tests/fixtures/contracts/range_map_violation.tal", "1"),
        ("tests/fixtures/seen_disk/site_cut_error.tal", "0"),
    ];
    for (model, source) in FAULTS {
        let slow = [
            ("TALIA_TEST_SLOW_SOURCE", source),
            ("TALIA_TEST_SLOW_SOURCE_US", "40000"),
        ];
        for sorted in [false, true] {
            let mut settings = slow.to_vec();
            if sorted {
                settings.push(SORTED);
            }
            let oracle = whole(&run(
                model,
                &["--deterministic", "--exact", "--workers", "1"],
                &settings,
            ));
            for workers in ["2", "4", "8"] {
                for repeat in 0..2 {
                    let got = whole(&run(
                        model,
                        &["--deterministic", "--exact", "--workers", workers],
                        &settings,
                    ));
                    assert_eq!(
                        got, oracle,
                        "{model} sorted {sorted} workers {workers} repeat {repeat}"
                    );
                }
            }
        }
    }
}

#[test]
fn range_map_violation_gives_one_report_in_a_loop_at_eight_workers() {
    const MODEL: &str = "tests/fixtures/contracts/range_map_violation.tal";
    let args = ["--deterministic", "--exact", "--workers", "8"];
    let first = whole(&run(MODEL, &args, &[]));
    for repeat in 0..150 {
        assert_eq!(whole(&run(MODEL, &args, &[])), first, "repeat {repeat}");
    }
}

#[test]
fn the_tally_of_the_cut_is_small_and_the_report_is_one_threads() {
    const MODEL: &str = "tests/fixtures/seen_disk/many_levels.tal";
    let args = ["--deterministic", "--exact", "--workers", "4"];
    let on = run(MODEL, &args, &[]);
    let levels = on.events("level");
    assert!(levels.len() >= 300, "{} levels", levels.len());
    for level in &levels {
        let frontier = level["frontier"].as_u64().unwrap();
        let bytes = level["cut_tally_bytes"]
            .as_u64()
            .expect("cut_tally_bytes in the level event");
        assert!(
            bytes <= 160 * frontier + 4096,
            "a tally of {bytes} bytes for {frontier} sources: {level}"
        );
        assert!(
            level["cut_tally_rows"].as_u64().unwrap() <= frontier,
            "{level}"
        );
        assert!(
            level["cut_top_ms"].is_number() && level["cut_tally_cpu_ms"].is_number(),
            "{level}"
        );
    }
    let one = run(
        MODEL,
        &["--deterministic", "--exact", "--workers", "1"],
        &[SORTED],
    );
    assert_eq!(whole(&on), whole(&one));
}
