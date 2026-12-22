use super::*;

const LONG: &str = "tests/fixtures/seen_disk/long_keys.tal";

#[test]
fn forced_age_freeze_and_switches_preserve_results() {
    let model = "tests/fixtures/seen_disk/age_freeze_trace.tal";
    let settings = [
        ("TALIA_TEST_SPILL_AT_STATES", "1"),
        ("TALIA_TEST_LEVEL_CHUNK", "1"),
        ("TALIA_TEST_SEEN_AT_STATES", "2"),
        ("--recent-states", "32"),
    ];
    for mode in ["--fingerprint", "--exact"] {
        for workers in ["1", "4", "12"] {
            let args = [
                "--workers",
                workers,
                mode,
                "--property",
                "bounded",
                "--property",
                "stops_before_last",
            ];
            let ram = run(model, &args, &[]);
            assert_eq!(ram.code, Some(0), "{}", ram.report);
            assert!(actuals(&ram).contains(&"Holds".to_string()));
            if workers == "1" {
                let job = ram.report["jobs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|job| job["property"] == "stops_before_last")
                    .unwrap();
                assert_eq!(job["actual"], "Counterexample");
                assert!(!job["trace"]["steps"].as_array().unwrap().is_empty());
            }
            for mask in 0..4 {
                let mut flags = args.to_vec();
                for (bit, name) in ["recent-cache", "candidate-dedupe"].into_iter().enumerate() {
                    if mask & (1 << bit) != 0 {
                        flags.extend(["--disable-opt", name]);
                    }
                }
                let disk = run(model, &flags, &settings);
                assert_eq!(
                    results(&disk, workers == "1"),
                    results(&ram, workers == "1"),
                    "{mode}, workers={workers}, mask={mask}"
                );
                if mask == 0 {
                    assert!(
                        disk.events
                            .iter()
                            .any(|event| event["event"] == "recent_age_rebase"
                                && event["epoch_before"] == 63),
                        "the default path must freeze its clock: {mode}, workers={workers}"
                    );
                    assert!(
                        disk.events
                            .iter()
                            .any(|event| event["event"] == "seen_sweep"
                                && event["recent_entries"].as_u64().is_some_and(|n| n > 32)),
                        "an in-flight expansion must overshoot the entry threshold: {mode}, workers={workers}"
                    );
                }
            }
        }
    }
}

#[test]
fn age_empty_and_disabled_switches_make_progress() {
    let model = "tests/fixtures/seen_disk/age_freeze_trace.tal";
    let settings = [
        ("TALIA_TEST_SPILL_AT_STATES", "1"),
        ("TALIA_TEST_LEVEL_CHUNK", "1"),
        ("TALIA_TEST_SEEN_AT_STATES", "2"),
        ("--recent-states", "1"),
    ];
    let limit = Duration::from_secs(20);
    for mode in ["--fingerprint", "--exact"] {
        let args = ["--workers", "1", mode, "--property", "bounded"];
        let ram = run_within(model, &args, &[], limit);
        let bounded = ram.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "bounded")
            .unwrap();
        assert_eq!(bounded["actual"], "Holds");
        for mask in 0..4 {
            let mut flags = args.to_vec();
            for (bit, name) in ["recent-cache", "candidate-dedupe"].into_iter().enumerate() {
                if mask & (1 << bit) != 0 {
                    flags.extend(["--disable-opt", name]);
                }
            }
            let disk = run_within(model, &flags, &settings, limit);
            let case = format!("{mode}, mask={mask}");
            assert_eq!(results(&disk, true), results(&ram, true), "{case}");
            let moved = disk.events("seen_move");
            assert_eq!(moved.len(), 1, "{case}");
            assert_eq!(moved[0]["cap"], 1, "{case}");
            let sweeps = disk.events("seen_sweep");
            assert!(!sweeps.is_empty(), "{case}");
            if mask & 2 != 0 {
                assert!(
                    sweeps.iter().all(|event| event["recent_waits"] == 0),
                    "{case}"
                );
            } else {
                assert!(
                    sweeps
                        .iter()
                        .any(|event| event["recent_waits"].as_u64().unwrap() > 32),
                    "{case}"
                );
                assert!(
                    disk.events("recent_age_rebase")
                        .iter()
                        .any(|event| event["epoch_before"] == 63 && event["period"] == 1),
                    "{case}"
                );
            }
        }
    }
}

#[test]
fn candidate_waits_swept_before_decisions_preserve_results() {
    let settings = [
        SPILL_AT,
        ("TALIA_TEST_LEVEL_CHUNK", "7"),
        SEEN_AT,
        ("--recent-states", "1"),
    ];
    for mode in ["--fingerprint", "--exact"] {
        let args = ["--workers", "1", mode];
        let model = "tests/fixtures/seen_disk/revisit_small.tal";
        let ram = run(model, &args, &[]);
        let disk = run(model, &args, &settings);
        assert_eq!(results(&disk, true), results(&ram, true), "{mode}");
        let swept = disk
            .events
            .iter()
            .position(|event| {
                event["event"] == "seen_sweep" && event["recent_waits"].as_u64().unwrap_or(0) > 0
            })
            .expect("the fixture must sweep live waits");
        assert!(
            disk.events[swept + 1..]
                .iter()
                .any(|event| event["event"] == "confirm"),
            "the sweep must precede a completed decision pass"
        );
    }
}

#[test]
fn the_cap_and_the_slabs_of_r_change_no_result() {
    let grid = ["--property", "corner", "--property", "bounded"];
    for (model, select) in [
        (LONG, &[][..]),
        (RING, &[]),
        (REVISIT, &[]),
        (GRID, &grid[..]),
    ] {
        for workers in ["1", "4"] {
            let traces = workers == "1";
            let mut args = vec!["--workers", workers, "--exact"];
            args.extend(select);
            let ram = run(model, &args, &[]);
            let cases: [(&str, &[(&str, &str)], &[&str]); 6] = [
                ("default cap", &[], &[]),
                ("cap of 1", &[("--recent-states", "1")], &[]),
                ("slabs off", &[], &["--disable-opt", "row-slabs"]),
                ("budget off", &[], &["--disable-opt", "recent-budget"]),
                (
                    "budget and slabs off",
                    &[],
                    &[
                        "--disable-opt",
                        "recent-budget",
                        "--disable-opt",
                        "row-slabs",
                    ],
                ),
                (
                    "cap of 1, slabs off",
                    &[("--recent-states", "1")],
                    &["--disable-opt", "row-slabs"],
                ),
            ];
            for (case, extra, switch) in cases {
                let mut with = args.clone();
                with.extend(switch);
                let mut settings = vec![SPILL_AT, CHUNK, SEEN_AT];
                settings.extend_from_slice(extra);
                let disk = run(model, &with, &settings);
                let name = format!("{model} {workers} workers {case}");
                assert_moved(&disk, &name, model != GRID);
                assert_eq!(results(&disk, traces), results(&ram, traces), "{name}");
                if !extra.is_empty() {
                    assert!(!disk.events("seen_sweep").is_empty(), "{name}: no sweep");
                }
            }
        }
    }
}

#[test]
fn r_keys_live_in_slabs_and_return_at_a_sweep() {
    let settings = [SPILL_AT, CHUNK, SEEN_AT, ("--recent-states", "5")];
    let on = run(LONG, &["--workers", "1", "--exact"], &settings);
    let sweeps = on.events("seen_sweep");
    assert!(sweeps.len() > 1, "{} sweeps", sweeps.len());
    let cap = on.events("seen_move")[0]["cap"].as_u64().unwrap();
    assert_eq!(cap, 5);
    for (at, sweep) in sweeps.iter().enumerate() {
        let entries = sweep["recent_entries"].as_u64().unwrap();
        let in_slabs = sweep["recent_slab_keys"].as_u64().unwrap();
        assert!(in_slabs > 0 && in_slabs <= entries, "{sweep}");
        assert!(
            sweep["recent_bytes"].as_u64().unwrap() > 5_000 * in_slabs,
            "{sweep}"
        );
        assert_eq!(sweep["cap"].as_u64(), Some(cap), "{sweep}");
        assert_eq!(sweep["sweeps"].as_u64(), Some(at as u64 + 1), "{sweep}");
    }
    let args = ["--workers", "1", "--exact", "--disable-opt", "row-slabs"];
    let off = run(LONG, &args, &settings);
    assert!(!off.events("seen_sweep").is_empty());
    for sweep in off.events("seen_sweep") {
        assert_eq!(sweep["recent_slab_keys"].as_u64(), Some(0), "{sweep}");
    }
}

#[test]
fn the_move_and_sweeps_report_the_recent_cap() {
    let model = WIDE;
    let args = ["--workers", "1", "--exact"];
    let ram = run(model, &args, &[]);
    for (limit_mb, option) in [("4096", None), ("4096", Some("7"))] {
        let mut settings = vec![SPILL_AT, ("TALIA_TEST_LEVEL_CHUNK", "50"), SEEN_AT];
        settings.push(("--memory-limit", limit_mb));
        if let Some(entries) = option {
            settings.push(("--recent-states", entries));
        }
        let disk = run(model, &args, &settings);
        let name = format!("limit {limit_mb} MiB, option {option:?}");
        let moves = disk.events("seen_move");
        assert_eq!(moves.len(), 1, "{name}");
        let (cap, table) = (
            moves[0]["cap"].as_u64().unwrap(),
            moves[0]["table"].as_u64().unwrap(),
        );
        let limit = limit_mb.parse::<u64>().unwrap() << 20;
        match option {
            Some(entries) => assert_eq!(cap, entries.parse::<u64>().unwrap(), "{name}"),
            None => {
                assert!(table > 0 && table < limit / 16, "{name}: table {table}");
                assert_eq!(cap, table, "{name}");
            }
        }
        let sweeps = disk.events("seen_sweep");
        assert!(!sweeps.is_empty(), "{name}: no sweep");
        for sweep in sweeps {
            assert_eq!(sweep["cap"].as_u64(), Some(cap), "{name}: {sweep}");
            let size = sweep[if option.is_some() {
                "recent_entries"
            } else {
                "recent_bytes"
            }]
            .as_u64()
            .unwrap();
            assert!(size > cap.saturating_sub((cap / 16).max(1)), "{sweep}");
        }
        assert_eq!(results(&disk, true), results(&ram, true), "{name}");
    }
}

#[test]
fn the_recent_states_option_is_for_the_native_engine() {
    let check = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", LONG])
            .args(args)
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .output()
            .unwrap()
    };
    let other = check(&["--engine", "tlc", "--recent-states", "5"]);
    assert!(!other.status.success());
    assert!(
        String::from_utf8_lossy(&other.stderr).contains("--recent-states applies only"),
        "{}",
        String::from_utf8_lossy(&other.stderr)
    );
    let zero = check(&["--engine", "native", "--recent-states", "0"]);
    assert!(!zero.status.success());
    assert!(String::from_utf8_lossy(&zero.stderr).contains("positive integer"));
}
