use super::*;

const LIVE: &str = "tests/fixtures/seen_disk/live_edges.tal";
const SAFE: &str = "tests/fixtures/live_cov/stop_safe_live.tal";
const TWO: &str = "tests/fixtures/stop-path/two_searches.tal";
const LIVE_PROPERTIES: [&str; 3] = ["reaches_corner", "b_returns", "a_returns"];
const LIVE_ARGS: [&str; 5] = [
    "--scenario",
    "fair_steps",
    "--workers",
    "2",
    "--fingerprint",
];
const LIVE_SETTINGS: [(&str, &str); 3] = [
    ("TALIA_TEST_SPILL_AT_STATES", "60"),
    ("TALIA_TEST_SEEN_AT_STATES", "20"),
    ("TALIA_TEST_LEVEL_CHUNK", "3"),
];
const SMALL_SETTINGS: [(&str, &str); 3] = [
    ("TALIA_TEST_SPILL_AT_STATES", "20"),
    ("TALIA_TEST_SEEN_AT_STATES", "10"),
    ("TALIA_TEST_LEVEL_CHUNK", "3"),
];
const WAIT_MS: &str = "2500";

fn with_stop<'a>(base: &[(&'a str, &'a str)], stop: &'a str) -> Vec<(&'a str, &'a str)> {
    let mut settings = base.to_vec();
    settings.push(("TALIA_TEST_SEEN_STOP", stop));
    settings
}

fn assert_worker_route(run: &Run, name: &str) {
    let routes = run.events("search_route");
    assert!(!routes.is_empty(), "{name}: no search_route event");
    for route in routes {
        assert_eq!(route["route"], "worker", "{name}: {route}");
    }
}

fn job<'a>(run: &'a Run, property: &str) -> &'a Value {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no job {property}: {}", run.report))
}

fn job_of<'a>(run: &'a Run, scenario: &str, property: &str) -> &'a Value {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property && job["scenario"] == scenario)
        .unwrap_or_else(|| panic!("no job {scenario} {property}: {}", run.report))
}

fn error_text(job: &Value) -> String {
    job["error"].as_str().unwrap_or_default().to_string()
}

fn assert_no_wrong_holds(run: &Run, properties: &[&str], name: &str) {
    assert_ne!(run.code, Some(0), "{name}: {}", run.report);
    for property in properties {
        assert_ne!(
            job(run, property)["actual"],
            "Holds",
            "{name}: {property}: {}",
            run.report
        );
    }
}

fn assert_full_replay(job: &Value, name: &str) {
    assert_eq!(job["actual"], "Counterexample", "{name}: {job}");
    assert!(
        job["trace"].is_array() || job["trace"].is_object(),
        "{name}: no trace: {job}"
    );
    assert_eq!(
        job["replay"]["checked"], true,
        "{name}: replay not full: {job}"
    );
    assert!(
        job["replay"]["steps"].as_u64().unwrap() > 0,
        "{name}: {job}"
    );
    assert!(job["replay"]["fault"].is_null(), "{name}: {job}");
}

const MEMORY_PHASES: [&str; 4] = ["K", "L", "P", "A"];
const ALL_PHASES: [&str; 7] = ["K", "L", "P", "A", "V", "D", "E"];

#[test]
fn a_memory_stop_in_a_phase_of_a_liveness_run_gives_no_holds() {
    for phase in MEMORY_PHASES {
        let stop = format!("{phase}:memory");
        let run = run(LIVE, &LIVE_ARGS, &with_stop(&LIVE_SETTINGS, &stop));
        let name = format!("memory stop {phase}");
        assert_worker_route(&run, &name);
        assert!(!run.events("seen_move").is_empty(), "{name}: no seen move");
        assert_no_wrong_holds(&run, &LIVE_PROPERTIES, &name);
        for property in LIVE_PROPERTIES {
            let found = job(&run, property);
            assert_eq!(found["actual"], "ToolError", "{name}: {found}");
            let text = error_text(found);
            assert!(
                text.contains("memory limit") && text.contains(&format!("phase {phase}")),
                "{name}: {text}"
            );
        }
    }
}

#[test]
fn a_j_stop_never_comes_in_a_liveness_run_because_the_move_is_first() {
    let free = run(LIVE, &LIVE_ARGS, &LIVE_SETTINGS);
    assert_worker_route(&free, "free");
    let stopped = run(LIVE, &LIVE_ARGS, &with_stop(&LIVE_SETTINGS, "J:memory"));
    assert_eq!(results(&stopped, true), results(&free, true));
    let move_event = &free.events("seen_move")[0];
    assert_eq!(move_event["rule"], "spill", "{move_event}");
    assert_eq!(move_event["early"], true, "{move_event}");
}

#[test]
fn a_timeout_inside_a_phase_of_a_liveness_run_gives_timeouts() {
    for phase in ALL_PHASES {
        let stop = format!("{phase}:{WAIT_MS}");
        let mut args = LIVE_ARGS.to_vec();
        args.extend(["--timeout", "2"]);
        let run = run(LIVE, &args, &with_stop(&LIVE_SETTINGS, &stop));
        let name = format!("timeout in {phase}");
        assert_worker_route(&run, &name);
        assert_eq!(run.code, Some(1), "{name}: {}", run.report);
        assert_no_wrong_holds(&run, &LIVE_PROPERTIES, &name);
        for property in LIVE_PROPERTIES {
            assert_eq!(
                job(&run, property)["actual"],
                "Timeout",
                "{name}: {}",
                run.report
            );
        }
    }
}

#[cfg(unix)]
#[test]
fn an_interrupt_inside_a_phase_of_a_liveness_run_gives_no_holds() {
    for phase in ALL_PHASES {
        let stop = format!("{phase}:interrupt");
        let run = run(LIVE, &LIVE_ARGS, &with_stop(&LIVE_SETTINGS, &stop));
        let name = format!("interrupt in {phase}");
        assert_worker_route(&run, &name);
        assert_no_wrong_holds(&run, &LIVE_PROPERTIES, &name);
        for property in LIVE_PROPERTIES {
            let found = job(&run, property);
            assert_eq!(found["actual"], "ToolError", "{name}: {found}");
            assert!(error_text(found).contains("interrupted"), "{name}: {found}");
        }
    }
}

#[test]
fn a_counterexample_found_before_a_stop_is_kept_and_replayed() {
    let stops = ["E5", "K", "L", "V2", "D3"];
    for stop in stops {
        for what in ["memory", "interrupt", WAIT_MS] {
            if cfg!(not(unix)) && what == "interrupt" {
                continue;
            }
            let spec = format!("{stop}:{what}");
            let mut args = vec!["--workers", "2", "--fingerprint"];
            if what == WAIT_MS {
                args.extend(["--timeout", "2"]);
            }
            let run = run(SAFE, &args, &with_stop(&SMALL_SETTINGS, &spec));
            let name = format!("safe_live, stop {spec}");
            assert_worker_route(&run, &name);
            assert_no_wrong_holds(&run, &["returns"], &name);
            assert_full_replay(job(&run, "not_three"), &name);
            assert_eq!(
                job(&run, "returns")["actual"]
                    .as_str()
                    .map(|a| a != "Holds"),
                Some(true),
                "{name}"
            );
        }
    }
}

#[test]
fn the_safe_live_fixture_has_a_replayed_counterexample_and_a_holding_liveness_job() {
    let free = run(SAFE, &["--workers", "2", "--fingerprint"], &SMALL_SETTINGS);
    assert_worker_route(&free, "free");
    assert!(!free.events("seen_move").is_empty());
    assert_full_replay(job(&free, "not_three"), "free");
    assert_eq!(job(&free, "returns")["actual"], "Holds", "{}", free.report);
}

#[test]
fn a_timeout_in_a_later_search_keeps_the_decided_scenario() {
    let args = ["--workers", "2", "--fingerprint", "--timeout", "2"];
    let free = run(TWO, &["--workers", "2", "--fingerprint"], &SMALL_SETTINGS);
    assert_worker_route(&free, "free");
    assert_eq!(free.events("search_route").len(), 2, "two searches");
    let stop = format!("E6:{WAIT_MS}");
    let run = run(TWO, &args, &with_stop(&SMALL_SETTINGS, &stop));
    assert_worker_route(&run, "timeout E6");
    for property in ["bounded", "reaches_two"] {
        assert_eq!(
            job_of(&run, "one", property)["actual"],
            "Holds",
            "{}",
            run.report
        );
    }
    assert_eq!(
        job_of(&run, "two", "reaches_two")["actual"],
        "Timeout",
        "{}",
        run.report
    );
}

#[cfg(unix)]
#[test]
fn an_interrupt_in_a_later_search_keeps_the_decided_safety_job() {
    let run = run(
        TWO,
        &["--workers", "2", "--fingerprint"],
        &with_stop(&SMALL_SETTINGS, "E4:interrupt"),
    );
    assert_worker_route(&run, "interrupt E4");
    assert_ne!(
        job_of(&run, "two", "reaches_two")["actual"],
        "Holds",
        "{}",
        run.report
    );
    assert_eq!(
        job_of(&run, "one", "bounded")["actual"],
        "Holds",
        "the safety job of scenario one was decided before the stop: {}",
        run.report
    );
}

#[test]
fn a_memory_stop_in_a_later_search_keeps_the_decided_safety_job() {
    let run = run(
        TWO,
        &["--workers", "2", "--fingerprint"],
        &with_stop(&SMALL_SETTINGS, "E4:memory"),
    );
    assert_worker_route(&run, "memory E4");
    assert_ne!(run.code, Some(0), "{}", run.report);
    assert_ne!(
        job_of(&run, "two", "reaches_two")["actual"],
        "Holds",
        "{}",
        run.report
    );
    assert_eq!(
        job_of(&run, "one", "bounded")["actual"],
        "Holds",
        "the safety job of scenario one was decided before the stop: {}",
        run.report
    );
}

const LATE_SETTINGS: [(&str, &str); 3] = [
    ("TALIA_TEST_SPILL_AT_STATES", "60"),
    ("TALIA_TEST_SEEN_AT_STATES", "100"),
    ("TALIA_TEST_LEVEL_CHUNK", "7"),
];

#[test]
fn the_faults_after_the_move_of_a_liveness_run_are_engine_errors() {
    let faults: [(&str, &[(&str, &str)], &str); 4] = [
        (
            "run-cut",
            &[("TALIA_TEST_SEEN_READS", "sequence")],
            "were written",
        ),
        ("late-drop-segment", &[], "lost a late state: count 4"),
        ("level-block", &[], "wrong checksum"),
        ("late-shift", &[], "a successor changed"),
    ];
    for (fault, extra, text) in faults {
        let mut settings = LATE_SETTINGS.to_vec();
        settings.push(("TALIA_TEST_SEEN_FAULT", fault));
        settings.extend_from_slice(extra);
        let run = run(LIVE, &LIVE_ARGS, &settings);
        let name = format!("fault {fault}");
        assert_worker_route(&run, &name);
        assert_no_wrong_holds(&run, &LIVE_PROPERTIES, &name);
        for property in LIVE_PROPERTIES {
            let found = job(&run, property);
            assert_eq!(found["actual"], "ToolError", "{name}: {found}");
            assert!(error_text(found).contains(text), "{name}: {found}");
        }
    }
}

#[test]
fn a_stop_in_the_middle_of_a_liveness_run_never_gives_a_safety_job_holds() {
    for what in ["memory", "interrupt", WAIT_MS] {
        if cfg!(not(unix)) && what == "interrupt" {
            continue;
        }
        let spec = format!("E2:{what}");
        let mut args = vec!["--workers", "2", "--fingerprint"];
        if what == WAIT_MS {
            args.extend(["--timeout", "2"]);
        }
        let run = run(SAFE, &args, &with_stop(&SMALL_SETTINGS, &spec));
        let name = format!("safe_live, stop {spec}");
        assert_worker_route(&run, &name);
        assert_no_wrong_holds(&run, &["not_three", "returns"], &name);
    }
}

#[test]
fn a_stop_in_the_last_level_end_cuts_only_the_liveness_job() {
    for what in ["interrupt", WAIT_MS] {
        if cfg!(not(unix)) && what == "interrupt" {
            continue;
        }
        let spec = format!("E10:{what}");
        let mut args = vec!["--workers", "2", "--fingerprint"];
        if what == WAIT_MS {
            args.extend(["--timeout", "2"]);
        }
        let run = run(SAFE, &args, &with_stop(&SMALL_SETTINGS, &spec));
        let name = format!("safe_live, stop {spec}");
        assert_worker_route(&run, &name);
        assert_eq!(run.events("level").len(), 10, "{name}: the last level end");
        assert_full_replay(job(&run, "not_three"), &name);
        assert_ne!(
            job(&run, "returns")["actual"],
            "Holds",
            "{name}: {}",
            run.report
        );
        assert_ne!(run.code, Some(0), "{name}");
    }
}

#[test]
fn a_stop_in_the_finish_of_a_liveness_run_cuts_only_the_liveness_job() {
    for (what, expect) in [(WAIT_MS, "Timeout"), ("interrupt", "ToolError")] {
        if cfg!(not(unix)) && what == "interrupt" {
            continue;
        }
        let spec = format!("F:{what}");
        let mut args = vec!["--workers", "2", "--fingerprint"];
        if what == WAIT_MS {
            args.extend(["--timeout", "2"]);
        }
        let run = run(SAFE, &args, &with_stop(&SMALL_SETTINGS, &spec));
        let name = format!("safe_live, stop {spec}");
        assert_worker_route(&run, &name);
        assert_eq!(
            job(&run, "returns")["actual"],
            expect,
            "{name}: {}",
            run.report
        );
        assert_full_replay(job(&run, "not_three"), &name);
        let finishes = run.events("liveness_finish");
        assert_eq!(finishes.len(), 1, "{name}");
        assert!(
            !finishes[0]["cut"].is_null(),
            "{name}: the finish was not cut: {}",
            finishes[0]
        );
    }
}

#[cfg(unix)]
#[test]
fn a_signal_after_two_searches_keeps_the_decided_liveness_job_of_the_first_on_all_routes() {
    let signal = ("TALIA_TEST_SIGTERM_BEFORE_REPORT", "report_signal");
    for route in ["worker", "sorted", "ordered"] {
        let mut args = vec!["--workers", "2", "--exact"];
        match route {
            "sorted" => args.extend(["--disable-opt", "edge-ids-at-once"]),
            "ordered" => args.extend(["--disable-opt", "seen-disk"]),
            _ => {}
        }
        let mut settings = SMALL_SETTINGS.to_vec();
        settings.push(signal);
        let run = run(TWO, &args, &settings);
        let name = format!("route {route}");
        let routes = run.events("search_route");
        assert_eq!(routes.len(), 2, "{name}");
        for found in routes {
            assert_eq!(
                found["route"],
                if route == "ordered" {
                    "ordered"
                } else {
                    "worker"
                },
                "{name}"
            );
        }
        for property in ["bounded", "reaches_two"] {
            assert_eq!(
                job_of(&run, "one", property)["actual"],
                "Holds",
                "{name}: {property}: {}",
                run.report
            );
            assert!(job_of(&run, "one", property)["error"].is_null(), "{name}");
        }
        assert_ne!(
            job_of(&run, "two", "reaches_two")["actual"],
            "Holds",
            "{name}: the graph that the signal stopped never holds: {}",
            run.report
        );
        assert_ne!(run.code, Some(0), "{name}: {}", run.report);
    }
}

fn two_with_a_counterexample() -> String {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!("talia-cc-{}-{n}.tal", std::process::id()));
    std::fs::write(
        &path,
        "param width: Int\nstate lane: Int\nstate phase: Int\ninit { choose value in 0..63 { lane = value\n  phase = 0 } }\n\
         action move { next { phase' = (phase + 1) % 3 } }\nstep { move }\n\
         invariant bounded { phase >= 0 && phase <= 2 && width >= 1 }\ninvariant report_signal { phase >= 0 }\n\
         temporal avoid_two { always { phase != 2 } }\ntemporal reaches_two { eventually { phase == 2 } }\n\
         scenario one { width = 1 }\nscenario two { width = 2 }\n\
         spec first { run one\n  check bounded, avoid_two\n  fair move }\n\
         spec second { run two\n  check bounded, reaches_two, report_signal\n  fair move }\n",
    )
    .unwrap();
    path.to_str().unwrap().to_string()
}

#[cfg(unix)]
#[test]
fn a_signal_after_two_searches_keeps_the_decided_liveness_counterexample_of_the_first() {
    let model = two_with_a_counterexample();
    let signal = ("TALIA_TEST_SIGTERM_BEFORE_REPORT", "report_signal");
    for route in ["worker", "sorted", "ordered"] {
        let mut args = vec!["--workers", "2", "--exact"];
        match route {
            "sorted" => args.extend(["--disable-opt", "edge-ids-at-once"]),
            "ordered" => args.extend(["--disable-opt", "seen-disk"]),
            _ => {}
        }
        let mut settings = SMALL_SETTINGS.to_vec();
        settings.push(signal);
        let run = run(&model, &args, &settings);
        assert_full_replay(job_of(&run, "one", "avoid_two"), route);
        assert!(
            job_of(&run, "one", "avoid_two")["error"].is_null(),
            "{route}"
        );
        assert_eq!(job_of(&run, "one", "bounded")["actual"], "Holds", "{route}");
        assert_ne!(
            job_of(&run, "two", "reaches_two")["actual"],
            "Holds",
            "{route}"
        );
    }
    let _ = std::fs::remove_file(model);
}

#[test]
fn a_stop_in_a_later_search_keeps_the_decided_liveness_job_of_the_earlier_one() {
    let model = two_with_a_counterexample();
    let cases: [(&str, &[&str], &str); 3] = [
        ("interrupt", &[], "E4:interrupt"),
        ("memory", &[], "E4:memory"),
        ("timeout", &["--timeout", "2"], "E6:2500"),
    ];
    for (name, extra, stop) in cases {
        for sorted in [false, true] {
            let mut args = vec!["--workers", "2", "--exact"];
            args.extend_from_slice(extra);
            if sorted {
                args.extend(["--disable-opt", "edge-ids-at-once"]);
            }
            let label = format!("{name}, sorted {sorted}");
            let run = run(&model, &args, &with_stop(&SMALL_SETTINGS, stop));
            assert_worker_route(&run, &label);
            assert_eq!(
                job_of(&run, "one", "bounded")["actual"],
                "Holds",
                "{label}: {}",
                run.report
            );
            assert_full_replay(job_of(&run, "one", "avoid_two"), &label);
            assert!(
                job_of(&run, "one", "avoid_two")["error"].is_null(),
                "{label}"
            );
            assert_ne!(
                job_of(&run, "two", "reaches_two")["actual"],
                "Holds",
                "{label}: {}",
                run.report
            );
        }
    }
    for (name, extra, stop) in cases {
        let mut args = vec!["--workers", "2", "--exact"];
        args.extend_from_slice(extra);
        let run = run(TWO, &args, &with_stop(&SMALL_SETTINGS, stop));
        for property in ["bounded", "reaches_two"] {
            assert_eq!(
                job_of(&run, "one", property)["actual"],
                "Holds",
                "{name}: {property}: {}",
                run.report
            );
        }
        assert_ne!(
            job_of(&run, "two", "reaches_two")["actual"],
            "Holds",
            "{name}: {}",
            run.report
        );
    }
    let _ = std::fs::remove_file(model);
}

#[test]
fn a_disk_fault_in_a_liveness_run_is_an_engine_error() {
    let faults = [
        ("edge-drop-row", "lost an edge: count 6"),
        ("edge-lose-buffer", "lost an edge: count 6"),
        ("edge-drop-segment", "lost an edge: count 6"),
        ("drop-candidate", "lost a candidate"),
        ("run-damage", "the seen file"),
        ("candidate-damage", "the seen file"),
        ("late-cut", "the seen file"),
    ];
    for (fault, text) in faults {
        let mut args = LIVE_ARGS.to_vec();
        args.extend(["--recent-states", "8"]);
        let run = run(
            LIVE,
            &args,
            &[
                LIVE_SETTINGS[0],
                LIVE_SETTINGS[1],
                LIVE_SETTINGS[2],
                ("TALIA_TEST_SEEN_FAULT", fault),
            ],
        );
        let name = format!("fault {fault}");
        assert_worker_route(&run, &name);
        assert_no_wrong_holds(&run, &LIVE_PROPERTIES, &name);
        for property in LIVE_PROPERTIES {
            let found = job(&run, property);
            assert_eq!(found["actual"], "ToolError", "{name}: {found}");
            assert!(error_text(found).contains(text), "{name}: {found}");
        }
    }
}

const EARLY_SWEEP: (&str, &str) = ("TALIA_TEST_SEEN_EARLY", "30");

#[test]
fn a_liveness_run_sweeps_r_only_when_the_early_rule_says_so() {
    let mut args = LIVE_ARGS.to_vec();
    args.extend(["--recent-states", "3"]);
    let without = run(LIVE, &args, &LIVE_SETTINGS);
    assert_worker_route(&without, "no early rule");
    assert!(
        without.events("seen_sweep").is_empty(),
        "a sweep without the early rule"
    );
    let mut settings = LIVE_SETTINGS.to_vec();
    settings.push(EARLY_SWEEP);
    let with = run(LIVE, &args, &settings);
    assert!(
        !with.events("seen_sweep").is_empty(),
        "no sweep with TALIA_TEST_SEEN_EARLY=30"
    );
    assert_eq!(
        results(&with, false),
        results(&without, false),
        "a sweep changes no answer"
    );
}

#[test]
fn a_dropped_entry_of_a_sweep_in_a_liveness_run_is_an_engine_error() {
    let mut settings = LIVE_SETTINGS.to_vec();
    settings.extend([EARLY_SWEEP, ("TALIA_TEST_SEEN_FAULT", "sweep-drop")]);
    let run = run(LIVE, &LIVE_ARGS, &settings);
    assert_worker_route(&run, "sweep-drop");
    assert_eq!(run.events("seen_sweep_drop").len(), 1);
    assert_no_wrong_holds(&run, &LIVE_PROPERTIES, "sweep-drop");
    for property in LIVE_PROPERTIES {
        let found = job(&run, property);
        assert_eq!(found["actual"], "ToolError", "{found}");
        assert!(
            error_text(found).contains("lost a state: count 5"),
            "{found}"
        );
    }
}

const MERGE: &str = "tests/fixtures/live_cov/stop_merge_live.tal";
const MERGE_ARGS: [&str; 4] = ["--workers", "1", "--recent-states", "1"];
const MERGE_SETTINGS: [(&str, &str); 5] = [
    ("TALIA_TEST_SEEN_FP_BITS", "16"),
    ("TALIA_TEST_SPILL_AT_STATES", "2"),
    ("TALIA_TEST_SEEN_AT_STATES", "4"),
    ("TALIA_TEST_LEVEL_CHUNK", "1"),
    ("TALIA_TEST_SEEN_EARLY", "1"),
];
const MERGE_PROPERTIES: [&str; 2] = ["reaches_four", "visits_110"];

#[test]
fn a_liveness_run_makes_a_tier_merge() {
    let run = run(MERGE, &MERGE_ARGS, &MERGE_SETTINGS);
    assert_worker_route(&run, "merge control");
    assert!(!run.events("seen_sweep").is_empty());
    assert_eq!(run.confirmed("merges"), 1);
    assert_eq!(run.events("search")[0]["states"], 15);
    assert_eq!(run.events("search")[0]["transitions"], 16);
}

#[test]
fn a_merged_run_left_out_in_a_liveness_run_is_an_engine_error() {
    let mut settings = MERGE_SETTINGS.to_vec();
    settings.push(("TALIA_TEST_SEEN_FAULT", "merge-drop-run"));
    let run = run(MERGE, &MERGE_ARGS, &settings);
    assert_worker_route(&run, "merge-drop-run");
    assert_no_wrong_holds(&run, &MERGE_PROPERTIES, "merge-drop-run");
    for property in MERGE_PROPERTIES {
        let found = job(&run, property);
        assert_eq!(found["actual"], "ToolError", "{found}");
        assert!(
            error_text(found).contains("lost a state: count 5"),
            "{found}"
        );
    }
}

#[test]
fn a_missed_lookup_in_a_merged_run_changes_the_counts_of_a_liveness_run_and_no_verdict() {
    let clean = run(MERGE, &MERGE_ARGS, &MERGE_SETTINGS);
    let mut settings = MERGE_SETTINGS.to_vec();
    settings.push(("TALIA_TEST_SEEN_FAULT", "merged-lookup-miss"));
    let missing = run(MERGE, &MERGE_ARGS, &settings);
    assert_worker_route(&missing, "merged-lookup-miss");
    let faults = missing.events("seen_merged_lookup_fault");
    assert_eq!(faults.len(), 1);
    assert_eq!(faults[0]["partition"], 11);
    assert_eq!(faults[0]["tier"], 1);
    assert_eq!(missing.events("search")[0]["states"], 16);
    assert_eq!(missing.events("search")[0]["transitions"], 17);
    assert_eq!(clean.events("search")[0]["states"], 15);
    assert_eq!(actuals(&missing), actuals(&clean));
}

#[test]
fn a_limit_that_makes_the_exact_run_sweep_gives_the_answer_of_a_roomy_limit() {
    const GRID: &str = "tests/fixtures/live_cov/sweep_trigger.tal";
    let args = ["--workers", "2", "--exact"];
    let no_cross_check = ("TALIA_TEST_NO_CROSS_CHECK", "1");
    let roomy = run(GRID, &args, &[("--memory-limit", "4096"), no_cross_check]);
    assert!(roomy.events("seen_sweep").is_empty(), "the roomy run swept");
    let peak = roomy
        .events("memory")
        .iter()
        .filter_map(|event| event["resident"].as_u64())
        .max()
        .expect("a memory event");
    let limit = ((peak as f64 * 0.96) / (1024.0 * 1024.0)).ceil() as u64;
    let limit = limit.to_string();
    let tight = run(GRID, &args, &[("--memory-limit", &limit), no_cross_check]);
    assert!(
        !tight.events("seen_sweep").is_empty(),
        "the tight run made no sweep"
    );
    assert_eq!(actuals(&roomy), ["Holds", "Holds"]);
    assert_eq!(results(&tight, false), results(&roomy, false));
}
