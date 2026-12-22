use super::*;

const LIVE: &str = "tests/fixtures/seen_disk/live_edges.tal";
const DETERM: &str = "tests/fixtures/live_cov/determ_fair.tal";
const VIEW: &str = "tests/fixtures/constraints/view.tal";
const SWITCH: [&str; 2] = ["--disable-opt", "edge-ids-at-once"];
const MOVE_AT_20: (&str, &str) = ("TALIA_TEST_SEEN_AT_STATES", "20");

fn edge_choices(run: &Run) -> Vec<Value> {
    let events: Vec<Value> = run
        .events("optimize_choice")
        .into_iter()
        .filter(|event| event["setting"] == "edge targets")
        .map(|event| {
            let mut choice = event.clone();
            choice.as_object_mut().unwrap().remove("event");
            choice.as_object_mut().unwrap().remove("t_ms");
            choice
        })
        .collect();
    let json: Vec<Value> = run.report["optimize"]
        .as_array()
        .map(|list| {
            list.iter()
                .filter(|choice| choice["setting"] == "edge targets")
                .cloned()
                .collect()
        })
        .unwrap_or_default();
    assert_eq!(events, json, "the engine log and the report disagree");
    events
}

fn ended(run: Run, name: &str) -> Run {
    for job in run.report["jobs"].as_array().unwrap() {
        assert_ne!(job["actual"], "ToolError", "{name}: {}", job["error"]);
    }
    run
}

#[test]
fn each_route_of_d2_reports_its_edge_target_choice() {
    let cases: [(&str, &str, &[&str], Option<(&str, &str, &str)>); 14] = [
        (
            "liveness, default",
            LIVE,
            &["--workers", "4"],
            Some(("at once", "default", "the new route")),
        ),
        (
            "liveness, one worker",
            LIVE,
            &["--workers", "1"],
            Some(("at once", "default", "the new route")),
        ),
        (
            "fairness, default",
            DETERM,
            &["--workers", "4"],
            Some(("at once", "default", "the new route")),
        ),
        (
            "liveness, the switch",
            LIVE,
            &["--workers", "4", "--disable-opt", "edge-ids-at-once"],
            Some(("sorted", "user", "--disable-opt edge-ids-at-once")),
        ),
        (
            "liveness, --deterministic",
            LIVE,
            &["--workers", "4", "--deterministic"],
            Some(("at once", "default", "the new route")),
        ),
        (
            "liveness, --tlc-parity",
            LIVE,
            &["--workers", "4", "--tlc-parity"],
            Some(("at once", "default", "the new route")),
        ),
        (
            "liveness, --deterministic with the switch",
            LIVE,
            &[
                "--workers",
                "4",
                "--deterministic",
                "--disable-opt",
                "deterministic-at-once",
            ],
            Some(("sorted", "user", "--disable-opt deterministic-at-once")),
        ),
        (
            "liveness, --deterministic --stop-at-first",
            LIVE,
            &["--workers", "4", "--deterministic", "--stop-at-first"],
            Some(("at once", "default", "the new route")),
        ),
        (
            "liveness, --tlc-parity with a budget",
            LIVE,
            &["--workers", "4", "--tlc-parity", "--max-states", "100000"],
            Some(("at once", "default", "the new route")),
        ),
        (
            "liveness, --graph",
            LIVE,
            &["--workers", "4", "--graph"],
            Some(("at once", "default", "no rule of the model text applies")),
        ),
        (
            "safety, --graph",
            RING,
            &["--workers", "4", "--graph"],
            Some(("at once", "default", "no rule of the model text applies")),
        ),
        (
            "view that is not proved safe",
            VIEW,
            &[
                "--workers",
                "4",
                "--property",
                "below_five",
                "--unverified-view",
            ],
            Some(("at once", "default", "the new route")),
        ),
        (
            "the switch beats --deterministic",
            LIVE,
            &[
                "--workers",
                "4",
                "--deterministic",
                "--disable-opt",
                "edge-ids-at-once",
            ],
            Some(("sorted", "user", "--disable-opt edge-ids-at-once")),
        ),
        ("safety, no edges", RING, &["--workers", "4"], None),
    ];
    for (name, model, args, want) in cases {
        let found = ended(run(model, args, &[]), name);
        let choices = edge_choices(&found);
        match want {
            None => assert!(choices.is_empty(), "{name}: {choices:?}"),
            Some((choice, decided_by, because)) => {
                assert!(!choices.is_empty(), "{name}: no choice of the edge targets");
                for found in &choices {
                    assert_eq!(found["choice"], choice, "{name}: {found}");
                    assert_eq!(found["decided_by"], decided_by, "{name}: {found}");
                    let text = found["because"].as_str().unwrap();
                    assert!(text.contains(because), "{name}: {found}");
                    assert!(
                        found["scenario"].as_str().is_some_and(|s| !s.is_empty()),
                        "{name}: {found}"
                    );
                }
            }
        }
    }
}

#[test]
fn the_runs_of_d2_stay_on_the_worker_route() {
    for flags in [
        &["--deterministic"][..],
        &["--tlc-parity"][..],
        &["--graph"][..],
        &SWITCH[..],
        &[][..],
    ] {
        let mut args = vec!["--workers", "4"];
        args.extend_from_slice(flags);
        let name = format!("{flags:?}");
        let found = ended(run(LIVE, &args, &[]), &name);
        let routes = found.events("search_route");
        assert!(!routes.is_empty(), "{name}: no search_route");
        assert!(
            routes.iter().all(|r| r["route"] == "worker"),
            "{name}: {routes:?}"
        );
    }
}

#[test]
fn the_route_event_names_the_edge_target_route() {
    for (name, extra, want) in [
        ("default", &[][..], "at once"),
        ("switch", &SWITCH[..], "sorted"),
        ("--deterministic", &["--deterministic"][..], "at once"),
        ("--graph", &["--graph"][..], "at once"),
    ] {
        let mut args = vec!["--workers", "4"];
        args.extend_from_slice(extra);
        let found = ended(run(LIVE, &args, &[]), name);
        let routes = found.events("search_route");
        assert!(!routes.is_empty(), "{name}");
        for route in routes {
            assert_eq!(route["edge_targets"], want, "{name}: {route}");
        }
    }
}

#[test]
fn the_switch_changes_no_result_of_a_liveness_run() {
    let forced: [&[(&str, &str)]; 2] = [&[], &[SPILL_AT, MOVE_AT_20]];
    for model in [LIVE, DETERM] {
        for settings in forced {
            for table in ["--fingerprint", "--exact"] {
                for workers in ["1", "4"] {
                    let name = format!("{model} {table} {workers} {settings:?}");
                    let args = ["--workers", workers, table];
                    let on = ended(run(model, &args, settings), &name);
                    let mut off_args = args.to_vec();
                    off_args.extend_from_slice(&SWITCH);
                    let off = ended(run(model, &off_args, settings), &format!("{name} off"));
                    assert!(
                        actuals(&on).contains(&"Counterexample".to_string()),
                        "{name}: the model has no lasso"
                    );
                    assert_eq!(off.code, on.code, "{name}");
                    assert_eq!(results(&off, false), results(&on, false), "{name}");
                    for job in off.report["jobs"].as_array().unwrap() {
                        if job["actual"] == "Counterexample" {
                            assert_eq!(job["replay"]["checked"], true, "{name}: {job}");
                            assert_eq!(job["replay"]["property"], true, "{name}: {job}");
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn the_switch_gives_the_answers_of_the_ordered_path_at_one_worker() {
    for model in [LIVE, DETERM] {
        let ordered = ended(
            run(
                model,
                &["--workers", "1", "--disable-opt", "seen-disk"],
                &[],
            ),
            "ordered",
        );
        let mut args = vec!["--workers", "1"];
        args.extend_from_slice(&SWITCH);
        let off = ended(run(model, &args, &[]), model);
        assert_eq!(results(&off, false), results(&ordered, false), "{model}");
    }
}

#[test]
fn deterministic_gives_one_output_for_the_same_command_and_the_answers_across_the_switch() {
    for model in [LIVE, DETERM] {
        for switch in [false, true] {
            let mut first: Option<Run> = None;
            for workers in ["1", "2", "4", "8", "4"] {
                let mut args = vec!["--deterministic", "--graph", "--workers", workers];
                if switch {
                    args.extend_from_slice(&SWITCH);
                }
                let name = format!("{model} switch={switch} {workers}");
                let found = ended(run(model, &args, &[]), &name);
                match &first {
                    None => first = Some(found),
                    Some(base) => {
                        assert_eq!(
                            found.report["graph"], base.report["graph"],
                            "{name}: state IDs"
                        );
                        assert_eq!(results(&found, true), results(base, true), "{name}");
                    }
                }
            }
        }
        let on = ended(
            run(model, &["--deterministic", "--workers", "4"], &[]),
            model,
        );
        let mut off_args = vec!["--deterministic", "--workers", "4"];
        off_args.extend_from_slice(&SWITCH);
        let off = ended(run(model, &off_args, &[]), model);
        assert_eq!(
            results(&off, false),
            results(&on, false),
            "{model}: answers"
        );
    }
}

#[test]
fn the_at_once_route_never_drops_the_edge_rows_of_a_run_with_no_pressure() {
    for workers in ["4", "8"] {
        for round in 0..16 {
            let args = ["--workers", workers, "--scenario", "big", "--fingerprint"];
            let found = run("tests/fixtures/live_cov/budget_grid.tal", &args, &[]);
            let name = format!("budget_grid big, {workers} workers, run {round}");
            assert!(found.events("seen_move").is_empty(), "{name}: moved");
            assert_eq!(
                &actuals(&found)[..3],
                ["Holds", "Counterexample", "Holds"],
                "{name}"
            );
        }
    }
}

fn made_by_deterministic(run: &Run) -> Vec<Value> {
    let events: Vec<Value> = run
        .events("optimize_choice")
        .into_iter()
        .filter(|event| event["decided_by"] == "--deterministic")
        .cloned()
        .collect();
    let json = run.report["optimize"]
        .as_array()
        .map(|list| {
            list.iter()
                .filter(|choice| choice["decided_by"] == "--deterministic")
                .count()
        })
        .unwrap_or(0);
    assert_eq!(events.len(), json, "the engine log and the report disagree");
    events
}

#[test]
fn deterministic_turns_nothing_off_on_the_default_route_and_a_run_without_it_reports_none() {
    let plain = ended(
        run(LIVE, &["--workers", "4", "--deterministic"], &[]),
        "deterministic",
    );
    assert!(made_by_deterministic(&plain).is_empty());
    for (name, model, flags) in [
        ("stop", LIVE, &["--deterministic", "--stop-at-first"][..]),
        (
            "budget",
            LIVE,
            &["--deterministic", "--max-states", "100000"][..],
        ),
        (
            "fingerprint",
            RING,
            &["--deterministic", "--fingerprint"][..],
        ),
    ] {
        let mut args = vec!["--workers", "4"];
        args.extend_from_slice(flags);
        let found = ended(run(model, &args, &[]), name);
        assert!(made_by_deterministic(&found).is_empty(), "{name}");
    }
    let plain = ended(run(LIVE, &["--workers", "4"], &[]), "plain");
    assert!(made_by_deterministic(&plain).is_empty());
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", LIVE, "--engine", "native", "--workers", "4"])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    assert!(!String::from_utf8_lossy(&output.stderr).contains("--deterministic"));
    let parity = ended(
        run(
            RING,
            &["--workers", "4", "--tlc-parity", "--fingerprint"],
            &[],
        ),
        "parity",
    );
    let tlc: Vec<_> = parity
        .events("optimize_choice")
        .into_iter()
        .filter(|event| event["decided_by"] == "--tlc-parity")
        .collect();
    assert!(tlc.is_empty(), "{tlc:?}");
}

#[test]
fn deterministic_names_the_publication_optimizations_it_turns_off_on_the_ordered_path() {
    let args = ["--workers", "4", "--disable-opt", "seen-disk"];
    let mut with = args.to_vec();
    with.push("--deterministic");
    let live = ended(run(LIVE, &with, &[]), "ordered liveness");
    let settings: Vec<_> = made_by_deterministic(&live)
        .iter()
        .map(|event| event["setting"].as_str().unwrap().to_string())
        .collect();
    assert!(
        settings.contains(&"parallel publication".to_string()),
        "{settings:?}"
    );
    let safe = ended(run(RING, &with, &[]), "ordered safety");
    let settings: Vec<_> = made_by_deterministic(&safe)
        .iter()
        .map(|event| event["setting"].as_str().unwrap().to_string())
        .collect();
    assert!(
        settings.contains(&"batch publication".to_string()),
        "{settings:?}"
    );
    for model in [LIVE, RING] {
        let plain = ended(run(model, &args, &[]), "ordered plain");
        assert!(made_by_deterministic(&plain).is_empty(), "{model}");
    }
}
