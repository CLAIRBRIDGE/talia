use super::{answer_differences, differences, results, run_with, spill};

const MODELS: &[&str] = &[
    "examples/public/ports/DieHard/model.tal",
    "tests/fixtures/constraints/state.tal",
    "tests/fixtures/symmetry/multi-orbit.tal",
    "tests/fixtures/search-dedupe/ring.tal",
];

#[test]
fn incremental_encoding_preserves_fingerprint_results_and_spilled_replay() {
    let flags = ["--engine", "native", "--workers", "1", "--fingerprint"];
    let wrong = answer_differences(MODELS, &["incremental-state-encoding"], &flags);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));

    let folder = spill::folder("incremental");
    let model = "tests/fixtures/level_disk/midlevel.tal";
    let run = |name: &str, switch: &[&str]| {
        let log = folder.join(format!("{name}.jsonl"));
        let mut args = flags.to_vec();
        args.extend([
            "--memory-limit",
            "256",
            "--engine-log",
            log.to_str().unwrap(),
        ]);
        args.extend(switch);
        let (code, report) = run_with(
            model,
            &args,
            &[(spill::SPILL_AT.0, "4"), ("TALIA_TEST_SEEN_AT_STATES", "8")],
        );
        assert!(
            spill::events(&log, "spill")
                .iter()
                .any(|e| e["complete"] == true)
        );
        assert!(!spill::events(&log, "seen_move").is_empty(), "{report}");
        assert_eq!(
            spill::events(&log, "incremental_encoding").is_empty(),
            name == "off"
        );
        assert!(
            report["jobs"].as_array().unwrap().iter().any(|job| {
                job["actual"] == "Counterexample" && job["trace"]["steps"].is_array()
            }),
            "{report}"
        );
        results(code, &report, true)
    };
    assert_eq!(
        run("on", &[]),
        run("off", &["--disable-opt", "incremental-state-encoding"])
    );
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn the_dense_seen_switch_changes_no_result() {
    let one = ["--engine", "native", "--workers", "1", "--fingerprint"];
    let four = ["--engine", "native", "--workers", "4", "--fingerprint"];
    let mut wrong = differences(MODELS, &["dense-seen"], &one, true);
    wrong.extend(differences(MODELS, &["dense-seen"], &four, false));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_dense_seen_switch_changes_no_result_of_a_spill_and_move() {
    let flags = ["--engine", "native", "--workers", "1", "--fingerprint"];
    let folder = spill::folder("dense");
    let model = "tests/fixtures/level_disk/midlevel.tal";
    let run = |name: &str, switch: &[&str]| {
        let log = folder.join(format!("{name}.jsonl"));
        let mut args = flags.to_vec();
        args.extend([
            "--memory-limit",
            "256",
            "--engine-log",
            log.to_str().unwrap(),
        ]);
        args.extend(switch);
        let (code, report) = run_with(
            model,
            &args,
            &[(spill::SPILL_AT.0, "4"), ("TALIA_TEST_SEEN_AT_STATES", "8")],
        );
        assert!(
            spill::events(&log, "spill")
                .iter()
                .any(|e| e["complete"] == true)
        );
        assert!(!spill::events(&log, "seen_move").is_empty(), "{report}");
        results(code, &report, true)
    };
    assert_eq!(
        run("dense", &[]),
        run("doubling", &["--disable-opt", "dense-seen"])
    );
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_symmetric_search_keeps_the_old_scheme_and_gives_the_same_results() {
    let flags = ["--engine", "native", "--workers", "1", "--fingerprint"];
    let folder = spill::folder("symmetry-scheme");
    let run = |model: &str, name: &str, switch: &[&str]| {
        let log = folder.join(format!("{name}.jsonl"));
        let mut args = flags.to_vec();
        args.extend(["--engine-log", log.to_str().unwrap()]);
        args.extend(switch);
        let (code, report) = run_with(model, &args, &[]);
        (
            results(code, &report, true),
            spill::events(&log, "incremental_encoding").len(),
        )
    };
    let symmetric = "tests/fixtures/symmetry/one-spec.tal";
    let (on, on_events) = run(symmetric, "symmetric-on", &[]);
    let (off, off_events) = run(
        symmetric,
        "symmetric-off",
        &["--disable-opt", "incremental-state-encoding"],
    );
    assert_eq!(
        on, off,
        "{symmetric}: the same states, transitions and verdicts"
    );
    assert_eq!(on_events, 0, "a symmetric search used the parts scheme");
    assert_eq!(off_events, 0);
    let (_, control_events) = run("tests/fixtures/level_disk/midlevel.tal", "control", &[]);
    assert!(
        control_events > 0,
        "the control search did not use the parts scheme"
    );
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn the_optimization_choice_changes_no_result_and_says_who_chose() {
    let flags = ["--engine", "native", "--workers", "1", "--fingerprint"];
    let folder = spill::folder("optimize-choice");
    let fixtures = [
        (
            "symmetric",
            "tests/fixtures/symmetry/one-spec.tal",
            "model text",
            "bytes",
            0,
        ),
        (
            "plain",
            "tests/fixtures/level_disk/midlevel.tal",
            "default",
            "parts",
            1,
        ),
    ];
    for (what, model, decided_by, choice, parts_events) in fixtures {
        let run = |label: &str, extra: &[&str]| {
            let log = folder.join(format!("{what}-{label}.jsonl"));
            let mut args = flags.to_vec();
            args.extend(["--engine-log", log.to_str().unwrap()]);
            args.extend(extra);
            let (code, report) = run_with(model, &args, &[]);
            let events: Vec<_> = spill::events(&log, "optimize_choice")
                .into_iter()
                .filter(|event| event["setting"] == "fingerprint scheme")
                .collect();
            assert_eq!(events.len(), 1, "{what} {label}: {events:?}");
            let encoded = spill::events(&log, "incremental_encoding").len();
            (
                results(code, &report, true),
                report["optimize"].clone(),
                events[0].clone(),
                encoded,
            )
        };
        let (auto, auto_json, auto_event, auto_encoded) = run("auto", &[]);
        let (off, off_json, _, _) = run("off", &["--optimize", "off"]);
        let (forced, forced_json, _, forced_encoded) =
            run("forced", &["--disable-opt", "incremental-state-encoding"]);
        assert_eq!(auto, off, "{what}: auto against off");
        assert_eq!(auto, forced, "{what}: auto against the forced switch");
        assert_eq!(
            auto_json[0]["decided_by"], decided_by,
            "{what}: {auto_json}"
        );
        assert_eq!(auto_json[0]["choice"], choice, "{what}: {auto_json}");
        assert_eq!(auto_event["decided_by"], decided_by, "{what}: {auto_event}");
        assert!(
            auto_json[0]["scenario"]
                .as_str()
                .is_some_and(|name| !name.is_empty()),
            "{what}: the choice names its scenario: {auto_json}"
        );
        assert_eq!(off_json[0]["decided_by"], "user", "{what}: {off_json}");
        assert_eq!(
            forced_json[0]["decided_by"], "user",
            "{what}: {forced_json}"
        );
        assert_eq!(forced_json[0]["choice"], "bytes", "{what}");
        assert_eq!(
            auto_encoded > 0,
            parts_events > 0,
            "{what}: the scheme in use"
        );
        assert_eq!(forced_encoded, 0, "{what}: the forced switch uses bytes");
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_run_that_keeps_full_states_makes_no_fingerprint_scheme_choice() {
    let flags = ["--engine", "native", "--workers", "1"];
    let (_, liveness) = run_with("tests/fixtures/always-stop/fair1.tal", &flags, &[]);
    let choices = liveness["optimize"].as_array().unwrap();
    assert!(
        choices
            .iter()
            .all(|choice| choice["setting"] != "fingerprint scheme"),
        "a liveness check made a scheme choice: {}",
        liveness["optimize"]
    );
    assert_eq!(choices[0]["setting"], "edge targets", "{choices:?}");
    assert_eq!(choices[0]["choice"], "at once", "{choices:?}");
    assert_eq!(choices[0]["decided_by"], "default", "{choices:?}");
    assert_eq!(choices[1]["setting"], "direct I/O", "{choices:?}");
    assert_eq!(choices[1]["choice"], "off", "{choices:?}");
    assert_eq!(choices[1]["decided_by"], "default", "{choices:?}");
    let mut graph_flags = flags.to_vec();
    graph_flags.push("--graph");
    let (_, graph) = run_with("tests/fixtures/level_disk/midlevel.tal", &graph_flags, &[]);
    assert_eq!(
        graph["optimize"][0]["choice"], "parts",
        "{}",
        graph["optimize"]
    );
    assert_eq!(graph["optimize"][0]["decided_by"], "default");
    assert_eq!(graph["optimize"][1]["setting"], "edge targets");
    assert_eq!(graph["optimize"][1]["choice"], "at once");
    assert_eq!(graph["optimize"][1]["decided_by"], "default");
}
