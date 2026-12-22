use super::*;

const CHECK_ERROR: &str = "tests/fixtures/batch-publication/expansion-runtime-error.tal";
const ACTION_ERROR: &str = "tests/fixtures/seen_disk/error_in_action.tal";
const ARGS: [&str; 5] = [
    "--deterministic",
    "--workers",
    "4",
    "--engine-log-counters",
    "--exact",
];

fn one<'a>(run: &'a Run, name: &str) -> &'a Value {
    let events = run.events(name);
    assert_eq!(events.len(), 1, "{name}: {events:?}");
    events[0]
}

fn workers_add_up(run: &Run) {
    for stop in run.events("worker_stop") {
        assert!(
            stop["finished"].as_u64() <= stop["fetched"].as_u64(),
            "{stop}"
        );
    }
    let level = one(run, "stop_level")["level"].clone();
    let fetched: u64 = run
        .events("worker_stop")
        .iter()
        .filter(|stop| stop["level"] == level)
        .map(|stop| stop["fetched"].as_u64().unwrap())
        .sum();
    let frontier = run
        .events("level")
        .into_iter()
        .find(|event| event["level"] == level)
        .unwrap()["frontier"]
        .as_u64()
        .unwrap();
    assert!(
        fetched <= frontier,
        "{fetched} sources fetched of {frontier}"
    );
    let cut = one(run, "stop_level");
    assert_eq!(
        cut["kept"].as_u64().unwrap() + cut["dropped"].as_u64().unwrap(),
        cut["states"].as_u64().unwrap(),
        "{cut}"
    );
    assert_eq!(
        cut["transitions"], run.report["jobs"][0]["transitions"],
        "{cut}"
    );
}

#[test]
fn error_stop_events_name_the_error_the_stop_flag_and_the_cut() {
    let check = run(CHECK_ERROR, &ARGS, &[]);
    let error = run_error_of(&check);
    assert_eq!(error["kind"], "invariant check", "{error}");
    assert_eq!(error["place"]["source"], 4, "{error}");
    let stop = one(&check, "stop_flag");
    assert_eq!(stop["by"], "error place", "{stop}");
    assert_eq!(stop["place"], error["place"], "{stop}");
    assert!(!check.events("worker_stop").is_empty());
    workers_add_up(&check);
    let counts = one(&check, "stop_counts");
    assert!(counts["errors_check"].as_u64().unwrap() >= 1, "{counts}");

    let action = run(ACTION_ERROR, &ARGS, &[]);
    let error = run_error_of(&action);
    assert_eq!(error["kind"], "expansion", "{error}");
    assert_eq!(error["place"]["source"], 20, "{error}");
    let cut = one(&action, "stop_level");
    assert_eq!(cut["cut"]["by"], "error", "{cut}");
    assert_eq!(cut["cut"]["source"], 20, "{cut}");
    workers_add_up(&action);
    assert!(
        one(&action, "stop_counts")["errors_expansion"]
            .as_u64()
            .unwrap()
            >= 1
    );

    let sorted = run(
        CHECK_ERROR,
        &[ARGS[0], "--workers", "1", "--disable-opt", "ram-levels"],
        &[],
    );
    let error = run_error_of(&sorted);
    assert_eq!(error["kind"], "invariant check at publication", "{error}");
    assert_eq!(error["place"]["source"], 4, "{error}");
    let ordered = run(
        CHECK_ERROR,
        &[ARGS[0], "--workers", "1", "--disable-opt", "seen-disk"],
        &[],
    );
    let error = run_error_of(&ordered);
    assert_eq!(error["kind"], "invariant check", "{error}");
    assert!(error["place"]["state"].is_u64(), "{error}");

    let default_mode = run(
        CHECK_ERROR,
        &["--workers", "4", "--engine-log-counters"],
        &[],
    );
    for name in [
        "run_error",
        "stop_flag",
        "worker_stop",
        "stop_level",
        "stop_counts",
    ] {
        assert!(
            default_mode.events(name).is_empty(),
            "{name} without --deterministic"
        );
    }
}

fn run_error_of(run: &Run) -> &Value {
    let errors = run.events("run_error");
    let kept: Vec<_> = errors
        .iter()
        .filter(|error| error["kept"] == true)
        .collect();
    assert_eq!(kept.len(), 1, "{errors:?}");
    kept[0]
}

pub(super) const ERROR_MODELS: [&str; 9] = [
    "tests/fixtures/batch-publication/expansion-runtime-error.tal",
    "tests/fixtures/batch-publication/runtime-error.tal",
    "tests/fixtures/batch-publication/step-runtime-error.tal",
    "tests/fixtures/batch-publication/publication-runtime-error.tal",
    "tests/fixtures/batch-publication/tail-runtime-error.tal",
    "tests/fixtures/seen_disk/error_one_check.tal",
    "tests/fixtures/seen_disk/error_two_checks.tal",
    "tests/fixtures/seen_disk/error_in_action.tal",
    "tests/fixtures/seen_disk/error_symmetric.tal",
];
pub(super) const RUNS_PER_WORKER_COUNT: usize = 25;
const SWITCHES: [&str; 5] = [
    "batch-publication",
    "check-skip",
    "deterministic-at-once",
    "ram-levels",
    "seen-disk",
];

pub(super) fn output(run: &Run) -> Value {
    fn strip(value: &Value) -> Value {
        match value {
            Value::Object(map) => Value::Object(
                map.iter()
                    .filter(|(key, _)| {
                        *key != "optimize"
                            && !["ms", "elapsed", "seconds"]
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
    serde_json::json!({"code": run.code, "report": strip(&run.report)})
}

pub(super) fn answer(run: &Run) -> Value {
    let mut answer = output(run);
    if let Some(warnings) = answer["report"]["warnings"].as_array_mut() {
        warnings.retain(|warning| warning["kind"] != "fingerprint_collision");
    }
    answer
}

fn one_worker(model: &str) -> Value {
    output(&run(model, &["--deterministic", "--workers", "1"], &[]))
}

#[test]
fn a_run_time_error_gives_the_one_worker_output_at_every_worker_count() {
    for model in ERROR_MODELS {
        let reference = one_worker(model);
        for workers in ["1", "2", "4", "8"] {
            for index in 0..RUNS_PER_WORKER_COUNT {
                let got = output(&run(model, &["--deterministic", "--workers", workers], &[]));
                assert_eq!(got, reference, "{model} at {workers} workers, run {index}");
            }
        }
    }
}

#[test]
fn each_switch_gives_the_default_output_at_a_run_time_error() {
    for model in [CHECK_ERROR, "tests/fixtures/seen_disk/error_two_checks.tal"] {
        let reference = answer(&run(model, &["--deterministic", "--workers", "1"], &[]));
        for switch in SWITCHES {
            for workers in ["1", "8"] {
                let args = [
                    "--deterministic",
                    "--workers",
                    workers,
                    "--disable-opt",
                    switch,
                ];
                assert_eq!(
                    answer(&run(model, &args, &[])),
                    reference,
                    "{model} {switch} {workers}"
                );
            }
        }
    }
}

#[test]
#[cfg(feature = "test-hooks")]
fn a_source_before_the_error_is_finished_while_it_waits() {
    let reference = one_worker(CHECK_ERROR);
    let held = run(
        CHECK_ERROR,
        &["--deterministic", "--workers", "4"],
        &[("TALIA_TEST_HOLD_SOURCE", "0")],
    );
    assert_eq!(released_by(&held), "place");
    let first_source = held.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "first_source")
        .unwrap();
    assert_eq!(first_source["actual"], "Counterexample", "{first_source}");
    assert_eq!(output(&held), reference);
}

#[test]
#[cfg(feature = "test-hooks")]
fn a_check_error_has_the_place_of_the_smallest_source_that_reaches_the_state() {
    const SHARED: &str = "tests/fixtures/seen_disk/error_shared_state.tal";
    let reference = one_worker(SHARED);
    let held = run(
        SHARED,
        &["--deterministic", "--workers", "4", "--engine-log-counters"],
        &[("TALIA_TEST_HOLD_SOURCE", "1")],
    );
    assert_eq!(released_by(&held), "place");
    let moved = one(&held, "error_place_winner");
    assert_eq!(moved["claimed"]["source"], 6, "{moved}");
    assert_eq!(moved["winner"]["source"], 1, "{moved}");
    let cut = one(&held, "stop_level");
    assert_eq!(cut["cut"]["source"], 1, "{cut}");
    assert_eq!(held.report["jobs"][0]["transitions"], 3);
    assert_eq!(output(&held), reference);
}

const DISK: [&str; 4] = ["--memory-limit", "64", "--eviction-threshold", "0.1"];
const BY_DEFINITION: [(&str, bool, u64); 7] = [
    (
        "tests/fixtures/seen_disk/error_wide_action.tal",
        false,
        7501,
    ),
    ("tests/fixtures/seen_disk/error_wide_check.tal", false, 7502),
    (
        "tests/fixtures/seen_disk/error_wide_shared.tal",
        false,
        5003,
    ),
    ("tests/fixtures/seen_disk/error_initial_two.tal", false, 0),
    ("tests/fixtures/seen_disk/error_one_check.tal", true, 21),
    ("tests/fixtures/seen_disk/error_shared_state.tal", true, 3),
    ("tests/fixtures/seen_disk/error_in_action.tal", true, 20),
];

fn args_of(workers: &str, disk: bool) -> Vec<&str> {
    let mut args = vec!["--deterministic", "--workers", workers];
    if disk {
        args.extend(DISK);
    }
    args
}

#[test]
fn the_counts_at_a_run_time_error_follow_the_definition() {
    for (model, disk, transitions) in BY_DEFINITION {
        for workers in ["1", "8"] {
            let got = run(model, &args_of(workers, disk), &[]);
            assert_eq!(
                got.report["jobs"][0]["transitions"], transitions,
                "{model} disk {disk} at {workers} workers"
            );
            assert_eq!(got.events("stop_level").len(), 1, "{model} disk {disk}");
            assert_eq!(got.events("stop_flag").len(), 1, "{model} disk {disk}");
        }
    }
    let initial = run(BY_DEFINITION[3].0, &args_of("8", false), &[]);
    let error = run_error_of(&initial);
    assert_eq!(error["kind"], "initial check", "{error}");
    assert!(
        error["error"].as_str().unwrap().contains("division"),
        "{error}"
    );
}

#[test]
fn a_wide_level_and_a_small_memory_limit_give_the_one_worker_output() {
    for (model, disk, _) in BY_DEFINITION {
        let reference = output(&run(model, &args_of("1", disk), &[]));
        for workers in ["2", "4", "8"] {
            for index in 0..8 {
                let got = output(&run(model, &args_of(workers, disk), &[]));
                assert_eq!(
                    got, reference,
                    "{model} disk {disk} at {workers} workers, run {index}"
                );
            }
        }
    }
}

#[test]
#[cfg(feature = "test-hooks")]
fn sources_after_the_place_are_not_counted_on_the_disk_route() {
    let model = BY_DEFINITION[0].0;
    let held = run(
        model,
        &args_of("4", false),
        &[("TALIA_TEST_HOLD_SOURCE", "2501")],
    );
    assert_eq!(released_by(&held), "time");
    let rows = held
        .events("level")
        .into_iter()
        .find(|event| event["level"] == 1)
        .unwrap()["cut_tally_rows"]
        .as_u64()
        .unwrap();
    assert!(
        rows > 2501,
        "no source after the place was expanded: {rows} rows"
    );
    assert_eq!(held.report["jobs"][0]["transitions"], 7501);
    assert_eq!(output(&held), one_worker(model));
}

#[test]
#[cfg(feature = "test-hooks")]
fn a_source_before_the_place_is_finished_on_the_sorted_route() {
    let model = ACTION_ERROR;
    let args = [
        "--deterministic",
        "--workers",
        "4",
        "--disable-opt",
        "ram-levels",
    ];
    let held = run(model, &args, &[("TALIA_TEST_HOLD_SOURCE", "19")]);
    assert_eq!(released_by(&held), "place");
    assert_eq!(output(&held), one_worker(model));
}

#[test]
#[cfg(feature = "test-hooks")]
fn the_first_initial_error_wins_when_a_later_chunk_fails_first() {
    let model = BY_DEFINITION[3].0;
    let held = run(
        model,
        &args_of("8", false),
        &[("TALIA_TEST_HOLD_INIT_CHUNK", "1")],
    );
    assert_eq!(released_by(&held), "place");
    assert!(
        run_error_of(&held)["error"]
            .as_str()
            .unwrap()
            .contains("division")
    );
    assert_eq!(output(&held), one_worker(model));
}

#[test]
fn the_cli_page_says_a_run_time_error_can_take_as_long_as_one_worker() {
    let page = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/docs/reference/cli.md"
    ))
    .unwrap();
    let row = page
        .lines()
        .find(|line| line.starts_with("| `--deterministic` |"))
        .unwrap();
    assert!(
        row.contains(
            "After a run-time error the run finishes the work before the error's place in discovery order \
             and counts nothing after it, so it can take as long as one worker would."
        ),
        "{row}"
    );
}

fn released_by(run: &Run) -> String {
    one(run, "test_hold")["released_by"]
        .as_str()
        .unwrap()
        .to_string()
}

#[test]
fn a_violation_before_the_place_stays_and_one_after_it_is_absent() {
    const NARROW: &str = "tests/fixtures/seen_disk/error_violations_narrow.tal";
    const WIDE: &str = "tests/fixtures/seen_disk/error_violations_wide.tal";
    const INITIAL: &str = "tests/fixtures/seen_disk/error_initial_violations.tal";
    let sorted = ["--disable-opt", "ram-levels"];
    for (model, extra) in [
        (NARROW, &[][..]),
        (NARROW, &sorted[..]),
        (NARROW, &DISK[..]),
        (WIDE, &[][..]),
        (INITIAL, &[][..]),
    ] {
        let mut reference = None;
        for workers in ["1", "8"] {
            let mut args = vec!["--deterministic", "--workers", workers];
            args.extend(extra);
            let got = run(model, &args, &[]);
            let actual = |name: &str| {
                got.report["jobs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|job| job["property"] == name)
                    .unwrap()["actual"]
                    .clone()
            };
            assert_eq!(
                actual("early"),
                "Counterexample",
                "{model} {extra:?} {workers}"
            );
            assert_eq!(actual("late"), "ToolError", "{model} {extra:?} {workers}");
            let out = output(&got);
            assert_eq!(
                reference.get_or_insert(out.clone()),
                &out,
                "{model} {extra:?}"
            );
        }
    }
}
