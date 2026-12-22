use super::error_stops::{ERROR_MODELS, answer};
use super::*;

const STOPS: [(&str, &[&str]); 9] = [
    (
        "tests/fixtures/seen_disk/stop_first_then_error.tal",
        &["--stop-at-first"],
    ),
    (
        "tests/fixtures/seen_disk/error_then_stop_first.tal",
        &["--stop-at-first"],
    ),
    (
        "tests/fixtures/seen_disk/stop_first_alone.tal",
        &["--stop-at-first"],
    ),
    (
        "tests/fixtures/seen_disk/stop_first_initial.tal",
        &["--stop-at-first"],
    ),
    (
        "tests/fixtures/seen_disk/max_states_error.tal",
        &["--max-states", "11"],
    ),
    (
        "tests/fixtures/seen_disk/max_states_error.tal",
        &["--max-states", "15"],
    ),
    ("tests/fixtures/seen_disk/error_violations_narrow.tal", &[]),
    ("tests/fixtures/seen_disk/error_initial_violations.tal", &[]),
    ("tests/fixtures/seen_disk/error_wide_check.tal", &[]),
];
const ROLLBACK: [(&str, &[(&str, &str)]); 2] = [
    (
        "tests/fixtures/batch-publication/tail-arena-rollback.tal",
        &[("first", "Counterexample"), ("finishes", "ToolError")],
    ),
    (
        "tests/fixtures/batch-publication/temporal-rollback.tal",
        &[("unchanged", "Counterexample")],
    ),
];
const ORDERED: [&str; 2] = ["--disable-opt", "seen-disk"];

fn deterministic<'a>(workers: &'a str, extra: &[&'a str], ordered: bool) -> Vec<&'a str> {
    let mut args = vec!["--deterministic", "--workers", workers];
    args.extend(extra);
    if ordered {
        args.extend(ORDERED);
    }
    args
}

#[test]
fn the_ordered_route_gives_the_default_output_at_every_error_and_stop() {
    let cases = ERROR_MODELS
        .iter()
        .map(|model| (*model, &[][..]))
        .chain(STOPS);
    for (model, extra) in cases {
        let reference = answer(&run(model, &deterministic("1", extra, false), &[]));
        for workers in ["1", "2", "4", "8"] {
            let got = answer(&run(model, &deterministic(workers, extra, true), &[]));
            assert_eq!(got, reference, "{model} {extra:?} at {workers} workers");
        }
    }
}

#[test]
fn the_work_before_an_expansion_error_is_kept_on_both_routes() {
    for (model, verdicts) in ROLLBACK {
        for ordered in [false, true] {
            for (workers, flag) in [
                ("1", None),
                ("1", Some("--deterministic")),
                ("8", Some("--deterministic")),
            ] {
                let mut args = vec!["--workers", workers];
                args.extend(flag);
                if ordered {
                    args.extend(ORDERED);
                }
                let got = run(model, &args, &[]);
                let jobs = got.report["jobs"].as_array().unwrap();
                for (property, actual) in verdicts {
                    let job = jobs
                        .iter()
                        .find(|job| job["property"] == *property)
                        .unwrap();
                    assert_eq!(job["actual"], *actual, "{model} {args:?}: {job}");
                }
            }
        }
    }
}

const ALWAYS_THEN_DEADLOCK: &str = "tests/fixtures/seen_disk/always_then_deadlock.tal";

fn jobs(run: &Run) -> Value {
    let jobs = run.report["jobs"].as_array().unwrap();
    Value::Array(
        jobs.iter()
            .map(|job| {
                serde_json::json!([
                    job["property"],
                    job["actual"],
                    job["states"],
                    job["transitions"]
                ])
            })
            .collect(),
    )
}

#[test]
fn a_failed_temporal_always_does_not_cut_a_stop_at_first_run() {
    let reference = run(
        ALWAYS_THEN_DEADLOCK,
        &["--stop-at-first", "--workers", "1"],
        &[],
    );
    assert_eq!(
        jobs(&reference),
        serde_json::json!([
            ["<structural>", "Deadlock", 2197, 6084],
            ["small", "NotChecked", 2197, 6084]
        ])
    );
    let reference = answer(&run(
        ALWAYS_THEN_DEADLOCK,
        &["--deterministic", "--stop-at-first", "--workers", "1"],
        &[],
    ));
    for switch in [None, Some("seen-disk"), Some("edge-ids-at-once")] {
        for workers in ["1", "2", "4", "8"] {
            for index in 0..super::error_stops::RUNS_PER_WORKER_COUNT {
                let mut args = vec!["--deterministic", "--stop-at-first", "--workers", workers];
                if let Some(switch) = switch {
                    args.extend(["--disable-opt", switch]);
                }
                let got = run(ALWAYS_THEN_DEADLOCK, &args, &[]);
                assert_eq!(answer(&got), reference, "{switch:?} {workers} run {index}");
            }
        }
    }
}

#[cfg(feature = "test-hooks")]
#[test]
fn ordered_route_keeps_pending_error_when_publication_times_out() {
    let model = "tests/fixtures/seen_disk/max_states_error.tal";
    let settings = [
        ("TALIA_TEST_RESOURCE_STOP_KIND", "timeout"),
        ("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", "10"),
    ];
    let parity = run(
        model,
        &[
            "--tlc-parity",
            "--workers",
            "1",
            "--disable-opt",
            "seen-disk",
        ],
        &settings,
    );
    assert!(
        !parity.events("ordered_resource_stop").is_empty(),
        "expected deterministic publication timeout hook to fire"
    );
    for job in parity.report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "ToolError", "{job}");
        assert!(
            job["error"]
                .as_str()
                .is_some_and(|message| message.contains("division")),
            "{job}"
        );
    }

    let non_parity = run(
        model,
        &[
            "--deterministic",
            "--workers",
            "1",
            "--disable-opt",
            "seen-disk",
        ],
        &settings,
    );
    assert!(
        !non_parity.events("ordered_resource_stop").is_empty(),
        "expected deterministic publication timeout hook to fire"
    );
    for job in non_parity.report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "Timeout", "{job}");
    }
}
