use super::*;

const ROUTES: [&[&str]; 3] = [
    &[],
    &["--disable-opt", "ram-levels"],
    &["--memory-limit", "64", "--eviction-threshold", "0.1"],
];

struct Case {
    model: &'static str,
    stop: &'static [&'static str],
    states: Option<u64>,
    transitions: u64,
    verdicts: &'static [(&'static str, &'static str)],
}

const CASES: [Case; 5] = [
    Case {
        model: "tests/fixtures/seen_disk/stop_first_then_error.tal",
        stop: &["--stop-at-first"],
        states: Some(12),
        transitions: 11,
        verdicts: &[("bad", "Counterexample"), ("err", "NotChecked")],
    },
    Case {
        model: "tests/fixtures/seen_disk/error_then_stop_first.tal",
        stop: &["--stop-at-first"],
        states: None,
        transitions: 11,
        verdicts: &[("bad", "ToolError"), ("err", "ToolError")],
    },
    Case {
        model: "tests/fixtures/seen_disk/stop_first_alone.tal",
        stop: &["--stop-at-first"],
        states: Some(12),
        transitions: 11,
        verdicts: &[("bad", "Counterexample")],
    },
    Case {
        model: "tests/fixtures/seen_disk/max_states_error.tal",
        stop: &["--max-states", "11"],
        states: Some(11),
        transitions: 10,
        verdicts: &[("ok", "NotChecked")],
    },
    Case {
        model: "tests/fixtures/seen_disk/max_states_error.tal",
        stop: &["--max-states", "15"],
        states: None,
        transitions: 13,
        verdicts: &[("ok", "ToolError")],
    },
];

fn check(
    model: &str,
    args: &[&str],
    states: Option<u64>,
    transitions: u64,
    verdicts: &[(&str, &str)],
) {
    let got = run(model, args, &[]);
    let jobs = got.report["jobs"].as_array().unwrap();
    assert_eq!(jobs[0]["transitions"], transitions, "{model} {args:?}");
    assert_eq!(jobs[0]["states"].as_u64(), states, "{model} {args:?}");
    for (property, actual) in verdicts {
        let job = jobs
            .iter()
            .find(|job| job["property"] == *property)
            .unwrap();
        assert_eq!(job["actual"], *actual, "{model} {args:?} {property}");
    }
    if verdicts.iter().all(|(_, actual)| *actual != "ToolError") {
        for job in jobs {
            assert!(
                !job["error"].as_str().unwrap_or("").contains("division"),
                "an error after the stop place is named: {model} {args:?} {job}"
            );
        }
    }
    assert_eq!(got.events("stop_level").len(), 1, "{model} {args:?}");
}

#[test]
fn the_first_stop_place_of_a_level_ends_the_states_and_the_transitions() {
    for case in &CASES {
        for route in ROUTES {
            for workers in ["1", "8"] {
                let mut args = vec!["--deterministic", "--workers", workers];
                args.extend(route);
                args.extend(case.stop);
                check(
                    case.model,
                    &args,
                    case.states,
                    case.transitions,
                    case.verdicts,
                );
            }
        }
    }
}

#[test]
fn a_violation_before_an_error_stops_a_wide_level_on_the_disk_route() {
    for workers in ["1", "8"] {
        check(
            "tests/fixtures/seen_disk/stop_first_then_error_wide.tal",
            &["--deterministic", "--workers", workers, "--stop-at-first"],
            Some(2502),
            2501,
            &[("bad", "Counterexample"), ("err", "NotChecked")],
        );
    }
}

#[test]
fn the_initial_states_are_whole_at_a_stop_first_and_cut_at_a_state_limit() {
    const INITIAL: &str = "tests/fixtures/seen_disk/stop_first_initial.tal";
    for workers in ["1", "8"] {
        let args = ["--deterministic", "--workers", workers, "--stop-at-first"];
        let stopped = run(INITIAL, &args, &[]);
        let jobs = stopped.report["jobs"].as_array().unwrap();
        assert_eq!(jobs[0]["states"], 2000, "{workers}");
        assert_eq!(jobs[0]["transitions"], 0, "{workers}");
        let bad = jobs.iter().find(|job| job["property"] == "bad").unwrap();
        assert_eq!(bad["actual"], "Counterexample", "{workers}");
        let limit = run(
            INITIAL,
            &[&args[..], &["--max-states", "700"]].concat(),
            &[],
        );
        assert_eq!(limit.report["jobs"][0]["states"], 700, "{workers}");
        assert_eq!(limit.report["jobs"][0]["transitions"], 0, "{workers}");
    }
    let plain = run(INITIAL, &["--workers", "1", "--stop-at-first"], &[]);
    assert_eq!(plain.report["jobs"][0]["states"], 2000);
}

#[test]
#[cfg(feature = "test-hooks")]
fn a_source_fetched_before_the_place_is_expanded_on_the_route_with_files() {
    const MODEL: &str = "tests/fixtures/seen_disk/error_wide_action.tal";
    let args = ["--deterministic", "--disable-opt", "ram-levels"];
    let reference = super::error_stops::answer(&run(
        MODEL,
        &[args.as_slice(), &["--workers", "1"]].concat(),
        &[],
    ));
    let held = run(
        MODEL,
        &[args.as_slice(), &["--workers", "4"]].concat(),
        &[("TALIA_TEST_HOLD_SOURCE", "2500")],
    );
    let hold = held.events("test_hold");
    assert_eq!(hold.len(), 1);
    assert_eq!(hold[0]["released_by"], "place", "{}", hold[0]);
    assert_eq!(super::error_stops::answer(&held), reference);
}
