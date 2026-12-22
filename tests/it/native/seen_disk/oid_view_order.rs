use super::*;

const UNSAFE: &str = "tests/fixtures/view_seen_disk/unsafe_pair.tal";
const LASSO_MODELS: [&str; 4] = [
    "tests/fixtures/live_cov/view_live.tal",
    "tests/fixtures/seen_disk/live_view.tal",
    "tests/fixtures/discovery/ring_view.tal",
    "tests/fixtures/discovery/ring_view_fail.tal",
];
const SAFE_UNKNOWN: &str = "tests/fixtures/view_seen_disk/safe_unknown.tal";
const SWITCH: [&str; 2] = ["--disable-opt", "edge-ids-at-once"];
const WORKERS: [&str; 3] = ["1", "4", "8"];
const SMALL_MOVE: [(&str, &str); 2] = [
    ("TALIA_TEST_SPILL_AT_STATES", "10"),
    ("TALIA_TEST_SEEN_AT_STATES", "20"),
];
const MOVE: [(&str, &str); 4] = [
    ("--recent-states", "5"),
    ("TALIA_TEST_SPILL_AT_STATES", "60"),
    ("TALIA_TEST_LEVEL_CHUNK", "7"),
    ("TALIA_TEST_SEEN_AT_STATES", "100"),
];

fn moves(model: &str) -> &'static [(&'static str, &'static str)] {
    if model == UNSAFE || model == SAFE_UNKNOWN {
        &MOVE
    } else {
        &SMALL_MOVE
    }
}

fn edge_targets(run: &Run) -> Vec<String> {
    run.events("search_route")
        .iter()
        .filter_map(|event| event["edge_targets"].as_str().map(str::to_string))
        .collect()
}

fn order(run: &Run) -> Vec<(u64, u64)> {
    run.events("view_probe_order")
        .iter()
        .map(|event| {
            (
                event["delivered"].as_u64().unwrap(),
                event["inversions"].as_u64().unwrap(),
            )
        })
        .collect()
}

fn args(workers: &str, switch: bool) -> Vec<&str> {
    let mut args = vec!["--workers", workers];
    if switch {
        args.extend(SWITCH);
    }
    args
}

fn ended(run: Run, what: &str) -> Run {
    for job in run.report["jobs"].as_array().unwrap() {
        assert!(
            job["actual"] != "NotChecked",
            "{what}: a job was not checked: {job}"
        );
    }
    run
}

#[test]
fn the_probe_reads_the_edges_in_source_order_on_the_at_once_route() {
    for model in [UNSAFE, SAFE_UNKNOWN].into_iter().chain(LASSO_MODELS) {
        for workers in WORKERS {
            for (mode, settings) in [("memory", &[][..]), ("move", moves(model))] {
                let what = format!("{model}, {workers} workers, {mode}");
                let found = ended(run(model, &args(workers, false), settings), &what);
                let targets = edge_targets(&found);
                assert!(
                    !targets.is_empty() && targets.iter().all(|route| route == "at once"),
                    "{what}: the route is not at once: {targets:?}"
                );
                if mode == "move" {
                    assert!(!found.events("seen_move").is_empty(), "{what}: no move");
                }
                let orders = order(&found);
                assert!(!orders.is_empty(), "{what}: the probe did not run");
                for (delivered, inversions) in orders {
                    assert!(delivered > 0, "{what}: the probe read no edge");
                    assert_eq!(inversions, 0, "{what}: the probe read edges out of order");
                }
                let sorted = ended(
                    run(model, &args(workers, true), settings),
                    &format!("{what}, switch"),
                );
                let targets = edge_targets(&sorted);
                assert!(
                    targets.iter().all(|route| route == "sorted"),
                    "{what}: the switch did not give the sorted protocol: {targets:?}"
                );
                for (_, inversions) in order(&sorted) {
                    assert_eq!(inversions, 0, "{what}, switch");
                }
            }
        }
    }
}

#[test]
fn the_witness_is_the_same_as_under_the_switch() {
    for (model, traces) in [(UNSAFE, true), (SAFE_UNKNOWN, false)] {
        let mut witnesses = Vec::new();
        for workers in WORKERS {
            for (mode, settings) in [("memory", &[][..]), ("move", moves(model))] {
                let what = format!("{model}, {workers} workers, {mode}");
                let on = ended(run(model, &args(workers, false), settings), &what);
                let off = ended(run(model, &args(workers, true), settings), &what);
                assert_eq!(
                    results(&on, traces),
                    results(&off, traces),
                    "{what}: the report differs from the switch"
                );
                witnesses.push((what, on.report["jobs"].clone()));
            }
        }
        let views = |jobs: &Value| -> Vec<Value> {
            jobs.as_array()
                .unwrap()
                .iter()
                .map(|job| job["view"].clone())
                .collect()
        };
        let first = views(&witnesses[0].1);
        assert!(
            first.iter().any(|view| !view.is_null()),
            "{model}: no view report"
        );
        for (what, jobs) in &witnesses {
            assert_eq!(&views(jobs), &first, "{what}: another witness");
        }
    }
}

#[test]
fn view_lassos_replay_in_full_on_the_at_once_route() {
    let mut lassos = 0;
    for model in LASSO_MODELS {
        for workers in WORKERS {
            for (mode, settings) in [("memory", &[][..]), ("move", moves(model))] {
                let what = format!("{model}, {workers} workers, {mode}");
                let on = ended(run(model, &args(workers, false), settings), &what);
                let off = ended(run(model, &args(workers, true), settings), &what);
                let strip = |run: &Run| {
                    let mut value = results(run, false);
                    for job in value["jobs"].as_array_mut().unwrap() {
                        job.as_object_mut().unwrap().remove("replay");
                    }
                    value
                };
                assert_eq!(strip(&on), strip(&off), "{what}: verdicts or counts differ");
                for job in on.report["jobs"].as_array().unwrap() {
                    if job["actual"] != "Counterexample" || job["kind"] == "invariant" {
                        continue;
                    }
                    let mark = &job["replay"];
                    assert!(mark.get("fault").is_none(), "{what}: {mark}");
                    assert!(mark.get("not_checked").is_none(), "{what}: {mark}");
                    for field in ["checked", "path", "property", "fairness"] {
                        assert_eq!(
                            mark[field], true,
                            "{what}: not a full replay ({field}): {mark}"
                        );
                    }
                    lassos += 1;
                }
            }
        }
    }
    assert!(lassos > 60, "vacuous: {lassos} lassos");
}

const KEPT: &str = "tests/self/view/kept_race_slow.tal";
const KEPT_CHECK: &str = "tests/fixtures/view_keep/kept_race_check.tal";
const KEPT_CONSTRAINT: &str = "tests/fixtures/view_keep/kept_race_constraint.tal";
const UNVERIFIED: [&str; 1] = ["--unverified-view"];

fn kept_state(run: &Run) -> String {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find_map(|job| job["view"]["witness"]["kept"].as_str())
        .expect("the view has a witness")
        .to_string()
}

fn counts(run: &Run) -> (u64, u64) {
    let job = run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["states"].is_u64() && job["property"] != "<structural>")
        .expect("a job with counts");
    (
        job["states"].as_u64().unwrap(),
        job["transitions"].as_u64().unwrap(),
    )
}

fn replaced(run: &Run) -> u64 {
    run.events("view_keep")
        .iter()
        .map(|event| event["replaced"].as_u64().unwrap())
        .sum()
}

fn kept_args<'a>(workers: &'a str, switch: bool, extra: &[&'a str]) -> Vec<&'a str> {
    let mut args = args(workers, switch);
    args.extend_from_slice(extra);
    args
}

#[test]
fn the_view_class_keeps_the_state_of_the_smallest_key_at_every_worker_count() {
    for (model, extra, want) in [
        (KEPT, &[][..], (202, 400)),
        (KEPT_CHECK, &UNVERIFIED[..], (202, 400)),
        (KEPT_CONSTRAINT, &UNVERIFIED[..], (101, 299)),
    ] {
        for workers in ["1", "2", "4", "8"] {
            let what = format!("{model}, {workers} workers");
            let on = ended(run(model, &kept_args(workers, false, extra), &[]), &what);
            let off = ended(run(model, &kept_args(workers, true, extra), &[]), &what);
            let targets = edge_targets(&on);
            assert!(
                !targets.is_empty() && targets.iter().all(|route| route == "at once"),
                "{what}: the route is not at once: {targets:?}"
            );
            assert!(
                edge_targets(&off).iter().all(|route| route == "sorted"),
                "{what}: the switch did not give the sorted protocol"
            );
            assert_eq!(counts(&on), want, "{what}: states and transitions");
            assert_eq!(counts(&off), want, "{what}: states and transitions, switch");
            assert!(
                kept_state(&on).contains("y = 1"),
                "{what}: the kept state is not the smallest key: {}",
                kept_state(&on)
            );
            assert_eq!(kept_state(&on), kept_state(&off), "{what}: the kept state");
            assert_eq!(
                results(&on, false),
                results(&off, false),
                "{what}: the report differs from the switch"
            );
        }
    }
}

#[test]
fn twenty_rounds_at_eight_workers_give_one_answer_and_a_real_race() {
    let mut replaced_in_all = 0;
    for round in 0..20 {
        let what = format!("{KEPT}, round {round}");
        let found = ended(run(KEPT, &args("8", false), &[]), &what);
        assert_eq!(counts(&found), (202, 400), "{what}");
        assert!(
            kept_state(&found).contains("y = 1"),
            "{what}: {}",
            kept_state(&found)
        );
        replaced_in_all += replaced(&found);
    }
    assert!(
        replaced_in_all > 0,
        "no round replaced a kept state: the race did not happen, the test shows nothing"
    );
}

#[test]
fn a_run_without_a_view_keeps_no_view_state() {
    let model = "tests/fixtures/live_cov/cf1s_small.tal";
    for workers in ["1", "4", "8"] {
        let what = format!("{model}, {workers} workers");
        let found = ended(run(model, &args(workers, false), &[]), &what);
        assert_eq!(
            replaced(&found),
            0,
            "{what}: a run with no view replaced a state"
        );
        assert!(
            found.events("view_keep").is_empty(),
            "{what}: a run with no view wrote a view_keep event"
        );
    }
}
