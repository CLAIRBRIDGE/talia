#![allow(unused_imports)]
use super::*;

const SORTED: (&str, &str) = ("--disable-opt", "deterministic-at-once");
const STAGGER: (&str, &str) = ("TALIA_TEST_CLAIM_STAGGER_US", "200");
const MOVE_SPILL: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "60");
const MOVE_SEEN: (&str, &str) = ("TALIA_TEST_SEEN_AT_STATES", "20");
const SAFETY: [&str; 3] = [
    "tests/fixtures/seen_disk/ring.tal",
    "tests/fixtures/observe/spill_revisit.tal",
    "tests/fixtures/discovery/two_rules.tal",
];
const LIVENESS: [&str; 2] = [
    "tests/fixtures/seen_disk/live_edges.tal",
    "tests/fixtures/live_cov/determ_fair.tal",
];
const WIDE: &str = "tests/fixtures/live_cov/cf1s_small.tal";
const MODES: [&str; 2] = ["--deterministic", "--tlc-parity"];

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

fn moved(run: &Run) -> (u64, usize) {
    let events = run.events("renumber");
    let moved = events.iter().filter_map(|e| e["moved"].as_u64()).sum();
    (moved, events.len())
}

fn no_error(run: &Run, name: &str) {
    for job in run.report["jobs"].as_array().unwrap() {
        assert!(job["error"].is_null(), "{name}: {}", job["error"]);
    }
}

fn compare(
    model: &str,
    mode: &str,
    table: &str,
    workers: &str,
    settings: &[(&str, &str)],
) -> (u64, usize) {
    let name = format!("{model} {mode} {table} {workers} {settings:?}");
    let args = [mode, table, "--workers", workers];
    let mut sorted_settings = settings.to_vec();
    sorted_settings.push(SORTED);
    let sorted = run(model, &args, &sorted_settings);
    let mut on_settings = settings.to_vec();
    on_settings.push(STAGGER);
    let on = run(model, &args, &on_settings);
    no_error(&sorted, &name);
    no_error(&on, &name);
    assert_eq!(whole(&on), whole(&sorted), "{name}: the report");
    assert!(
        sorted.events("renumber").is_empty(),
        "{name}: the sorted run renumbered"
    );
    moved(&on)
}

#[test]
fn the_numbering_at_the_join_gives_the_report_of_the_sorted_protocol() {
    for settings in [&[][..], &[MOVE_SPILL, MOVE_SEEN][..]] {
        let mut moved_at_eight = 0;
        for (models, table) in [(&SAFETY[..], "--exact"), (&LIVENESS[..], "--exact")] {
            for model in models {
                for mode in MODES {
                    for workers in ["1", "2", "4", "8"] {
                        let (moved, levels) = compare(model, mode, table, workers, settings);
                        let name = format!("{model} {mode} {workers}");
                        assert!(levels > 0, "{name}: the run did not take the new numbering");
                        if workers == "1" {
                            assert_eq!(moved, 0, "{name}: one worker claims in discovery order");
                        }
                        if workers == "8" {
                            moved_at_eight += moved;
                        }
                    }
                }
            }
        }
        assert!(
            moved_at_eight > 0,
            "{settings:?}: no state changed place at 8 workers"
        );
    }
}

fn wide_loop(mode: &str, rounds: usize) {
    let sorted = run(WIDE, &[mode, "--exact", "--workers", "1"], &[SORTED]);
    no_error(&sorted, mode);
    let reference = whole(&sorted);
    let moving = [
        ("TALIA_TEST_SPILL_AT_STATES", "50000"),
        ("TALIA_TEST_SEEN_AT_STATES", "70000"),
    ];
    for (settings, workers, rounds) in [
        (&[][..], "8", rounds),
        (&[][..], "4", 2),
        (&[moving[0], moving[1]][..], "8", 2),
    ] {
        for round in 0..rounds {
            let name = format!("{mode} workers {workers} round {round} {settings:?}");
            let on = run(WIDE, &[mode, "--exact", "--workers", workers], settings);
            no_error(&on, &name);
            assert!(moved(&on).1 > 0, "{name}: not renumbered");
            assert_eq!(whole(&on), reference, "{name}");
        }
    }
}

#[test]
fn a_wide_model_numbers_like_the_sorted_protocol_in_every_run_deterministic() {
    wide_loop("--deterministic", 20);
}

#[test]
fn a_wide_model_numbers_like_the_sorted_protocol_in_every_run_tlc_parity() {
    wide_loop("--tlc-parity", 10);
}

#[test]
fn a_stop_or_a_budget_is_numbered_at_the_join_and_gives_the_sorted_report() {
    for (mode, extra) in [
        ("--deterministic", ["--stop-at-first", "--exact"]),
        ("--deterministic", ["--max-states", "100000"]),
        ("--tlc-parity", ["--max-states", "100000"]),
    ] {
        let model = SAFETY[0];
        let mut args = vec![mode, "--workers", "4"];
        args.extend_from_slice(&extra);
        if !args.contains(&"--exact") {
            args.push("--exact");
        }
        let sorted = run(model, &args, &[SORTED]);
        let on = run(model, &args, &[]);
        assert!(
            moved(&on).1 > 0,
            "{mode} {extra:?}: it did not number at the join"
        );
        assert_eq!(whole(&on), whole(&sorted), "{mode} {extra:?}");
    }
}
