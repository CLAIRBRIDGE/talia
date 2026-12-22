use super::*;

const MODEL: &str = "tests/fixtures/level_disk/midlevel.tal";
const MOVE: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "9");

fn normalized(value: &Value) -> Value {
    match value {
        Value::Object(map) => Value::Object(
            map.iter()
                .filter(|(key, _)| key.as_str() != "elapsed_ms")
                .map(|(key, value)| (key.clone(), normalized(value)))
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(normalized).collect()),
        other => other.clone(),
    }
}

fn assert_replays(run: &Run) {
    for job in run.report["jobs"].as_array().unwrap() {
        if job["actual"] == "Counterexample" {
            assert!(!job["trace"].is_null(), "{job}");
            assert_eq!(job["replay"]["checked"], true, "{job}");
        }
    }
}

fn assert_midlevel(run: &Run) {
    assert_eq!(run.moves.len(), 1, "{:?}", run.moves);
    let moved = &run.moves[0];
    assert!(moved["expanded"].as_u64().unwrap() > 0, "{moved}");
    assert!(moved["remaining"].as_u64().unwrap() > 0, "{moved}");
    assert!(moved["next"].as_u64().unwrap() > 0, "{moved}");
}

fn cases(workers: &str, whole_report: bool) {
    let stops: [&[&str]; 4] = [
        &["--property", "bounded"],
        &["--property", "before_end"],
        &["--property", "before_end", "--stop-at-first"],
        &["--property", "bounded", "--max-states", "17"],
    ];
    for mode in [&["--exact"][..], &["--fingerprint"][..]] {
        for stop in stops {
            let mut args = vec!["--workers", workers];
            args.extend(mode);
            args.extend(stop);
            let ram = run(MODEL, &args, &[]);
            let disk = run(MODEL, &args, &[MOVE, ("TALIA_TEST_LEVEL_CHUNK", "2")]);
            assert!(ram.moves.is_empty() && ram.disk_levels.is_empty());
            assert_midlevel(&disk);
            assert_eq!(disk.code, ram.code, "{args:?}");
            if whole_report {
                assert_eq!(
                    normalized(&disk.report),
                    normalized(&ram.report),
                    "{args:?}"
                );
            } else {
                let jobs = |run: &Run| {
                    run.report["jobs"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|job| {
                            serde_json::json!({
                                "property": job["property"],
                                "actual": job["actual"],
                                "states": job["states"],
                                "transitions": job["transitions"],
                            })
                        })
                        .collect::<Vec<_>>()
                };
                assert_eq!(jobs(&disk), jobs(&ram), "{args:?}");
            }
            if stop.contains(&"--max-states") {
                assert!(
                    disk.report["jobs"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .any(|job| job["incomplete"]["budget"] == "max_states"),
                    "{}",
                    disk.report
                );
            } else if stop.contains(&"before_end") {
                assert!(
                    actuals(&disk)
                        .iter()
                        .any(|actual| actual == "Counterexample")
                );
            } else {
                assert!(actuals(&disk).iter().all(|actual| actual == "Holds"));
            }
            assert_replays(&ram);
            assert_replays(&disk);
        }
    }
}

#[test]
fn midlevel_one_worker_reports_match_ram() {
    cases("1", true);
}

#[test]
fn midlevel_four_worker_counts_and_replays_match_ram() {
    cases("4", false);
}

#[test]
fn midlevel_first_and_last_join_preserve_reports() {
    for (join, remaining, next) in [("1", 7, 1), ("7", 1, 7)] {
        for mode in [&["--exact"][..], &["--fingerprint"][..]] {
            let mut args = vec!["--workers", "1", "--property", "before_end"];
            args.extend(mode);
            let ram = run(MODEL, &args, &[]);
            let disk = run(
                MODEL,
                &args,
                &[MOVE, ("TALIA_TEST_LEVEL_JOIN", join), CHUNK],
            );
            assert_eq!(disk.moves.len(), 1, "{:?}", disk.moves);
            assert_eq!(disk.moves[0]["remaining"], remaining);
            assert_eq!(disk.moves[0]["next"], next);
            assert_eq!(normalized(&disk.report), normalized(&ram.report));
            assert_replays(&disk);
        }
    }
}

#[test]
fn midlevel_ram_joins_without_a_spill_preserve_reports() {
    let args = ["--workers", "1", "--property", "before_end"];
    let ram = run(MODEL, &args, &[]);
    let joined = run(
        MODEL,
        &args,
        &[
            ("TALIA_TEST_SPILL_AT_STATES", "1000000"),
            ("TALIA_TEST_LEVEL_JOIN", "1"),
        ],
    );
    assert!(joined.moves.is_empty());
    assert_eq!(normalized(&joined.report), normalized(&ram.report));
}

#[test]
fn midlevel_constraint_holes_preserve_reports() {
    for mode in [&["--exact"][..], &["--fingerprint"][..]] {
        let mut args = vec!["--workers", "1", "--property", "corner"];
        args.extend(mode);
        let ram = run(GRID, &args, &[]);
        let disk = run(GRID, &args, &[(SPILL_AT.0, "420"), CHUNK]);
        assert_midlevel(&disk);
        assert_eq!(normalized(&disk.report), normalized(&ram.report));
        assert_replays(&disk);
    }
}

#[cfg(feature = "test-hooks")]
#[path = "midlevel_signals.rs"]
mod signals;

#[path = "midlevel_model.rs"]
mod self_model;

#[cfg(target_os = "linux")]
#[test]
fn midlevel_wide_level_completes_with_small_budget() {
    let model = "tests/fixtures/level_disk/midlevel_wide.tal";
    let args = [
        "--workers",
        "1",
        "--fingerprint",
        "--property",
        "bounded",
        "--disable-opt",
        "direct-io",
        "--timeout",
        "120",
    ];
    let settings = [
        ("TALIA_TEST_SPILL_AT_STATES", "10"),
        ("TALIA_TEST_LEVEL_CHUNK", "1"),
        ("TALIA_TEST_LEVEL_BUDGET", "1"),
    ];
    let mib = 1024 * 1024;
    let list_bytes = 500_000 * std::mem::size_of::<talia::explore::Value<'static>>();
    let budget = (64 * mib + 5 * list_bytes).div_ceil(mib).to_string();
    let limited = |disable_level_disk: bool| {
        let folder = Folder::new();
        let mut limited = command_budget(&folder, model, &args, &settings, &budget);
        if disable_level_disk {
            limited.args(["--disable-opt", "level-disk"]);
        }
        let output = limited.output().unwrap();
        finish(&folder, output, "small memory budget")
    };
    let control = limited(true);
    assert_ne!(control.code, Some(0), "{}", control.report);
    assert!(
        control.report.to_string().contains("memory limit"),
        "the control did not reproduce the memory stop: {}",
        control.report
    );
    let disk = limited(false);
    assert_midlevel(&disk);
    assert_eq!(disk.code, Some(0), "{}", disk.report);
    assert!(actuals(&disk).iter().all(|actual| actual == "Holds"));
    let ram = run(model, &args, &[]);
    assert_eq!(normalized(&disk.report), normalized(&ram.report));
}
