use super::*;

const ORDER: &str = "tests/fixtures/seen_disk/order.tal";
const WIDE_GRID: &str = "tests/fixtures/level_disk/grid_wide.tal";

fn actual_of(run: &Run, property: &str) -> String {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .map(|job| job["actual"].as_str().unwrap_or_default().to_string())
        .unwrap_or_else(|| panic!("no job {property}: {}", run.report))
}

fn job_number(run: &Run, field: &str) -> u64 {
    run.report["jobs"][0][field].as_u64().unwrap()
}

fn level_states(run: &Run) -> Vec<u64> {
    run.events("level")
        .iter()
        .map(|event| event["states"].as_u64().unwrap())
        .collect()
}

fn traces(run: &Run) -> Vec<Value> {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| job["trace"].clone())
        .collect()
}

#[test]
fn a_decided_stop_gives_the_verdicts_and_traces_of_ram() {
    let stop = ["--fingerprint", "--stop-at-first"];
    let ram = run(ORDER, &[&["--workers", "1"][..], &stop].concat(), &[]);
    assert_eq!(
        actual_of(&ram, "late_bad"),
        "Counterexample",
        "{}",
        ram.report
    );
    assert_eq!(actual_of(&ram, "into_bad"), "NotChecked", "{}", ram.report);
    assert_ne!(
        actual_of(&ram, "step_bad"),
        "Counterexample",
        "{}",
        ram.report
    );
    for workers in ["1", "4"] {
        for seen_at in ["11", "25", "41"] {
            let settings = [
                ("TALIA_TEST_SPILL_AT_STATES", "5"),
                ("TALIA_TEST_LEVEL_CHUNK", "3"),
                ("TALIA_TEST_SEEN_AT_STATES", seen_at),
            ];
            let args = [&["--workers", workers][..], &stop].concat();
            let disk = run(ORDER, &args, &settings);
            let name = format!("{workers} workers, move at {seen_at}");
            assert!(!disk.events("seen_move").is_empty(), "{name}");
            assert_eq!(actuals(&disk), actuals(&ram), "{name}");
            if workers == "1" {
                assert_eq!(traces(&disk), traces(&ram), "{name}");
            } else {
                let lengths = |run: &Run| {
                    traces(run)
                        .iter()
                        .map(|trace| trace["steps"].as_array().map(Vec::len))
                        .collect::<Vec<_>>()
                };
                assert_eq!(lengths(&disk), lengths(&ram), "{name}");
            }
            assert!(
                job_number(&disk, "states") >= job_number(&ram, "states"),
                "{name}"
            );
            assert!(job_number(&disk, "transitions") >= job_number(&ram, "transitions"));
            if workers == "1" {
                let (ram_levels, disk_levels) = (level_states(&ram), level_states(&disk));
                let before = ram_levels.len() - 1;
                assert_eq!(disk_levels[..before], ram_levels[..before], "{name}");
            }
        }
    }
    let complete = [
        ("TALIA_TEST_SPILL_AT_STATES", "5"),
        ("TALIA_TEST_LEVEL_CHUNK", "3"),
    ];
    for seen_at in ["11", "45"] {
        let args = ["--workers", "1", "--fingerprint"];
        let ram = run(ORDER, &args, &[]);
        let settings = [
            complete[0],
            complete[1],
            ("TALIA_TEST_SEEN_AT_STATES", seen_at),
        ];
        let disk = run(ORDER, &args, &settings);
        assert_eq!(
            results(&disk, true),
            results(&ram, true),
            "move at {seen_at}"
        );
    }
}

#[test]
fn max_states_in_phase_b_stores_the_limit() {
    let limits = [
        "700", "1234", "1235", "1236", "1237", "1238", "1239", "1240",
    ];
    for workers in ["1", "4"] {
        for limit in limits {
            let args = ["--workers", workers, "--fingerprint", "--max-states", limit];
            let ram = run(REVISIT, &args, &[]);
            let disk = run(REVISIT, &args, &[SPILL_AT, CHUNK, SEEN_AT]);
            let name = format!("{limit} at {workers} workers");
            assert!(!disk.events("seen_move").is_empty(), "{name}");
            let limit: u64 = limit.parse().unwrap();
            assert_eq!(job_number(&ram, "states"), limit, "{name}");
            assert_eq!(
                job_number(&disk, "states"),
                limit,
                "{name}: {}",
                disk.report
            );
            assert_eq!(actuals(&disk), actuals(&ram), "{name}");
        }
    }
}

#[test]
fn a_timeout_inside_a_chunk_or_a_phase_ends_with_timeouts() {
    for phase in ["K", "A", "B", "C", "L"] {
        let stop = format!("{phase}:2500");
        let settings = [
            SPILL_AT,
            CHUNK,
            SEEN_AT,
            ("TALIA_TEST_SEEN_STOP", stop.as_str()),
        ];
        let disk = run(
            WIDE_GRID,
            &["--workers", "2", "--fingerprint", "--timeout", "2"],
            &settings,
        );
        assert!(!disk.events("seen_move").is_empty(), "{phase}");
        assert_eq!(disk.code, Some(1), "{phase}: {}", disk.report);
        assert!(
            actuals(&disk).iter().all(|actual| actual == "Timeout"),
            "{phase}: {}",
            disk.report
        );
    }
}

#[cfg(unix)]
#[test]
fn a_memory_stop_or_an_interrupt_in_the_pass_never_holds() {
    for phase in ["A", "B", "C"] {
        for what in ["memory", "interrupt"] {
            let stop = format!("{phase}:{what}");
            let settings = [
                SPILL_AT,
                CHUNK,
                SEEN_AT,
                ("TALIA_TEST_SEEN_STOP", stop.as_str()),
            ];
            let disk = run(REVISIT, &["--workers", "1", "--fingerprint"], &settings);
            let name = format!("{phase} {what}");
            assert_ne!(disk.code, Some(0), "{name}: {}", disk.report);
            assert!(
                actuals(&disk).iter().all(|actual| actual != "Holds"),
                "{name}: {}",
                disk.report
            );
            if what == "memory" {
                assert!(
                    disk.report.to_string().contains("memory limit"),
                    "{name}: {}",
                    disk.report
                );
            }
        }
    }
}

#[test]
fn records_lost_needs_a_pending_stop() {
    let args = ["--workers", "1", "--fingerprint"];
    let ram = run(RING, &args, &[]);
    let fault = ("TALIA_TEST_SEEN_FAULT", "records-lost");
    let disk = run(RING, &args, &[SPILL_AT, CHUNK, SEEN_AT, fault]);
    assert!(!disk.events("seen_move").is_empty());
    assert_eq!(results(&disk, true), results(&ram, true));
}

#[test]
fn a_level_with_positions_not_expanded_is_never_published() {
    let settings = [
        ("TALIA_TEST_SPILL_AT_STATES", "5"),
        ("TALIA_TEST_LEVEL_CHUNK", "3"),
        ("TALIA_TEST_SEEN_AT_STATES", "11"),
        ("TALIA_TEST_SEEN_FAULT", "records-lost"),
    ];
    let args = ["--workers", "1", "--fingerprint", "--stop-at-first"];
    let disk = run(ORDER, &args, &settings);
    assert!(
        actuals(&disk).iter().all(|actual| actual == "ToolError"),
        "{}",
        disk.report
    );
    assert!(
        disk.report.to_string().contains("positions not expanded"),
        "{}",
        disk.report
    );
}

#[cfg(unix)]
#[test]
fn a_stop_inside_phase_a_ends_the_pass() {
    for what in ["interrupt", "memory"] {
        let stop = format!("P:{what}");
        let settings = [
            SPILL_AT,
            CHUNK,
            SEEN_AT,
            ("TALIA_TEST_SEEN_STOP", stop.as_str()),
        ];
        let disk = run(REVISIT, &["--workers", "2", "--fingerprint"], &settings);
        let stopped = disk.events("confirm_stopped");
        assert_eq!(stopped.len(), 1, "{what}: {stopped:?}");
        assert_eq!(stopped[0]["phase"], "a", "{what}");
        assert!(disk.events("confirm").is_empty(), "{what}");
        assert!(
            actuals(&disk).iter().all(|actual| actual != "Holds"),
            "{what}: {}",
            disk.report
        );
        if what == "interrupt" {
            assert_eq!(disk.code, Some(130), "{}", disk.report);
        }
    }
}

#[cfg(unix)]
#[test]
fn a_stop_inside_the_exact_move_ends_the_search() {
    let settings = [
        SPILL_AT,
        CHUNK,
        SEEN_AT,
        ("TALIA_TEST_SEEN_STOP", "M:interrupt"),
    ];
    let disk = run(REVISIT, &["--workers", "1", "--exact"], &settings);
    assert_eq!(
        disk.events("seen_move_stopped").len(),
        1,
        "{:?}",
        disk.events
    );
    assert!(disk.events("seen_move").is_empty());
    assert!(
        actuals(&disk).iter().all(|actual| actual != "Holds"),
        "{}",
        disk.report
    );
    assert_eq!(disk.code, Some(130), "{}", disk.report);
}

#[cfg(unix)]
#[test]
fn a_stop_at_a_bucket_of_the_exact_move_removes_its_runs() {
    let stop = |at: &'static str| {
        let settings = [SPILL_AT, CHUNK, SEEN_AT, ("TALIA_TEST_SEEN_STOP", at)];
        run(REVISIT, &["--workers", "1", "--exact"], &settings)
    };
    let (disk, keys) = (stop("R2:interrupt"), stop("M:interrupt"));
    let stopped = disk.events("seen_move_stopped");
    assert_eq!(stopped.len(), 1, "{:?}", disk.events);
    assert_eq!(stopped[0]["runs_removed"], 1, "{:?}", stopped[0]);
    assert_eq!(stopped[0]["files_left"], 0, "{:?}", stopped[0]);
    assert!(disk.events("seen_move").is_empty());
    assert_eq!(disk.code, Some(130), "{}", disk.report);
    assert_eq!(results(&disk, true), results(&keys, true));
}
