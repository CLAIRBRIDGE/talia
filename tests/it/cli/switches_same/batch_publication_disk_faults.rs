use super::{checked, checked_stderr, event};
use serde_json::Value;

const HEAP: &str = "tests/fixtures/batch-publication/heap-sources.tal";
const NOTE: &str = "the read of waiting states from the state file failed after the stop: \
                    native frontier read failed: states ";
const FAULTS: [&str; 3] = ["error", "short", "offset"];

fn faulty(kind: &'static str, at: &'static str) -> [(&'static str, &'static str); 3] {
    [
        ("TALIA_TEST_SPILL_AT_STATES", "8"),
        ("TALIA_TEST_FRONTIER_READ_FAULT", kind),
        ("TALIA_TEST_FRONTIER_READ_FAULT_AT", at),
    ]
}

fn jobs(report: &Value) -> &Vec<Value> {
    report["report"]["jobs"].as_array().unwrap()
}

fn job<'a>(report: &'a Value, name: &str) -> &'a Value {
    jobs(report)
        .iter()
        .find(|job| job["property"] == name)
        .unwrap()
}

#[test]
fn ordered_frontier_disk_read_faults_are_engine_errors() {
    for kind in FAULTS {
        for at in ["1", "3"] {
            for workers in ["1", "4"] {
                let case = format!("{kind} {at} {workers}");
                let (report, events, stderr) =
                    checked_stderr(HEAP, workers, "1", false, &[], &faulty(kind, at));
                assert!(
                    jobs(&report).iter().all(|job| job["actual"] != "Holds"),
                    "{case}: {report}"
                );
                assert_eq!(event(&events, "ordered_frontier_disk_failed").count(), 1);
                assert_ne!(report["exit"], 0, "{case}");
                let finishes = job(&report, "finishes");
                assert_eq!(finishes["actual"], "ToolError", "{case}: {finishes}");
                assert!(
                    finishes["error"]
                        .as_str()
                        .is_some_and(|error| error.contains("native frontier read failed")),
                    "{case}: {finishes}"
                );
                assert!(!stderr.contains(NOTE), "{case}: {stderr}");
                assert!(!report.to_string().contains(NOTE), "{case}");
                assert_eq!(event(&events, "ordered_level_rollback").count(), 0);
            }
        }
    }
}

#[test]
fn ordered_frontier_disk_read_fault_keeps_a_recorded_always_as_its_invariant() {
    let model = "tests/fixtures/batch-publication/always-stop.tal";
    for kind in FAULTS {
        for workers in ["1", "4"] {
            for at in ["6", "2"] {
                let case = format!("{kind} {workers} {at}");
                let (report, events) = checked(model, workers, "1", false, &[], &faulty(kind, at));
                assert_eq!(event(&events, "ordered_frontier_disk_failed").count(), 1);
                let (safety, temporal) = (job(&report, "small_i"), job(&report, "small_t"));
                assert_eq!(temporal["actual"], "Counterexample", "{case}: {temporal}");
                {
                    for field in [
                        "actual",
                        "matched",
                        "trace",
                        "error",
                        "reason",
                        "states",
                        "transitions",
                        "replay",
                    ] {
                        assert_eq!(temporal[field], safety[field], "{case} {field}");
                    }
                }
            }
        }
    }
}

#[test]
fn a_read_fault_is_named_and_fails_the_run_whatever_the_jobs_found() {
    for order in ["before", "middle", "after"] {
        let model = format!("tests/fixtures/batch-publication/read-fault-{order}.tal");
        for at in ["1", "2", "3"] {
            for workers in ["1", "4"] {
                let case = format!("{order} {at} {workers}");
                let (report, events, stderr) =
                    checked_stderr(&model, workers, "1", false, &[], &faulty("error", at));
                assert_eq!(
                    event(&events, "ordered_frontier_disk_failed").count(),
                    1,
                    "{case}"
                );
                assert_ne!(report["exit"], 0, "{case}");
                assert!(
                    (report.to_string() + &stderr).contains("native frontier read failed"),
                    "{case}: {report}"
                );
                assert!(
                    jobs(&report)
                        .iter()
                        .all(|job| job["actual"] != "Holds" || job["property"] == "<structural>"),
                    "{case}"
                );
            }
        }
    }
}

#[test]
fn a_read_fault_never_follows_a_run_time_error() {
    let model = "tests/fixtures/batch-publication/expansion-runtime-error.tal";
    for at in ["1", "2", "3", "5"] {
        let (report, events) = checked(model, "4", "1", false, &[], &faulty("error", at));
        assert_ne!(report["exit"], 0, "{at}");
        let faults = event(&events, "ordered_frontier_disk_failed").count();
        let named = report.to_string();
        if faults == 1 {
            assert!(named.contains("native frontier read failed"), "{at}");
        } else {
            assert!(
                named.contains("division requires a positive divisor"),
                "{at}"
            );
        }
    }
}
