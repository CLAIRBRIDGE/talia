use super::{checked, event};
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

pub(super) const RESOURCE: &str = "tests/fixtures/batch-publication/resource.tal";
pub(super) const HOLDS: &str = "tests/fixtures/stop-path/holds.tal";
pub(super) const BROKEN: &str = "tests/fixtures/stop-path/broken.tal";
pub(super) const PARITY_DEADLOCK: &str = "tests/fixtures/stop-path/parity_deadlock.tal";
pub(super) const CUT_TIMEOUT: &str = "native exploration timed out. The search was complete. The deadline \
                           passed while its liveness facts were written. Run it again with a \
                           longer timeout.";
pub(super) const CUT_SIGTERM: &str = "native exploration interrupted by SIGTERM. The search was complete. \
                           The stop came while its liveness facts were written.";
pub(super) const POLL: (&str, &str) = ("TALIA_TEST_EDGE_LOG_POLL_RECORDS", "1");
pub(super) const BUFFER: (&str, &str) = ("TALIA_TEST_EDGE_LOG_BUFFER_RECORDS", "4");
pub(super) const FINISH_POLL: (&str, &str) = ("TALIA_TEST_FINISH_POLL_STATES", "1");

struct Cache(PathBuf);

impl Cache {
    fn new() -> Self {
        static ID: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "talia-stop-path-{}-{}",
            std::process::id(),
            ID.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn setting(&self) -> (&str, &str) {
        ("XDG_CACHE_HOME", self.0.to_str().unwrap())
    }

    fn spill_folders(&self) -> Vec<PathBuf> {
        fn walk(path: &Path, found: &mut Vec<PathBuf>) {
            for entry in std::fs::read_dir(path).into_iter().flatten().flatten() {
                if entry.path().is_dir() {
                    if entry
                        .file_name()
                        .to_string_lossy()
                        .starts_with("native-spill-")
                    {
                        found.push(entry.path());
                    }
                    walk(&entry.path(), found);
                }
            }
        }
        let mut found = Vec::new();
        walk(&self.0, &mut found);
        found
    }
}

impl Drop for Cache {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

pub(super) fn stopped(
    model: &str,
    disabled: bool,
    extra: &[&str],
    settings: &[(&str, &str)],
) -> (Value, Vec<Value>, Vec<PathBuf>) {
    let cache = Cache::new();
    let mut settings = settings.to_vec();
    settings.push(cache.setting());
    let (report, events) = checked(model, "4", "1", disabled, extra, &settings);
    (report, events, cache.spill_folders())
}

pub(super) fn job<'a>(report: &'a Value, property: &str) -> &'a Value {
    report["report"]["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no job {property}: {report}"))
}

pub(super) fn same_result(cut: &Value, plain: &Value, name: &str) {
    for field in [
        "actual",
        "matched",
        "trace",
        "error",
        "reason",
        "states",
        "transitions",
    ] {
        assert_eq!(cut[field], plain[field], "{name}: {field}: {cut} / {plain}");
    }
}

pub(super) fn no_holds(report: &Value, name: &str) {
    for job in report["report"]["jobs"].as_array().unwrap() {
        assert_ne!(job["actual"], "Holds", "{name}: {job}");
    }
}

pub(super) fn position(events: &[Value], name: &str) -> Option<usize> {
    events.iter().position(|event| event["event"] == name)
}

pub(super) fn stop_result(report: &Value, kind: &str, name: &str) {
    match kind {
        "interrupt" | "sigterm" => assert_eq!(report["exit"], 130, "{name}"),
        _ => assert_eq!(report["exit"], 1, "{name}"),
    }
    if kind == "sigterm" {
        assert!(
            report
                .to_string()
                .contains("native exploration interrupted by SIGTERM"),
            "{name}: {report}"
        );
    }
}

#[test]
fn a_stop_inside_a_wide_level_ends_no_level() {
    for kind in ["timeout", "interrupt", "sigterm", "memory", "disk"] {
        if matches!(kind, "interrupt" | "sigterm") && !cfg!(unix) {
            continue;
        }
        let settings = [
            ("TALIA_TEST_RESOURCE_STOP_AFTER_BATCH", "2"),
            ("TALIA_TEST_RESOURCE_STOP_KIND", kind),
            POLL,
            BUFFER,
        ];
        let (report, events, left) = stopped(RESOURCE, false, &[], &settings);
        let stop = position(&events, "ordered_resource_stop").expect(kind);
        assert!(
            !events[stop..]
                .iter()
                .any(|event| event["event"] == "edge_level"),
            "{kind}: a level end after the stop"
        );
        assert_eq!(event(&events, "liveness_seal").count(), 0, "{kind}");
        assert_eq!(event(&events, "liveness_finish").count(), 0, "{kind}");
        let early = job(&report, "early");
        assert_eq!(early["actual"], "Counterexample", "{kind}: {early}");
        assert!(!early["trace"].is_null(), "{kind}: {early}");
        no_holds(&report, kind);
        if kind != "disk" {
            stop_result(&report, if kind == "memory" { "" } else { kind }, kind);
        }
        assert_eq!(
            left,
            Vec::<PathBuf>::new(),
            "{kind}: a spill folder is left"
        );
    }
}

#[test]
fn a_stop_ends_no_level_after_a_stop_without_batches() {
    let settings = [
        ("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", "8"),
        ("TALIA_TEST_RESOURCE_STOP_KIND", "timeout"),
        POLL,
    ];
    let (report, events, left) = stopped(RESOURCE, true, &[], &settings);
    assert!(position(&events, "ordered_resource_stop").is_some());
    assert_eq!(event(&events, "edge_level").count(), 0);
    assert_eq!(event(&events, "liveness_seal").count(), 0);
    no_holds(&report, "whole levels");
    assert_eq!(left, Vec::<PathBuf>::new());
}

#[test]
fn a_stop_during_a_level_end_cuts_it() {
    for kind in ["timeout", "sigterm", "cut"] {
        if kind == "sigterm" && !cfg!(unix) {
            continue;
        }
        let settings = [
            ("TALIA_TEST_RESOURCE_STOP_IN_LEVEL_END", "2"),
            ("TALIA_TEST_RESOURCE_STOP_KIND", kind),
            POLL,
        ];
        let (report, events, left) = stopped(HOLDS, false, &[], &settings);
        let ends: Vec<&Value> = event(&events, "edge_level").collect();
        assert_eq!(ends.len(), 2, "{kind}: {ends:?}");
        assert_eq!(ends[0]["cut"], false, "{kind}");
        assert_eq!(ends[1]["cut"], true, "{kind}");
        let cut = events
            .iter()
            .position(|event| event["event"] == "edge_level" && event["cut"] == true)
            .unwrap();
        assert!(
            !events[cut..]
                .iter()
                .any(|event| event["event"] == "ordered_expansion"),
            "{kind}: a level after the cut"
        );
        assert_eq!(event(&events, "liveness_seal").count(), 0, "{kind}");
        no_holds(&report, kind);
        if kind == "cut" {
            assert!(
                event(&events, "search").all(|event| event["incomplete"] == true),
                "{kind}"
            );
        }
        stop_result(&report, kind, kind);
        assert_eq!(left, Vec::<PathBuf>::new(), "{kind}");
    }
}

#[test]
fn a_stop_during_the_finish_records_it() {
    let (plain, _, _) = stopped(BROKEN, false, &[], &[]);
    for kind in ["timeout", "sigterm"] {
        if kind == "sigterm" && !cfg!(unix) {
            continue;
        }
        for at in ["finish 1", "finish 2", "level end 3"] {
            let name = format!("broken {kind} {at}");
            let (place, poll) = at.rsplit_once(' ').unwrap();
            let mut settings = vec![("TALIA_TEST_RESOURCE_STOP_KIND", kind)];
            if place == "finish" {
                settings.extend([("TALIA_TEST_RESOURCE_STOP_IN_FINISH", poll), FINISH_POLL]);
            } else {
                settings.extend([("TALIA_TEST_RESOURCE_STOP_IN_LEVEL_END", poll), POLL]);
            }
            let (report, events, left) = stopped(BROKEN, false, &[], &settings);
            if place == "finish" {
                let finish: Vec<&Value> = event(&events, "liveness_finish").collect();
                assert_eq!(finish.len(), 1, "{name}");
                assert_ne!(finish[0]["cut"], Value::Null, "{name}");
            } else {
                let ends: Vec<&Value> = event(&events, "edge_level").collect();
                assert_eq!(ends.len(), 3, "{name}: {ends:?}");
                assert_eq!(ends[2]["cut"], true, "{name}");
            }
            assert_eq!(event(&events, "liveness_seal").count(), 0, "{name}");
            let safety = job(&report, "below_two");
            assert_eq!(safety["actual"], "Counterexample", "{name}: {safety}");
            assert!(!safety["trace"].is_null(), "{name}: {safety}");
            same_result(safety, job(&plain, "below_two"), &name);
            let temporal = job(&report, "reaches_two");
            let (actual, reason, error) = match kind {
                "timeout" => ("Timeout", Value::Null, CUT_TIMEOUT),
                _ => ("ToolError", Value::from("interrupted"), CUT_SIGTERM),
            };
            assert_eq!(temporal["actual"], actual, "{name}: {temporal}");
            assert_eq!(temporal["reason"], reason, "{name}: {temporal}");
            assert_eq!(temporal["error"], error, "{name}: {temporal}");
            assert_eq!(temporal["matched"], false, "{name}: {temporal}");
            assert!(temporal["incomplete"].is_null(), "{name}: {temporal}");
            assert!(temporal["trace"].is_null(), "{name}: {temporal}");
            stop_result(&report, kind, &name);
            assert_eq!(left, Vec::<PathBuf>::new(), "{name}");
        }
    }
    for kind in ["timeout", "sigterm", "cut"] {
        if kind == "sigterm" && !cfg!(unix) {
            continue;
        }
        for rows in [false, true] {
            for poll in ["1", "2"] {
                let name = format!("{kind} rows {rows} poll {poll}");
                let mut settings = vec![
                    ("TALIA_TEST_RESOURCE_STOP_IN_FINISH", poll),
                    ("TALIA_TEST_RESOURCE_STOP_KIND", kind),
                    FINISH_POLL,
                ];
                if rows {
                    settings.push(("TALIA_CHECK_LIVENESS_ATOMS", "1"));
                }
                let (report, events, left) = stopped(HOLDS, false, &[], &settings);
                let kept = event(&events, "liveness_rows").all(|event| event["kept"] == true);
                assert_eq!(kept, rows, "{name}");
                let finish: Vec<&Value> = event(&events, "liveness_finish").collect();
                assert_eq!(finish.len(), 1, "{name}");
                let at = match (poll, rows) {
                    ("1", _) => "start",
                    (_, true) => "rows",
                    _ => "stutters",
                };
                assert_eq!(finish[0]["cut"], at, "{name}");
                assert_eq!(event(&events, "liveness_seal").count(), 0, "{name}");
                if kind == "cut" {
                    no_holds(&report, &name);
                } else {
                    assert_eq!(job(&report, "bounded")["actual"], "Holds", "{name}");
                    assert_ne!(job(&report, "reaches_two")["actual"], "Holds", "{name}");
                }
                stop_result(&report, kind, &name);
                assert_eq!(left, Vec::<PathBuf>::new(), "{name}");
            }
        }
    }
}

#[test]
fn a_stop_in_the_finish_after_a_parity_deadlock_is_not_complete() {
    for kind in ["sigterm", "timeout"] {
        if kind == "sigterm" && !cfg!(unix) {
            continue;
        }
        for poll in ["1", "2"] {
            let name = format!("{kind} poll {poll}");
            let settings = [
                ("TALIA_TEST_RESOURCE_STOP_IN_FINISH", poll),
                ("TALIA_TEST_RESOURCE_STOP_KIND", kind),
                FINISH_POLL,
            ];
            let (report, events, left) =
                stopped(PARITY_DEADLOCK, false, &["--tlc-parity"], &settings);
            let finish: Vec<&Value> = event(&events, "liveness_finish").collect();
            assert_eq!(finish.len(), 1, "{name}");
            assert_ne!(finish[0]["cut"], Value::Null, "{name}");
            assert_eq!(event(&events, "liveness_seal").count(), 0, "{name}");
            assert!(
                !report.to_string().contains("The search was complete"),
                "{name}: {report}"
            );
            let temporal = job(&report, "reaches_two");
            if kind == "sigterm" {
                assert_eq!(temporal["actual"], "ToolError", "{name}: {temporal}");
                assert_eq!(temporal["reason"], "interrupted", "{name}: {temporal}");
                assert_eq!(
                    temporal["error"], "native exploration interrupted by SIGTERM",
                    "{name}: {temporal}"
                );
            } else {
                assert_ne!(temporal["actual"], "Holds", "{name}: {temporal}");
            }
            stop_result(&report, kind, &name);
            assert_eq!(left, Vec::<PathBuf>::new(), "{name}");
        }
    }
}
