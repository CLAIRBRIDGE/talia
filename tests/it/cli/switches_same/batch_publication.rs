use super::run_output;
use serde_json::{Value, json};
use std::sync::atomic::{AtomicUsize, Ordering};

const EDGES: &str = "tests/fixtures/batch-publication/edges.tal";
const MIXED: &str = "tests/fixtures/batch-publication/mixed.tal";
const DEADLOCK: &str = "tests/fixtures/batch-publication/deadlock.tal";
const WIDE: &str = "tests/fixtures/batch-publication/wide.tal";

pub(super) fn without_elapsed(value: &mut Value) {
    match value {
        Value::Object(object) => {
            object.remove("elapsed_ms");
            object.remove("optimize");
            for value in object.values_mut() {
                without_elapsed(value);
            }
        }
        Value::Array(array) => array.iter_mut().for_each(without_elapsed),
        _ => {}
    }
}

pub(super) fn checked(
    model: &str,
    workers: &str,
    sources: &str,
    disabled: bool,
    extra: &[&str],
    settings: &[(&str, &str)],
) -> (Value, Vec<Value>) {
    let (report, events, _) = checked_stderr(model, workers, sources, disabled, extra, settings);
    (report, events)
}

pub(super) fn checked_stderr(
    model: &str,
    workers: &str,
    sources: &str,
    disabled: bool,
    extra: &[&str],
    settings: &[(&str, &str)],
) -> (Value, Vec<Value>, String) {
    static RUN: AtomicUsize = AtomicUsize::new(0);
    let log = std::env::temp_dir().join(format!(
        "talia-batch-publication-{}-{}.jsonl",
        std::process::id(),
        RUN.fetch_add(1, Ordering::Relaxed),
    ));
    let log_name = log.to_string_lossy().into_owned();
    let mut args = vec![
        "--engine",
        "native",
        "--workers",
        workers,
        "--no-assumption-check",
        "--engine-log",
        &log_name,
    ];
    if !extra.contains(&"--memory-limit") {
        args.extend(["--memory-limit", "2048"]);
    }
    args.extend_from_slice(extra);
    if disabled {
        args.extend(["--disable-opt", "batch-publication"]);
    }
    args.extend(["--disable-opt", "seen-disk"]);
    let mut settings = settings.to_vec();
    settings.push(("TALIA_TEST_EXPANSION_BATCH_SOURCES", sources));
    settings.push(("TALIA_TEST_PUBLICATION_EDGE_THRESHOLD", "1"));
    settings.push(("TALIA_TEST_PUBLICATION_CACHES", "1"));
    let (code, mut report, stderr) = run_output(model, &args, &settings);
    assert!(code.is_some(), "{model}: process did not exit normally");
    assert!(!report["jobs"].as_array().unwrap().is_empty(), "{model}");
    without_elapsed(&mut report);
    let events = std::fs::read_to_string(&log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    std::fs::remove_file(log).unwrap();
    (json!({ "exit": code, "report": report }), events, stderr)
}

pub(super) fn event<'a>(events: &'a [Value], name: &'a str) -> impl Iterator<Item = &'a Value> {
    events.iter().filter(move |event| event["event"] == name)
}

pub(super) fn is_temporal(job: &Value) -> bool {
    [
        "finishes",
        "visits",
        "impossible",
        "left_forever",
        "tautology",
        "takes_weak",
        "unchanged",
    ]
    .iter()
    .any(|name| job["property"] == *name)
}

pub(super) fn budget_stops_temporal_jobs(report: &Value, budget: &str) {
    let jobs = report["report"]["jobs"].as_array().unwrap();
    assert!(jobs.iter().all(|job| job["actual"] != "Holds"), "{jobs:?}");
    let temporal: Vec<_> = jobs.iter().filter(|job| is_temporal(job)).collect();
    assert!(!temporal.is_empty());
    for job in temporal {
        if job["property"] == "unchanged"
            && let Some(safety) = jobs.iter().find(|safety| {
                safety["property"] == "unchanged_state" && safety["actual"] == "Counterexample"
            })
        {
            assert_eq!(job["actual"], "Counterexample", "{job}");
            for field in ["trace", "matched", "error", "reason", "incomplete"] {
                assert_eq!(job[field], safety[field]);
            }
            assert_eq!(job["replay"]["checked"], true);
            continue;
        }
        assert_eq!(job["actual"], "NotChecked", "{job}");
        assert!(job["matched"].is_null(), "{job}");
        assert_eq!(job["reason"], "budget exhausted", "{job}");
        assert_eq!(job["incomplete"]["budget"], budget, "{job}");
        assert!(job["error"].is_null(), "{job}");
        assert!(job["trace"].is_null(), "{job}");
        assert!(job["replay"].is_null(), "{job}");
    }
}

#[test]
fn batch_publication_reports_match_whole_levels() {
    let cases: &[(&str, &[&str])] = &[
        (EDGES, &[]),
        (MIXED, &[]),
        (DEADLOCK, &[]),
        ("tests/fixtures/liveness/lasso_answer.tal", &[]),
        ("tests/fixtures/liveness/fair-constraint-boundary.tal", &[]),
        ("tests/fixtures/contracts/strong_fairness.tal", &[]),
        (MIXED, &["--stop-at-first"]),
        (DEADLOCK, &["--stop-at-first"]),
        (EDGES, &["--max-states", "40"]),
        (EDGES, &["--deterministic"]),
        (EDGES, &["--tlc-parity"]),
        (EDGES, &["--disable-opt", "dynamic-expansion"]),
        (EDGES, &["--disable-opt", "worker-pool"]),
    ];
    for workers in ["1", "4", "8"] {
        for sources in ["1", "2"] {
            for (model, extra) in cases {
                let (batch, events) = checked(model, workers, sources, false, extra, &[]);
                let (whole, _) = checked(model, workers, sources, true, extra, &[]);
                assert_eq!(batch, whole, "{model} {workers} {sources} {extra:?}");
                if extra.contains(&"--max-states") {
                    budget_stops_temporal_jobs(&batch, "max_states");
                    assert_eq!(event(&events, "liveness_seal").count(), 0);
                }
                if extra.is_empty() {
                    let jobs = batch["report"]["jobs"].as_array().unwrap();
                    if *model == EDGES {
                        assert!(jobs.iter().any(|job| {
                            job["property"] == "visits" && job["actual"] == "Holds"
                        }));
                        assert!(jobs.iter().any(|job| {
                            job["property"] == "impossible"
                                && job["actual"] == "Counterexample"
                                && !job["trace"]["end"].is_null()
                        }));
                    } else if *model == MIXED {
                        assert!(jobs.iter().any(|job| {
                            job["property"] == "safe" && job["actual"] == "Counterexample"
                        }));
                    } else if *model == DEADLOCK {
                        assert!(jobs.iter().any(|job| job["actual"] == "Deadlock"));
                    }
                }
                let expansions: Vec<_> = event(&events, "ordered_expansion").collect();
                assert!(!expansions.is_empty(), "{model}");
                let fallback = extra.iter().any(|arg| {
                    ["--stop-at-first", "--deterministic", "--tlc-parity"].contains(arg)
                });
                assert!(
                    expansions
                        .iter()
                        .all(|e| e["batch_publication"] == !fallback),
                    "{model} {extra:?}: {expansions:?}"
                );
                if *model == EDGES && !fallback {
                    assert!(expansions.iter().any(|e| e["start"].as_u64().unwrap() > 0));
                }
            }
        }
    }
}

pub(super) fn edge_facts(events: &[Value]) -> Vec<Value> {
    event(events, "liveness_published_edge")
        .map(|e| {
            json!({
                "edge": e["edge"], "source": e["source"], "target": e["target"],
                "label": e["label"], "flags": e["flags"], "steps": e["steps"],
            })
        })
        .collect()
}

#[test]
fn batch_publication_edge_facts_match_whole_levels() {
    let settings = [
        ("TALIA_TEST_LIVENESS_EDGE_FACTS", "1"),
        ("TALIA_CHECK_LIVENESS_ATOMS", "1"),
    ];
    for workers in ["1", "4", "8"] {
        for sources in ["1", "2"] {
            let (batch, events) = checked(EDGES, workers, sources, false, &[], &settings);
            let (whole, whole_events) = checked(EDGES, workers, sources, true, &[], &settings);
            assert_eq!(batch, whole);
            assert!(event(&events, "ordered_expansion").any(|e| e["start"].as_u64().unwrap() > 0));
            assert!(event(&events, "ordered_batch_published").next().is_some());
            let facts = edge_facts(&events);
            assert!(!facts.is_empty());
            assert_eq!(facts, edge_facts(&whole_events), "{workers} {sources}");
            assert!(facts.windows(2).any(|pair| {
                !pair[0]["source"].is_null()
                    && pair[0]["source"] == pair[1]["source"]
                    && pair[0]["target"] == pair[1]["target"]
                    && pair[0]["label"] != pair[1]["label"]
            }));
            assert!(facts.iter().any(|e| e["flags"].as_u64().unwrap() > 1));
            assert!(facts.iter().any(|e| {
                e["steps"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|word| word.as_u64().unwrap() != 0)
            }));
            if workers != "1" {
                assert!(event(&events, "publication_prepare").next().is_some());
            }
            assert!(event(&events, "liveness_seal").any(|e| e["ready"] == true));
        }
    }
}

#[test]
fn batch_publication_stop_does_not_seal() {
    for workers in ["1", "4", "8"] {
        let (stopped, events) = checked(
            EDGES,
            workers,
            "2",
            false,
            &[],
            &[("TALIA_TEST_STOP_AFTER_PUBLICATION_BATCH", "1")],
        );
        assert_eq!(event(&events, "ordered_expansion").count(), 1);
        assert_eq!(event(&events, "ordered_batch_published").count(), 1);
        assert_eq!(event(&events, "liveness_seal").count(), 0);
        for job in stopped["report"]["jobs"].as_array().unwrap() {
            assert_ne!(job["actual"], "Holds", "{job}");
        }
        let (limited, events) = checked(EDGES, workers, "2", false, &["--max-states", "40"], &[]);
        budget_stops_temporal_jobs(&limited, "max_states");
        assert_eq!(event(&events, "liveness_seal").count(), 0);
        assert!(
            limited["report"]["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .all(|job| job["actual"] != "Holds" && !job["incomplete"].is_null())
        );
    }
}

#[test]
fn batch_publication_frontier_is_bounded() {
    let bound = 2 * 128 * 24 + 2 * 32 * (48 + 104 + 4 * 32);
    for workers in ["1", "4", "8"] {
        let settings = [("TALIA_TEST_SPILL_AT_STATES", "129")];
        let (batch, events) = checked(WIDE, workers, "2", false, &[], &settings);
        let (whole, whole_events) = checked(WIDE, workers, "2", true, &[], &settings);
        assert_eq!(batch, whole);
        assert!(
            batch["report"]["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|job| job["actual"] == "Holds")
        );
        let caches: Vec<_> = event(&events, "ordered_publication_caches").collect();
        assert!(!caches.is_empty());
        assert!(caches.iter().all(|e| {
            e["predecessors"].as_u64().unwrap() <= 2 && e["level_edges"].as_u64().unwrap() <= 2
        }));
        let cleared: Vec<_> = event(&events, "ordered_batch_cleared").collect();
        assert_eq!(cleared.len(), caches.len());
        assert!(
            cleared
                .iter()
                .all(|e| e["predecessors"] == 0 && e["level_edges"] == 0)
        );
        assert!(
            event(&whole_events, "ordered_publication_caches")
                .any(|e| e["level_edges"].as_u64().unwrap() > 2)
        );
        if workers == "1" {
            assert!(
                caches
                    .iter()
                    .any(|e| e["predecessors"].as_u64().unwrap() > 0)
            );
            assert!(
                event(&whole_events, "ordered_publication_caches")
                    .any(|e| e["predecessors"].as_u64().unwrap() > 2)
            );
        }
        let peak = |events: &[Value]| {
            event(events, "memory")
                .map(|e| e["frontier"].as_u64().unwrap())
                .max()
                .unwrap()
        };
        assert!(
            peak(&events) <= bound,
            "batch peak {} > {bound}",
            peak(&events)
        );
        assert!(
            peak(&whole_events) > bound,
            "reference did not exceed {bound}"
        );
    }
}

#[test]
fn batch_publication_runtime_errors_match_whole_levels() {
    let model = "tests/fixtures/batch-publication/runtime-error.tal";
    for workers in ["1", "4", "8"] {
        let (batch, events) = checked(model, workers, "2", false, &[], &[]);
        let (whole, _) = checked(model, workers, "2", true, &[], &[]);
        assert_eq!(batch, whole, "{workers}");
        assert_eq!(event(&events, "ordered_reference_retry").count(), 0);
        assert!(
            batch["report"]["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|job| job["actual"] == "ToolError" && !job["error"].is_null())
        );
    }
}

#[cfg(feature = "test-hooks")]
#[path = "batch_publication_ends.rs"]
mod ends;

#[cfg(feature = "test-hooks")]
#[path = "batch_publication_regressions.rs"]
mod regressions;

#[cfg(feature = "test-hooks")]
#[path = "batch_publication_tail.rs"]
mod tail;

#[cfg(feature = "test-hooks")]
#[path = "batch_publication_release.rs"]
mod release;

#[cfg(feature = "test-hooks")]
#[path = "batch_publication_disk.rs"]
mod disk;

#[cfg(feature = "test-hooks")]
#[path = "batch_publication_disk_faults.rs"]
mod disk_faults;

#[cfg(feature = "test-hooks")]
#[path = "always_stop.rs"]
mod always_stop;

#[cfg(feature = "test-hooks")]
#[path = "stop_path.rs"]
mod stop_path;

#[cfg(feature = "test-hooks")]
#[path = "stop_cut.rs"]
mod stop_cut;
