use super::{checked, event, job};
use serde_json::Value;

const MODEL: &str = "tests/fixtures/always-stop/pass.tal";
const TWIN: &str = "tests/fixtures/always-stop/pass-invariants.tal";

fn finite_counterexample(report: &Value) {
    assert_eq!(report["actual"], "Counterexample", "{report}");
    assert_eq!(report["replay"]["checked"], true, "{report}");
    assert_eq!(report["trace"]["steps"].as_array().unwrap().len(), 2);
    assert!(report["trace"]["end"].is_null(), "{report}");
    assert!(report["incomplete"].is_null(), "{report}");
}

fn stop_cause(kind: &str) -> Value {
    match kind {
        "state-budget" => "the state budget".into(),
        "timeout" | "disk-deadline" => "the timeout".into(),
        _ => Value::Null,
    }
}

fn same_final_fields(left: &Value, right: &Value, context: &str) {
    for field in [
        "actual",
        "trace",
        "matched",
        "error",
        "reason",
        "incomplete",
    ] {
        let text = serde_json::to_string(&right[field])
            .unwrap()
            .replace(TWIN, MODEL);
        let normalized: Value = serde_json::from_str(&text).unwrap();
        assert_eq!(left[field], normalized, "{context} {field}");
    }
}

#[test]
fn always_state_stopped_reports_match_invariant_twin() {
    for parity in [false, true] {
        for kind in ["state-budget", "timeout", "disk", "disk-deadline"] {
            let run = |model, property| {
                let mut args = vec![
                    "--exact",
                    "--deterministic",
                    "--memory-limit",
                    "2048",
                    "--property",
                    "small_i",
                    "--property",
                    property,
                ];
                if parity {
                    args.push("--tlc-parity");
                }
                let mut settings = vec![];
                if kind == "state-budget" {
                    args.extend(["--max-states", "14"]);
                } else {
                    settings.push(("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", "14"));
                    settings.push((
                        "TALIA_TEST_RESOURCE_STOP_KIND",
                        if kind == "timeout" { "timeout" } else { "disk" },
                    ));
                }
                if kind == "disk-deadline" {
                    settings.push(("TALIA_TEST_TIMEOUT_BEFORE_REPORT", property));
                }
                checked(model, "1", "1", false, &args, &settings)
            };
            let (report, events) = run(MODEL, "small_t");
            let (twin, twin_events) = run(TWIN, "small_j");
            let context = format!("{kind} parity={parity}");
            assert_eq!(report["exit"], twin["exit"], "{context}");
            assert_eq!(report["exit"], if parity { 0 } else { 1 }, "{context}");
            assert_eq!(report["report"]["stopped"], stop_cause(kind), "{context}");
            let twin_stop = if kind == "disk-deadline" {
                Value::Null
            } else {
                stop_cause(kind)
            };
            assert_eq!(twin["report"]["stopped"], twin_stop, "{context}");
            same_final_fields(job(&report, "small_t"), job(&twin, "small_j"), &context);
            same_final_fields(job(&report, "small_i"), job(&twin, "small_i"), &context);
            same_final_fields(job(&report, "small_i"), job(&report, "small_t"), &context);
            for (output, log, property) in [
                (&report, &events, "small_t"),
                (&twin, &twin_events, "small_j"),
            ] {
                if kind != "state-budget" {
                    assert_eq!(
                        event(log, "ordered_resource_stop")
                            .filter(|entry| entry["point"] == "publication")
                            .count(),
                        1,
                        "{context}: {output}",
                    );
                }
                for name in ["small_i", property] {
                    let result = job(output, name);
                    finite_counterexample(result);
                    let matched = parity || matches!(kind, "state-budget" | "timeout");
                    assert_eq!(result["matched"], matched, "{context}: {result}");
                    let noted = !parity || kind == "state-budget";
                    assert_eq!(result["error"].is_string(), noted, "{context}: {result}");
                    if noted {
                        assert_eq!(result["reason"], "search stopped", "{context}: {result}",);
                        let cause = match kind {
                            "state-budget" => "the state budget",
                            "timeout" => "the timeout",
                            _ => "a runtime error:",
                        };
                        assert!(
                            result["error"].as_str().unwrap().contains(cause),
                            "{context}",
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn always_state_stopped_run_never_passes_after_conversion() {
    let cases: &[(&str, &[&str], Option<bool>)] = &[
        ("state-budget", &["small_t"], None),
        ("timeout", &["small_i", "small_t"], Some(true)),
        ("timeout", &["small_t"], None),
        ("disk-deadline", &["small_t"], None),
        ("timeout", &["small_i"], Some(true)),
        ("state-budget", &["small_i"], Some(true)),
        ("disk", &["small_t"], None),
    ];
    for &(kind, properties, invariant_match) in cases {
        let mut args = vec!["--exact", "--memory-limit", "2048"];
        for property in properties {
            args.extend(["--property", *property]);
        }
        let mut settings = vec![];
        if kind == "state-budget" {
            args.extend(["--max-states", "14"]);
        } else {
            settings.push(("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", "14"));
            settings.push((
                "TALIA_TEST_RESOURCE_STOP_KIND",
                if kind == "timeout" { "timeout" } else { "disk" },
            ));
        }
        if kind == "disk-deadline" {
            settings.push(("TALIA_TEST_TIMEOUT_BEFORE_REPORT", "small_t"));
        }
        let (report, events) = checked(MODEL, "1", "1", false, &args, &settings);
        let finished = kind == "timeout" && properties == ["small_i"];
        assert_eq!(
            report["exit"],
            if finished { 0 } else { 1 },
            "{kind}: {report}"
        );
        assert_eq!(report["report"]["jobs"].as_array().unwrap().len(), 3);
        let stopped = if finished {
            Value::Null
        } else {
            stop_cause(kind)
        };
        assert_eq!(report["report"]["stopped"], stopped, "{kind}: {report}");
        if kind != "state-budget" {
            assert_eq!(
                event(&events, "ordered_resource_stop")
                    .filter(|entry| entry["point"] == "publication")
                    .count(),
                usize::from(!finished),
                "{kind}: {report}",
            );
        }
        let cause = match kind {
            "state-budget" => "the state budget".to_string(),
            "timeout" => "the timeout".to_string(),
            _ => format!(
                "a runtime error: Talia {MODEL}:3:1: spill disk limit reached at publication boundary"
            ),
        };
        let note =
            format!("the search stopped at {cause}; this result is what it found before the stop");
        if let Some(matched) = invariant_match {
            let safety = job(&report, "small_i");
            finite_counterexample(safety);
            assert_eq!(safety["matched"], matched, "{kind}: {report}");
            if finished {
                assert!(safety["error"].is_null(), "{report}");
            } else {
                assert_eq!(safety["error"], note, "{kind}: {report}");
                assert_eq!(safety["reason"], "search stopped");
            }
        }
        if properties.contains(&"small_t") {
            let temporal = job(&report, "small_t");
            finite_counterexample(temporal);
            let matched = matches!(kind, "state-budget" | "timeout");
            assert_eq!(temporal["matched"], matched, "{kind}: {report}");
            assert_eq!(temporal["error"], note, "{kind}: {report}");
            assert_eq!(temporal["reason"], "search stopped", "{kind}: {report}");
            if properties.contains(&"small_i") {
                let safety = job(&report, "small_i");
                for field in [
                    "actual",
                    "trace",
                    "matched",
                    "error",
                    "reason",
                    "incomplete",
                ] {
                    assert_eq!(temporal[field], safety[field], "{kind} {field}");
                }
            }
        }
    }
}

#[test]
fn always_state_full_search_keeps_expected_counterexamples_matched() {
    let (report, events) = checked(MODEL, "1", "1", false, &["--exact"], &[]);
    assert_eq!(report["exit"], 0, "{report}");
    assert_eq!(event(&events, "ordered_resource_stop").count(), 0);
    for property in ["small_i", "small_t"] {
        let result = job(&report, property);
        assert_eq!(result["actual"], "Counterexample", "{result}");
        assert_eq!(result["replay"]["checked"], true, "{result}");
        assert!(!result["trace"].is_null(), "{result}");
        assert_eq!(result["matched"], true, "{result}");
        assert!(result["error"].is_null(), "{result}");
        assert!(result["incomplete"].is_null(), "{result}");
    }
}
