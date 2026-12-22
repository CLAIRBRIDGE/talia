use super::{checked, event};
use serde_json::Value;

const MODEL: &str = "tests/fixtures/batch-publication/always-stop.tal";

#[cfg(feature = "test-hooks")]
#[path = "always_stop_verdicts.rs"]
mod verdicts;

fn job<'a>(report: &'a Value, name: &str) -> &'a Value {
    report["report"]["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == name)
        .unwrap()
}

#[test]
fn always_state_publication_stops_keep_recorded_and_stored_failures() {
    let variants: &[&[&str]] = &[
        &[],
        &["--disable-opt", "batch-publication"],
        &["--disable-opt", "parallel-publish"],
        &["--disable-opt", "dynamic-expansion"],
        &["--disable-opt", "worker-pool"],
        &["--disable-opt", "liveness-search"],
        &["--disable-opt", "liveness-poll"],
    ];
    for workers in ["1", "4"] {
        for exact in [false, true] {
            for variant in variants {
                for kind in [
                    "timeout",
                    "max-millis",
                    "interrupt",
                    "memory",
                    "transient",
                    "disk",
                ] {
                    if kind == "interrupt" && !cfg!(unix) {
                        continue;
                    }
                    for at in ["7", "14"] {
                        let mut args = variant.to_vec();
                        if exact {
                            args.push("--exact");
                        }
                        if kind == "max-millis" {
                            args.extend(["--max-millis", "120000"]);
                        }
                        let settings = [
                            ("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", at),
                            ("TALIA_TEST_RESOURCE_STOP_KIND", kind),
                        ];
                        let (report, events) =
                            checked(MODEL, workers, "1", false, &args, &settings);
                        assert!(
                            event(&events, "ordered_resource_stop")
                                .any(|e| e["point"] == "publication")
                        );
                        let (safety, temporal) = (job(&report, "small_i"), job(&report, "small_t"));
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
                                assert_eq!(
                                    temporal[field], safety[field],
                                    "{workers} {args:?} {kind} {at} {field}"
                                );
                            }
                        }
                        let undecided = match kind {
                            "timeout" => "Timeout",
                            "max-millis" => "NotChecked",
                            _ => "ToolError",
                        };
                        assert_eq!(temporal["actual"], "Counterexample");
                        assert_eq!(temporal["matched"], true);
                        assert_eq!(temporal["replay"]["checked"], true);
                        assert_eq!(temporal["trace"]["steps"].as_array().unwrap().len(), 2);
                        assert!(temporal["trace"]["end"].is_null());
                        for name in ["nested", "step_body", "step_atom", "live"] {
                            let other = job(&report, name);
                            assert_eq!(other["actual"], undecided, "{kind}: {other}");
                            assert!(other["trace"].is_null());
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn always_state_text_contains_the_safety_stop_note() {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "--engine",
            "native",
            "--workers",
            "1",
            "--exact",
            "--disable-opt",
            "seen-disk",
            MODEL,
        ])
        .env("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", "14")
        .env("TALIA_TEST_RESOURCE_STOP_KIND", "timeout")
        .env("TALIA_TEST_EXPANSION_BATCH_SOURCES", "1")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("✓ small_t has a counterexample"), "{text}");
    assert!(
        text.contains(
            "the search stopped at the timeout; this result is what it found before the stop"
        ),
        "{text}"
    );
    assert!(
        text.contains("x: 0 -> 7") || text.contains("x: 0 → 7"),
        "{text}"
    );
}

#[test]
fn always_state_publication_unchanged_where_stored_state_result_already_reported() {
    let settings = [
        ("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", "7"),
        ("TALIA_TEST_RESOURCE_STOP_KIND", "disk"),
    ];
    let model = "tests/fixtures/always-stop/knock.tal";
    let (report, events) = checked(
        model,
        "1",
        "1",
        false,
        &["--exact", "--memory-limit", "2048"],
        &settings,
    );
    assert!(event(&events, "ordered_resource_stop").any(|e| e["point"] == "publication"));
    let structural = job(&report, "<structural>");
    assert_eq!(structural["actual"], "ToolError");
    assert_eq!(structural["matched"], false);
    assert_eq!(
        structural["error"],
        format!("Talia {model}:3:1: spill disk limit reached at publication boundary")
    );
    let early = job(&report, "early");
    assert_eq!(early["actual"], "Counterexample");
    assert_eq!(early["trace"]["steps"].as_array().unwrap().len(), 1);
    assert_eq!(early["matched"], true);
    assert!(early["error"].is_null());
    let temporal = job(&report, "small_t");
    assert_eq!(temporal["actual"], "Counterexample");
    assert_eq!(temporal["matched"], true);
    assert!(temporal["error"].is_null());
    assert_eq!(temporal["trace"]["steps"].as_array().unwrap().len(), 2);
    assert!(temporal["trace"]["end"].is_null());
    assert!(
        temporal["trace"]["steps"][1]["changes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|change| change["path"] == "x" && change["after"] == 7)
    );
}

#[test]
fn always_state_late_timeout_cli_uses_recorded_witness() {
    for workers in ["1", "4"] {
        for disabled in [false, true] {
            let mut args = vec!["--exact", "--timeout", "120"];
            if disabled {
                args.extend(["--disable-opt", "liveness-search"]);
            }
            let (report, _) = checked(
                "tests/fixtures/always-stop/late.tal",
                workers,
                "1",
                false,
                &args,
                &[("TALIA_TEST_TIMEOUT_BEFORE_REPORT", "slow")],
            );
            assert_eq!(job(&report, "slow")["actual"], "Timeout");
            let safety = job(&report, "small_i");
            let temporal = job(&report, "small_t");
            assert_eq!(temporal["actual"], "Counterexample");
            assert_eq!(temporal["replay"]["checked"], true);
            assert!(temporal["trace"]["end"].is_null());
            assert!(safety["error"].is_null());
            assert_eq!(safety["reason"], "deadlock reachable");
            for field in [
                "actual",
                "matched",
                "trace",
                "error",
                "reason",
                "incomplete",
                "states",
                "transitions",
                "replay",
            ] {
                assert_eq!(
                    temporal[field], safety[field],
                    "workers={workers}, disabled={disabled}, {field}"
                );
            }
        }
    }
}

#[test]
fn always_state_matches_invariant_at_every_stop_seam() {
    let model = "tests/fixtures/batch-publication/temporal-resource.tal";
    for workers in ["1", "4"] {
        for disabled in [false, true] {
            for point in ["publication", "batch", "state-budget", "late"] {
                if disabled && point == "batch" {
                    continue;
                }
                let kinds: &[&str] = match point {
                    "state-budget" => &["max-states"],
                    "late" => &["timeout"],
                    _ => &[
                        "disk",
                        "memory",
                        "transient",
                        "timeout",
                        "max-millis",
                        "interrupt",
                    ],
                };
                for &kind in kinds {
                    if kind == "interrupt" && !cfg!(unix) {
                        continue;
                    }
                    let mut args = vec!["--exact"];
                    let mut settings = vec![];
                    match point {
                        "publication" => {
                            settings.push(("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", "14"));
                        }
                        "batch" => {
                            settings.push(("TALIA_TEST_RESOURCE_STOP_AFTER_BATCH", "2"));
                            settings.push(("TALIA_TEST_RESOURCE_STOP_MIN_STATES", "13"));
                        }
                        "state-budget" => args.extend(["--max-states", "14"]),
                        "late" => {
                            args.extend(["--timeout", "120"]);
                            settings.push(("TALIA_TEST_TIMEOUT_BEFORE_REPORT", "unchanged"));
                        }
                        _ => unreachable!(),
                    }
                    if !matches!(point, "state-budget" | "late") {
                        settings.push(("TALIA_TEST_RESOURCE_STOP_KIND", kind));
                        if kind == "max-millis" {
                            args.extend(["--max-millis", "120000"]);
                        }
                    }
                    let (report, events) = checked(model, workers, "1", disabled, &args, &settings);
                    let context = format!("{point} {kind} {workers} disabled={disabled}");
                    let safety = job(&report, "unchanged_state");
                    let temporal = job(&report, "unchanged");
                    assert_eq!(safety["actual"], "Counterexample", "{context}: {report}");
                    assert_eq!(temporal["replay"]["checked"], true, "{context}");
                    assert_eq!(safety["trace"]["steps"].as_array().unwrap().len(), 2);
                    assert!(temporal["trace"]["end"].is_null(), "{context}");
                    for field in [
                        "actual",
                        "trace",
                        "matched",
                        "error",
                        "reason",
                        "incomplete",
                    ] {
                        assert_eq!(temporal[field], safety[field], "{context} {field}");
                    }
                    assert_eq!(safety["matched"], true, "{context}: {report}");
                    let exit = if kind == "interrupt" { 130 } else { 1 };
                    assert_eq!(report["exit"], exit, "{context}: {report}");
                    let stopped = match kind {
                        "max-states" => "the state budget",
                        "timeout" => "the timeout",
                        "max-millis" => "the time budget",
                        "memory" => "the memory limit",
                        "interrupt" => "an interrupt (Ctrl-C or SIGTERM)",
                        _ => "",
                    };
                    let stopped = if stopped.is_empty() {
                        Value::Null
                    } else {
                        stopped.into()
                    };
                    assert_eq!(report["report"]["stopped"], stopped, "{context}: {report}");
                    assert!(
                        report["report"]["jobs"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .any(|job| {
                                job["matched"] == false
                                    || (job["matched"].is_null() && !job["incomplete"].is_null())
                            }),
                        "{context}: {report}"
                    );
                    if matches!(point, "publication" | "batch") {
                        assert!(
                            event(&events, "ordered_resource_stop")
                                .any(|entry| entry["point"] == point),
                            "{context}"
                        );
                    }
                }
            }
        }
    }
}
