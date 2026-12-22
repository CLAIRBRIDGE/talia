use super::*;

fn answer(verdict: &str, detail: &str) -> Outcome {
    Outcome {
        verdict: verdict.into(),
        states: (verdict == "holds").then_some(2),
        detail: detail.into(),
    }
}

#[test]
fn only_sourced_model_diagnostics_are_admitted() {
    for message in [
        "reached unreachable: no arm",
        "call to 'f' violates requires",
        "recursive call to 'f' violates requires",
        "map lookup key is absent",
        "list index is out of range",
        "list.first requires a non-empty list",
        "list.rest requires a non-empty list",
        "list.max requires a non-empty list",
        "list.min requires a non-empty list",
        "list.remove_at index is out of range",
        "list.longest_common_prefix requires a non-empty set",
        "set.max requires a non-empty set",
        "set.min requires a non-empty set",
        "pick has no element to choose (empty set)",
        "choose has no candidates (empty choice)",
        "division requires a positive divisor",
        "modulo requires a positive divisor",
        "power requires a non-negative exponent",
        "0 ^ 0 is undefined",
        crate::explore::NATIVE_INTEGER_LIMIT,
        "assumption is false",
    ] {
        let detail = format!("Talia Spec.tal:4:2: {message}");
        assert!(errors::evaluation(&detail), "{message}");
        assert!(!errors::evaluation(message), "unlocated: {message}");
        assert!(!errors::evaluation(&detail.replace(":4:2:", ":0:2:")));
    }
    for message in [
        "x is outside its declared range",
        "x does not have its declared fixed key set",
        "expected a set value",
        "expected a map value",
        "application target is not a function",
        "expected integer scenario value",
        "scenario value is not a recognized enum constructor",
        "unsupported scenario value",
        "functions.to_list length must be nonnegative",
    ] {
        let detail = format!("Talia Spec.tal:4:2: {message}");
        assert!(!errors::evaluation(&detail), "{message}");
        let report = json!({"jobs": [{"property": "Inv", "actual": "ToolError",
            "error": detail}]});
        let row = Row {
            job: "Inv".into(),
            tlc: answer("error", "TLC error"),
            native: native_job(&report, "Inv"),
        };
        assert!(row.judged(), "{row:?}");
        assert!(row.different(), "{row:?}");
    }
}

#[test]
fn measure_errors_require_a_recursive_tlc_error() {
    for message in [
        "recursive call to 'f' has a negative decreases measure",
        "recursive call to 'f' does not decrease",
        "recursive call to 'f' does not structurally shrink parameter 'p'",
    ] {
        let detail = format!("Talia Spec.tal:20:2: {message}");
        let report = json!({"jobs": [{"property": "Inv", "actual": "ToolError",
            "error": detail}]});
        assert!(native::fault(&report).is_none());
        for (tlc, recursive) in [
            ("java.lang.StackOverflowError", true),
            (
                "The error probably occurred when evaluating a recursive function",
                true,
            ),
            ("Attempted to divide by zero", false),
        ] {
            let row = Row {
                job: "Inv".into(),
                tlc: answer("error", tlc),
                native: native_job(&report, "Inv"),
            };
            assert_eq!(row.judged(), !recursive, "{row:?}");
            assert_eq!(row.different(), !recursive, "{row:?}");
            assert_eq!(
                row.why(),
                recursive.then_some("both tools stopped with an error")
            );
        }
        let row = Row {
            job: "Inv".into(),
            tlc: answer("holds", ""),
            native: native_job(&report, "Inv"),
        };
        assert!(row.different());
    }
}

#[test]
fn resource_stops_keep_decided_jobs_and_do_not_poison_other_jobs() {
    for (reason, error, verdict) in [
        ("memory limit", "", "memory"),
        ("", "spill disk limit reached at 1 states (0 MB)", "memory"),
        (
            "interrupted",
            "native exploration interrupted by Ctrl-C",
            "interrupt",
        ),
        (
            "",
            "Talia Spec.tal:4:2: recursive evaluation exceeded the depth limit of 2048 calls",
            "depth",
        ),
    ] {
        for (actual, expected) in [("Counterexample", "violated"), ("Deadlock", "deadlock")] {
            for top_level in [false, true] {
                let mut report = json!({"jobs": [
                    {"property": "Inv", "actual": actual},
                    {"property": "Stop", "actual": "ToolError", "reason": reason, "error": error},
                    {"property": "Clean", "actual": "Holds", "states": 2},
                    {"property": "Pending", "actual": "NotRun"}
                ]});
                let stop = if top_level {
                    &mut report
                } else {
                    &mut report["jobs"][0]
                };
                stop["reason"] = json!(reason);
                stop["error"] = json!(error);
                stop["incomplete"] = json!({"budget": "memory"});
                if top_level && error.is_empty() {
                    report.as_object_mut().unwrap().remove("error");
                }
                for native in [native_job(&report, "Inv"), shared_job(&report, "Inv", true)] {
                    assert_eq!(native.verdict, expected, "{report}");
                    let row = Row {
                        job: "Inv".into(),
                        tlc: answer("holds", ""),
                        native,
                    };
                    assert!(row.judged(), "{row:?}");
                    assert!(row.different(), "{row:?}");
                }
                assert_eq!(native_job(&report, "Stop").verdict, verdict, "{report}");
                assert_eq!(shared_job(&report, "Missing", true).verdict, verdict);
                assert_eq!(native_job(&report, "Pending").verdict, verdict);
                if top_level {
                    assert_eq!(native_job(&report, "Clean").verdict, verdict);
                } else {
                    assert_eq!(native_job(&report, "Clean").verdict, "holds");
                }
            }
            let report = json!({"jobs": [
                {"property": "Inv", "actual": "Holds", "states": 2},
                {"property": "Stop", "actual": "ToolError", "reason": reason, "error": error}
            ]});
            assert_eq!(shared_job(&report, "Inv", true).verdict, "holds");
        }
    }
}

#[test]
fn type_rows_cannot_collide_with_a_cfg_identifier() {
    let mut rows = vec![Row {
        job: "types".into(),
        tlc: answer("holds", ""),
        native: answer("holds", ""),
    }];
    assert!(rows[0].equal());
    let report = json!({"jobs": [{"property": "<structural>", "actual": "Counterexample"}]});
    record_types(&mut rows, &report, &answer("holds", "")).unwrap_or_else(|_| panic!("record"));
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[1].job, "<types>");
    assert!(rows[1].different());
    record_types(&mut rows, &report, &answer("holds", "")).unwrap_or_else(|_| panic!("record"));
    assert_eq!(rows.len(), 2);
}

#[test]
fn error_places_use_original_source_and_the_innermost_tlc_frame() {
    let nested = "The error occurred when TLC was evaluating the nested\n\
expressions at the following positions:\n\
0. Line 4, column 9 to line 4, column 25 in Model\n\
1. Line 4, column 13 to line 4, column 25 in Model_b";
    assert_eq!(
        errors::tlc_place(nested),
        json!({"module": "Model_b", "line": 4})
    );
    let detail = "line 8, col 2 to line 9, col 7 of module Outer\n\
line 12, col 3 to line 13, col 4 of module Inner";
    assert_eq!(
        errors::tlc_place(detail),
        json!({"module": "Inner", "line": 12})
    );
    assert!(errors::native_place("Talia Spec.tal:20:2: map lookup key is absent").is_null());
    assert_eq!(
        errors::native_place("Talia Spec.tal:20:2: reached unreachable: Spec.tla:8:3: stop"),
        json!({"module": "Spec", "line": 8})
    );
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_test_runner_cannot_certify_equal_results() {
        if std::env::var_os("TALIA_TEST_JUDGE_RUNNER").is_none() {
            let output = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "tla_input::judge::regression_tests::tool_tlc::a_test_runner_cannot_certify_equal_results",
            ])
            .env("TALIA_TEST_JUDGE_RUNNER", "unused")
            .output()
            .unwrap();
            assert!(
                output.status.success(),
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            return;
        }
        for judge in [RELEASED, PINNED] {
            let report = Judgement {
                rows: vec![Row {
                    job: "Inv".into(),
                    tlc: answer("holds", ""),
                    native: answer("holds", ""),
                }],
                judge: verdict::judge_label(judge),
                warnings: vec![],
            };
            assert!(report.rows[0].equal());
            assert_eq!(report.judge, "a test runner (not TLC)");
            assert_eq!(report.exit_code(), 1);
            assert!(!report.equal());
            assert!(!report.judged());
            assert!(
                report
                    .text(Path::new("Spec.tla"))
                    .ends_with("result: not judged (a test runner replaced the tools)\n")
            );
        }
    }
}
