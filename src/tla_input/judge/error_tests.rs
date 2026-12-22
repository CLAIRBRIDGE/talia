use super::*;

fn answer(verdict: &str, detail: &str) -> Outcome {
    Outcome {
        verdict: verdict.into(),
        states: None,
        detail: detail.into(),
    }
}

fn pair(tlc: &str, native: &str) -> Row {
    Row {
        job: "Inv".into(),
        tlc: answer("error", tlc),
        native: answer("error", native),
    }
}

#[test]
fn stack_overflow_is_a_difference() {
    let row = Row {
        job: "Inv".into(),
        tlc: answer("error", "java.lang.StackOverflowError"),
        native: answer("holds", ""),
    };
    assert!(row.judged());
    assert!(row.different());
}

#[test]
fn native_faults_are_differences_whatever_tlc_did() {
    for detail in [
        "native process terminated by a signal",
        "no native job Inv",
        "native report is not JSON: broken",
        "Talia fault: the trace does not replay",
        "internal error: missing state",
        "Talia Spec.tal:4:2: internal error: missing state",
        "Talia Spec.tal:4:2: Internal error: missing state",
        "Talia Spec.tal:4:2: value has no runtime binding",
        "Talia Spec.tal:4:2: the native level file /work/level is damaged: checksum",
        "Talia Spec.tal:4:2: cannot reconstruct fingerprint state 3 from init",
        "Talia Spec.tal:4:2: unknown diagnostic with a source place",
        "",
    ] {
        for tlc in ["error", "timeout", "signal", "holds", "violated"] {
            let mut row = pair("TLC error", detail);
            row.tlc.verdict = tlc.into();
            assert!(row.judged(), "{row:?}");
            assert!(row.different(), "{row:?}");
        }
    }
}

#[test]
fn model_errors_record_places_without_comparing_them() {
    let tlc = "Error: line 8, col 3 to line 8, col 9 of module Spec";
    for (detail, places, line) in [
        (
            "ToolError: Talia /work/Spec.tal:20:2: reached unreachable: Spec.tla:8:3: no arm",
            "equal",
            8,
        ),
        (
            "ToolError: Talia /work/Spec.tal:20:2: reached unreachable: Spec.tla:9:3: no arm",
            "differ",
            9,
        ),
    ] {
        let row = pair(tlc, detail);
        assert!(!row.judged(), "{row:?}");
        assert!(!row.different());
        let json = row.json();
        assert_eq!(json["places"], places);
        assert_eq!(json["tlc_place"], json!({"module": "Spec", "line": 8}));
        assert_eq!(json["native_place"]["line"], line);
    }
    for detail in [
        "ToolError: Talia Spec.tla:8:3: division requires a positive divisor",
        "ToolError: Talia Spec.tal:20:2: modulo requires a positive divisor",
    ] {
        let row = pair(tlc, detail);
        assert!(!row.judged(), "{row:?}");
        assert!(!row.different());
    }
    let row = pair(
        "no location",
        "ToolError: Talia Spec.tal:20:2: division requires a positive divisor",
    );
    assert!(!row.judged());
    assert_eq!(row.json()["places"], "unknown");
    assert!(row.json()["tlc_place"].is_null());
    assert!(row.json()["native_place"].is_null());
}

#[test]
fn isolated_results_require_completeness() {
    for actual in ["Holds", "Deadlock"] {
        for (field, note) in [
            (
                "error",
                json!("the search stopped at a runtime error: Talia Spec.tal:4:2: stop"),
            ),
            ("reason", json!(crate::trace::SEARCH_STOPPED_REASON)),
            ("incomplete", json!({"budget": "max_states"})),
        ] {
            let mut job = json!({"property": "Inv", "actual": actual});
            job[field] = note;
            let report = json!({"jobs": [job]});
            let outcome = native_job(&report, "Inv");
            assert_eq!(outcome.verdict, "error", "{report}");
            assert!(!outcome.detail.is_empty());
        }
    }
}

#[test]
fn native_resource_stops_are_not_model_errors() {
    for (reason, error, why) in [
        (
            "",
            "Talia Spec.tal:4:2: recursive evaluation exceeded the depth limit of 2048 calls",
            "native reached its recursion depth limit",
        ),
        (
            "memory limit",
            "memory watch stopped",
            "native stopped at its memory limit",
        ),
        (
            "",
            "spill disk limit reached at 1 states (0 MB)",
            "native stopped at its memory limit",
        ),
        (
            "interrupted",
            "native exploration interrupted by Ctrl-C",
            "native stopped at an interrupt",
        ),
        (
            "",
            "Talia Spec.tal:4:2: spill disk limit reached at 1 states (0 MB)",
            "native stopped at its memory limit",
        ),
        (
            "",
            "the search stopped at a runtime error: Talia Spec.tal:4:2: spill disk limit reached at 1 states (0 MB); this result is what it found before the stop",
            "native stopped at its memory limit",
        ),
    ] {
        let report = json!({"jobs": [{"property": "Inv", "actual": "ToolError",
            "reason": reason, "error": error}]});
        for verdict in ["holds", "error", "timeout"] {
            let row = Row {
                job: "Inv".into(),
                tlc: answer(verdict, ""),
                native: native_job(&report, "Inv"),
            };
            assert_eq!(row.why(), Some(why));
            assert!(!row.judged());
            assert!(!row.equal());
        }
    }
}

#[test]
fn split_errors_win_in_every_order() {
    for verdicts in [
        ["violated", "error", "timeout"],
        ["error", "violated", "timeout"],
        ["timeout", "violated", "error"],
        ["violated", "timeout", "error"],
        ["timeout", "error", "violated"],
        ["error", "timeout", "violated"],
    ] {
        assert_eq!(
            all_of(verdicts.into_iter().map(|v| answer(v, "")).collect()).verdict,
            "error"
        );
    }
    assert_eq!(
        all_of(vec![answer("holds", ""), answer("holds", "")]).verdict,
        "error"
    );
    let holds = |states| Outcome {
        verdict: "holds".into(),
        states: Some(states),
        detail: String::new(),
    };
    assert_eq!(all_of(vec![holds(2), holds(3)]).verdict, "error");
    let result = all_of(vec![holds(2), holds(2)]);
    assert_eq!(result.verdict, "holds");
    assert_eq!(result.states, Some(2));
}

#[test]
fn structural_failures_are_visible_and_deadlocks_are_distinct() {
    for (actual, expected) in [
        ("Counterexample", true),
        ("Deadlock", false),
        ("Holds", false),
    ] {
        let report = json!({"jobs": [{"property": "<structural>", "actual": actual}]});
        let mut rows = vec![];
        record_types(&mut rows, &report, &answer("holds", "")).unwrap_or_else(|_| panic!("record"));
        assert_eq!(rows.len(), usize::from(expected));
        if expected {
            assert_eq!(rows[0].native.verdict, "violated");
            assert!(rows[0].judged());
            assert!(rows[0].different());
            assert_eq!(
                rows[0].why(),
                Some("the import's own type or range check fails on a reachable state")
            );
        }
    }
}
