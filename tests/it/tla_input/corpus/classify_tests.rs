use super::*;
use serde_json::json;

#[test]
fn corpus_classification_preserves_faults_and_exit_causes() {
    let same = json!({"job": "Inv", "judged": true, "equal": true,
        "tlc": {"verdict": "holds", "states": 4}});
    let diff = json!({"job": "Bad", "judged": true, "equal": false,
        "tlc": {"verdict": "violated"}});
    let unknown = json!({"job": "Stop", "judged": false, "equal": false,
        "why": "both tools stopped with an error", "places": "differ"});
    let equal = json!({"equal": true, "judged": true, "rows": [same.clone()]});
    let mixed = json!({"equal": false, "judged": false, "rows": [diff.clone(), unknown.clone()]});
    let stopped = json!({"equal": false, "judged": false, "rows": [unknown.clone()]});
    for (report, rows, code, message, text, fault, different) in [
        (Some(&equal), vec![], Some(0), "", "yes", false, false),
        (Some(&mixed), vec![], Some(1), "", "NO", false, true),
        (
            Some(&stopped),
            vec![],
            Some(1),
            "",
            "not judged: both tools stopped with an error",
            false,
            false,
        ),
        (
            None,
            vec![diff.clone(), unknown],
            None,
            "",
            "NO",
            false,
            true,
        ),
        (
            None,
            vec![diff.clone()],
            Some(2),
            "refusal after a row",
            "NO",
            false,
            true,
        ),
        (
            Some(&equal),
            vec![diff.clone()],
            Some(0),
            "",
            "NO",
            false,
            true,
        ),
        (
            None,
            vec![diff],
            Some(-1),
            "terminated with a difference",
            "the judge died: a signal",
            true,
            true,
        ),
        (
            None,
            vec![same.clone()],
            Some(-1),
            "terminated",
            "the judge died: a signal",
            true,
            false,
        ),
        (
            None,
            vec![same.clone()],
            Some(101),
            "panic detail",
            "the judge died: a panic: panic detail",
            true,
            false,
        ),
        (
            None,
            vec![same.clone()],
            Some(2),
            "unsupported construct",
            "refused: unsupported construct",
            false,
            false,
        ),
        (
            None,
            vec![same],
            None,
            "",
            "ran out of time (1 of 2 rows decided)",
            false,
            false,
        ),
    ] {
        let cell = classify(report, &rows, code, message, Some(2), None);
        assert_eq!(cell.fault, fault, "{}", cell.text);
        assert_eq!(cell.different, different, "{}", cell.text);
        assert!(cell.text.contains(text), "{}", cell.text);
    }
    assert_eq!(
        classify(Some(&stopped), &[], Some(1), "", None, None).places,
        1
    );
    for code in [Some(-1), Some(101), Some(70)] {
        let cell = classify(Some(&equal), &[], code, "died", None, None);
        assert!(cell.fault);
        assert!(!cell.equal);
    }
}

#[test]
fn invalid_tlc_results_fail_the_gate_without_counting_as_parity_differences() {
    let missing = json!({"job": "Inv", "judged": true, "equal": false,
        "tlc": {"verdict": "error", "detail": "Cannot find source file for module TLAPS"},
        "native": {"verdict": "holds", "states": 4}});
    let invalid = json!({"job": "MissingCount", "judged": true, "equal": true,
        "tlc": {"verdict": "holds", "states": null}});
    let mismatch = json!({"job": "Bad", "judged": true, "equal": false,
        "tlc": {"verdict": "holds", "states": 4}, "native": {"verdict": "holds", "states": 5}});
    let report = json!({"equal": false, "judged": true, "different": true, "rows": [missing]});
    let cell = classify(Some(&report), &[], Some(1), "", Some(1), None);
    assert!(cell.fault && !cell.different && !cell.equal);
    assert!(cell.text.contains("no TLC verdict"), "{}", cell.text);
    assert!(cell.text.contains("TLAPS"), "{}", cell.text);
    let cell = classify(Some(&report), &[invalid, mismatch], None, "", Some(3), None);
    assert!(cell.fault && cell.different && !cell.equal);
    assert!(cell.text.contains("MissingCount"), "{}", cell.text);
}

#[test]
fn tool_failures_and_missing_or_empty_reports_are_faults() {
    for (report, code, stderr, expected) in [
        (
            None,
            Some(1),
            "judge tool failure: cannot start Java/TLC: missing executable",
            "NO: the judge's tool failed: cannot start Java/TLC: missing executable",
        ),
        (None, Some(0), "", "NO: judge exit Some(0): "),
        (None, Some(1), "", "NO: judge exit Some(1): "),
        (
            Some(json!({"equal": true, "judged": true, "rows": []})),
            Some(0),
            "",
            "NO: empty judge report",
        ),
        (
            Some(json!({"equal": false, "judged": false, "rows": []})),
            Some(1),
            "",
            "NO: empty judge report",
        ),
    ] {
        let cell = classify(report.as_ref(), &[], code, stderr, Some(1), None);
        assert!(cell.fault, "{}", cell.text);
        assert!(!cell.equal, "{}", cell.text);
        assert_eq!(cell.text, expected);
    }
    let cell = classify(None, &[], Some(2), "unsupported construct", Some(1), None);
    assert_eq!(cell.text, "refused: unsupported construct");
    assert!(!cell.fault);
    let cell = classify(
        None,
        &[],
        Some(2),
        "judge tool failure: Spec.tla:1:1: unsupported construct",
        Some(1),
        None,
    );
    assert_eq!(
        cell.text,
        "refused: judge tool failure: Spec.tla:1:1: unsupported construct"
    );
    assert!(!cell.fault);
    let cell = classify(None, &[], Some(0), "", Some(1), Some("too large"));
    assert_eq!(cell.text, "not judged: too large");
    assert!(!cell.fault);
}
