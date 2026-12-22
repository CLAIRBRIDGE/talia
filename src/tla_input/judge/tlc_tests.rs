use super::*;
use crate::tla_input::judge::Row;

#[test]
fn memory_reports_require_diagnostic_line_starts() {
    for diagnostic in [
        "java.lang.OutOfMemoryError: Java heap space",
        "Exception in thread \"main\" java.lang.OutOfMemoryError: Java heap space",
        "Error: Java ran out of memory.  Running Java with a larger memory allocation",
        "Error: Java ran out of memory during liveness checking.  Running Java with a larger memory",
        "Error: Out Of Memory. There are probably too many initial states.",
    ] {
        assert!(memory_report(diagnostic), "{diagnostic}");
        let outcome = parse(Some(1), None, diagnostic, "");
        assert!(memory_report(&outcome.detail), "{outcome:?}");
    }
    for printed in [
        "/\\ text = \"java.lang.OutOfMemoryError: Java heap space\"",
        "Error: Assert failed: java.lang.OutOfMemoryError: Java heap space",
        "\"OutOfMemoryError\"",
        "Error: Assert failed: Exception in thread \"main\" java.lang.OutOfMemoryError: heap",
        "prefix java.lang.OutOfMemoryError: heap",
        "java.lang.StackOverflowError",
    ] {
        assert!(!memory_report(printed), "{printed}");
        assert!(!memory_report(&parse(Some(75), None, printed, "").detail));
    }
}

#[test]
fn a_tlc_signal_is_not_judged() {
    let row = Row {
        job: "Inv".into(),
        tlc: parse(Some(-1), None, "", ""),
        native: Outcome {
            verdict: "holds".into(),
            states: Some(2),
            detail: String::new(),
        },
    };
    assert!(!row.judged());
    assert!(!row.different());
    assert_eq!(row.why(), Some("TLC was ended by a signal"));
}
