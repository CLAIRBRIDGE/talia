use super::*;

fn outcome(verdict: &str, detail: &str) -> Outcome {
    Outcome {
        verdict: verdict.into(),
        states: (verdict == "holds").then_some(2),
        detail: detail.into(),
    }
}

fn row(tlc: &str, native: &str, detail: &str) -> Row {
    Row {
        job: "Inv".into(),
        tlc: outcome(tlc, detail),
        native: outcome(native, ""),
    }
}

fn both_stop(tlc_detail: &str) -> Row {
    let mut row = row("error", "error", tlc_detail);
    row.native.detail =
        "ToolError: Talia /work/Spec.tal:20:2: reached unreachable: Spec.tla:8:3: no arm".into();
    row
}

fn judgement(rows: Vec<Row>) -> Judgement {
    Judgement {
        rows,
        judge: RELEASED,
        warnings: vec![],
    }
}

#[test]
fn a_judged_difference_wins_over_an_unjudged_row() {
    let report = judgement(vec![row("violated", "holds", ""), both_stop("stop")]);
    assert!(!report.equal());
    assert!(!report.judged());
    assert!(report.different());
    assert_eq!(report.exit_code(), 1);
    let json = report.json(Path::new("Spec.tla"));
    assert_eq!(json["different"], true);
    assert_eq!(json["judged"], false);
    assert!(
        report
            .text(Path::new("Spec.tla"))
            .ends_with("result: DIFFERENT\n")
    );
}

#[test]
fn a_tlc_error_against_a_native_result_is_different() {
    for native in ["holds", "violated", "deadlock"] {
        let row = row("error", native, "TLC exit 75: attempted to divide by zero");
        assert!(row.judged());
        assert!(row.different());
        assert_eq!(row.json()["why"], Value::Null);
    }
}

fn assert_unjudged(row: Row, why: &str) {
    assert!(!row.equal());
    assert!(!row.judged());
    assert!(!row.different());
    assert_eq!(row.why(), Some(why));
    assert_eq!(row.json()["why"], why);
    let report = judgement(vec![row]);
    assert!(report.text(Path::new("Spec.tla")).contains(why));
    assert!(
        report
            .text(Path::new("Spec.tla"))
            .ends_with("result: not judged\n")
    );
}

#[test]
fn the_row_exceptions_explain_why_they_are_not_judged() {
    assert_unjudged(
        row("error", "holds", "no judge: pinned build missing"),
        "TLC could not run: no judge",
    );
    for (tlc, native) in [("timeout", "holds"), ("holds", "timeout")] {
        assert_unjudged(row(tlc, native, ""), "a tool ran out of time");
    }
    assert_unjudged(
        row(
            "error",
            "holds",
            "TLC exit 1:\njava.lang.OutOfMemoryError: Java heap space",
        ),
        "TLC ran out of memory (OutOfMemoryError)",
    );
    assert!(row("error", "holds", "TLC exit 1: java.lang.OutOfMemoryError").different());
    assert!(
        row(
            "error",
            "holds",
            "TLC exit 1:\njava.lang.StackOverflowError"
        )
        .different()
    );
    assert_unjudged(
        both_stop("division by zero"),
        "both tools stopped with an error",
    );
    assert!(row("error", "error", "division by zero").different());
}

#[test]
fn every_integer_limit_text_requires_the_native_range_warning() {
    for detail in [
        "TLC can't handle a number this big",
        "Overflow when computing 50000*50000",
        "java.lang.NumberFormatException",
        "For input string: 2147483648",
    ] {
        let mut row = row("error", "holds", detail);
        assert!(row.different(), "{detail}");
        row.native.detail = native::OUTSIDE_TLC_RANGE.into();
        assert_unjudged(
            row,
            "TLC reached an integer limit; native warned of a value outside TLC's range",
        );
    }
}

fn clean() -> Value {
    json!({"jobs": [
        {"property": "Inv", "actual": "Holds", "states": 2, "error": null},
        {"property": "Live", "actual": "Counterexample", "error": null},
        {"property": "<structural>", "actual": "Holds", "states": 2}
    ]})
}

fn form(report: &Value) -> SharedForm {
    shared_form(
        report,
        &[("Inv".into(), "Inv".into()), ("Live".into(), "Live".into())],
    )
}

#[test]
fn shared_reuse_requires_every_selected_job_and_every_expected_name() {
    assert_eq!(form(&clean()), SharedForm::Clean);
    for actual in ["ToolError", "NotChecked", "NotRun", "unknown"] {
        let mut report = clean();
        report["jobs"][0]["actual"] = json!(actual);
        assert_eq!(form(&report), SharedForm::Isolate, "{report}");
    }
    for field in ["error", "incomplete"] {
        let mut report = clean();
        report["jobs"][0][field] = json!("stopped");
        assert_eq!(form(&report), SharedForm::Isolate);
    }
    let mut report = clean();
    report["jobs"][0]["reason"] = json!("not selected");
    assert_eq!(form(&report), SharedForm::Isolate);
    let mut report = clean();
    report["jobs"].as_array_mut().unwrap().pop();
    assert_eq!(form(&report), SharedForm::Isolate);
    let mut report = clean();
    report["jobs"][0]["property"] = json!("Other");
    assert_eq!(form(&report), SharedForm::Isolate);
    let mut report = clean();
    report["jobs"].as_array_mut().unwrap().push(json!({
        "property": "Other", "actual": "ToolError", "reason": "not selected"
    }));
    assert_eq!(form(&report), SharedForm::Clean);
    assert_eq!(form(&json!({"error": "not JSON"})), SharedForm::Isolate);
    assert_eq!(form(&json!(null)), SharedForm::Isolate);
}

#[test]
fn a_kept_tautology_cannot_hide_a_runtime_error() {
    let mut report = clean();
    report["jobs"][0]["error"] = json!(
        "the search stopped at a runtime error: stop; this result is what it found before the stop"
    );
    assert_eq!(form(&report), SharedForm::Isolate);
    report["jobs"][0]["error"] = Value::Null;
    report["jobs"][0]["reason"] = json!(crate::trace::SEARCH_STOPPED_REASON);
    assert_eq!(form(&report), SharedForm::Isolate);
}

#[test]
fn timeout_only_keeps_decisions_without_a_second_run() {
    let mut report = clean();
    report["jobs"][0]["actual"] = json!("Timeout");
    report["jobs"][0]["error"] = json!("native exploration timed out");
    assert_eq!(form(&report), SharedForm::Timeout);
    assert_eq!(shared_job(&report, "Inv", true).verdict, "timeout");
    assert_eq!(shared_job(&report, "Missing", true).verdict, "timeout");
    assert_eq!(shared_job(&report, "Live", true).verdict, "violated");
    report["jobs"][1]["error"] = json!("the search stopped at a runtime error: stop");
    assert_eq!(form(&report), SharedForm::Isolate);
    let killed = native::parse_native(None, &report.to_string(), "");
    assert_eq!(form(&killed), SharedForm::Isolate);
    assert_eq!(form(&json!({"timeout": true})), SharedForm::Timeout);
}

#[test]
fn the_integer_exception_reads_the_warning_kind() {
    let mut report = clean();
    report["warnings"] = json!([{"kind": "outside_tlc_range", "message": "range"}]);
    let native = native_job(&report, "Inv");
    assert!(native.detail.contains(native::OUTSIDE_TLC_RANGE));
    report["warnings"][0]["kind"] = json!("other");
    assert!(
        !native_job(&report, "Inv")
            .detail
            .contains(native::OUTSIDE_TLC_RANGE)
    );
}

#[test]
fn native_output_requires_a_normal_exit_and_json() {
    let output = clean().to_string();
    assert_eq!(
        form(&native::parse_native(Some(1), &output, "")),
        SharedForm::Clean
    );
    assert_eq!(
        form(&native::parse_native(Some(-1), &output, "")),
        SharedForm::Isolate
    );
    assert_eq!(
        form(&native::parse_native(None, &output, "")),
        SharedForm::Timeout
    );
    assert_eq!(
        form(&native::parse_native(Some(0), "not JSON", "")),
        SharedForm::Isolate
    );
}

#[test]
fn a_split_property_keeps_a_decided_violation_after_timeout() {
    for parts in [
        vec![outcome("timeout", ""), outcome("violated", "")],
        vec![outcome("violated", ""), outcome("timeout", "")],
    ] {
        assert_eq!(all_of(parts).verdict, "violated");
    }
    assert_eq!(
        all_of(vec![outcome("holds", ""), outcome("timeout", "")]).verdict,
        "timeout"
    );
}
