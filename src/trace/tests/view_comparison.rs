use super::*;

#[test]
fn a_disagreement_under_a_view_names_its_cause() {
    let job = |engine: &str, actual: Actual, view: Option<ViewMark>| JobReport {
        property: "live".into(),
        kind: "temporal".into(),
        scenario: "main".into(),
        spec: "main".into(),
        step: false,
        source: Span {
            file: "view.tal".into(),
            line: 1,
            column: 1,
            start: 0,
            end: 1,
            node: None,
        },
        expected: "Holds".into(),
        matched: actual == Actual::Holds,
        actual,
        states: Some(4),
        trace: None,
        error: None,
        reason: None,
        engine: engine.into(),
        bound: None,
        transitions: None,
        transitions_by_site: vec![],
        diagnosis: None,
        depends_on: vec![],
        incomplete: None,
        dependency_note: None,
        symmetry: None,
        view,
        index_name: None,
        index_results: vec![],
        replay: None,
    };
    let report = |job| Report {
        stopped: None,
        jobs: vec![job],
        warnings: vec![],
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: crate::modules::NameTable::default(),
        clauses: vec![],
    };
    let mark = |state, tlc_rule: Option<&str>| ViewMark {
        name: "shown".into(),
        state,
        applied: true,
        conditional: None,
        reason: None,
        witness: None,
        accepted: false,
        verdict_matched: false,
        tlc_rule: tlc_rule.map(str::to_string),
    };
    let tlc = report(job("tlc", Actual::Holds, None));
    let copied = report(job(
        "native",
        Actual::Holds,
        Some(mark(ViewState::Unknown, Some("x"))),
    ));
    let (matched, comparison) = compare_tlc_native(&tlc, &copied);
    assert!(matched);
    assert_eq!(comparison.engines_disagree_count, 0);
    let native = report(job(
        "native",
        Actual::Counterexample,
        Some(mark(
            ViewState::Unknown,
            Some("back_a and back_b reach one view value"),
        )),
    ));
    let (matched, comparison) = compare_tlc_native(&tlc, &native);
    assert!(!matched);
    let reason = comparison.engines_disagree[0].reason.clone().unwrap();
    assert!(reason.starts_with(DIFFERS_BY_TLC_VIEW_RULE), "{reason}");
    let mut combined = tlc.clone();
    combined.comparison = Some(comparison);
    assert!(combined.human().contains(&format!(
        "engines disagree: live: {DIFFERS_BY_TLC_VIEW_RULE}: back_a and back_b"
    )));
    let native = report(job(
        "native",
        Actual::ToolError,
        Some(mark(ViewState::ProvedUnsafe, None)),
    ));
    let (matched, comparison) = compare_tlc_native(&tlc, &native);
    assert!(!matched);
    let reason = comparison.engines_disagree[0].reason.clone().unwrap();
    assert_eq!(reason, format!("{NATIVE_FINDS_UNSAFE_VIEW} shown"));
    let plain = report(job("native", Actual::Counterexample, None));
    let (_, comparison) = compare_tlc_native(&tlc, &plain);
    assert_eq!(comparison.engines_disagree[0].reason, None);
}
