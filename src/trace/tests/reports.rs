use super::*;

#[test]
fn human_leading_glyph_tracks_expectation_match() {
    let source = Span {
        file: "model.tal".into(),
        line: 1,
        column: 1,
        start: 0,
        end: 1,
        node: None,
    };
    let report = |matched| Report {
        stopped: None,
        jobs: vec![JobReport {
            property: "eventually".into(),
            kind: "temporal".into(),
            scenario: "main".into(),
            spec: "main".into(),
            step: false,
            source: source.clone(),
            expected: "Counterexample".into(),
            actual: Actual::Counterexample,
            matched,
            states: Some(4145),
            trace: None,
            error: None,
            reason: None,
            engine: "tlc".into(),
            bound: None,
            transitions: None,
            transitions_by_site: vec![],
            symmetry: None,
            diagnosis: None,
            depends_on: vec![],
            incomplete: None,
            dependency_note: None,
            view: None,
            index_name: None,
            index_results: vec![],
            replay: None,
        }],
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
    let human = report(true).human();
    assert!(
        human.starts_with("model.tal, spec main: 4,145 states (tlc)\n"),
        "{human}"
    );
    assert_eq!(human.matches("4,145 states").count(), 1);
    let json = report(true).json();
    assert!(json.contains("\"states\":4145"));
    assert_eq!(json.matches("\"states\":").count(), 1);
    let line = |report: Report| report.human().lines().nth(1).unwrap().to_string();
    assert!(line(report(true)).starts_with("✓ eventually has a counterexample"));
    assert!(
        line(report(false))
            .starts_with("✗ eventually: expected Counterexample, got Counterexample")
    );
    let mut bounded = report(false);
    bounded.jobs[0].actual = Actual::BoundedHolds;
    bounded.jobs[0].bound = Some(7);
    assert!(
        bounded
            .human()
            .contains("✗ eventually: expected Counterexample, found none to length 7"),
        "{}",
        bounded.human()
    );
    bounded.jobs[0].expected = "Holds".into();
    assert!(
        bounded
            .human()
            .contains("• eventually: no counterexample up to 7 steps")
    );
    bounded.jobs[0].kind = "invariant".into();
    assert!(
        bounded
            .human()
            .contains("bounded to length 7: no violation")
    );
}

#[test]
fn bounded_results_against_each_expectation() {
    use Actual::{BoundedHolds as BH, BoundedUnreachable as BU};
    let (z3, apa) = ("symbolic", "apalache");
    let cells = [
        (z3, "invariant", "Holds", BH, false),
        (apa, "invariant", "Holds", BH, false),
        (z3, "invariant", "Counterexample", BH, true),
        (apa, "invariant", "Counterexample", BH, true),
        (z3, "temporal", "Counterexample", BH, true),
        (z3, "assert", "Counterexample", BH, true),
        (apa, "invariant", "Deadlock", BH, true),
        (z3, "invariant", "Deadlock", BH, true),
        (z3, "reach", "Witness", BU, true),
        (apa, "reach", "Witness", BU, true),
        (z3, "reach", "Unreachable", BU, false),
        (apa, "reach", "Unreachable", BU, false),
    ];
    for (engine, kind, expected, actual, fails) in cells {
        let mut job = rendered_job(engine, actual.clone(), false, None, None);
        job.kind = kind.into();
        job.expected = expected.into();
        job.bound = Some(2);
        let report = rendered_report(vec![job]);
        let cell = format!("{engine} {kind} {expected} {}", actual.name());
        assert_eq!(report.matched(), !fails, "{cell}");
        let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
        let matched = &json["jobs"][0]["matched"];
        let human = report.human();
        if fails {
            assert_eq!(matched, false, "{cell}");
            let line = if engine == z3 && expected == "Deadlock" {
                "✗ safe: expected Deadlock; Z3 does not check deadlocks".to_string()
            } else {
                format!("✗ safe: expected {expected}, found none to length 2")
            };
            assert!(human.contains(&line), "{cell}: {human}");
        } else {
            assert!(matched.is_null(), "{cell}");
            assert!(human.contains("• safe: "), "{cell}: {human}");
        }
    }
}

#[test]
fn human_combines_agreeing_engine_results_and_counts() {
    let report = rendered_report(vec![
        rendered_job("tlc", Actual::Holds, true, Some(1), None),
        rendered_job("native", Actual::Holds, true, Some(1), Some(1)),
    ]);
    let human = report.human();
    assert!(
        human.starts_with("model.tal, spec main: 1 state, 1 transition (tlc and native agree)\n"),
        "{human}"
    );
    assert_eq!(human.matches("✓ safe holds").count(), 1, "{human}");
    assert!(!human.contains("holds (tlc)"), "{human}");
    assert!(!human.contains("holds (native)"), "{human}");
}

#[test]
fn human_prints_one_expected_actual_mismatch_when_engines_agree() {
    let report = rendered_report(vec![
        rendered_job("tlc", Actual::Counterexample, false, Some(1), None),
        rendered_job("native", Actual::Counterexample, false, Some(1), Some(1)),
    ]);
    let human = report.human();
    assert_eq!(
        human
            .matches("✗ safe: expected Holds, got Counterexample")
            .count(),
        1,
        "{human}"
    );
    assert!(!human.contains("tlc Counterexample, native Counterexample"));
}

#[test]
fn human_prefers_native_details_and_labels_a_differing_trace() {
    let trace = |action: &str| Trace {
        steps: vec![Step {
            index: 0,
            initial: true,
            action: Action {
                name: action.into(),
                arguments: vec![],
                source: None,
            },
            branch: None,
            changes: vec![],
            mapped: None,
            fits: None,
        }],
        end: None,
        stored: Default::default(),
    };
    let mut tlc = rendered_job("tlc", Actual::Counterexample, true, Some(1), None);
    tlc.expected = "Counterexample".into();
    tlc.trace = Some(trace("tlc_init"));
    let mut native = rendered_job("native", Actual::Counterexample, true, Some(1), Some(1));
    native.expected = "Counterexample".into();
    native.trace = Some(trace("native_init"));
    let human = rendered_report(vec![tlc, native]).human();
    assert!(human.contains("  trace (native):\n"), "{human}");
    assert!(human.contains("  0 native_init\n"), "{human}");
    assert!(!human.contains("tlc_init"), "{human}");
}

#[test]
fn human_combines_disagreeing_verdicts_on_one_failure_line() {
    let report = rendered_report(vec![
        rendered_job("tlc", Actual::Counterexample, false, Some(1), None),
        rendered_job("native", Actual::Holds, true, Some(1), Some(1)),
    ]);
    let human = report.human();
    assert_eq!(
        human
            .matches("✗ safe: tlc Counterexample, native Holds")
            .count(),
        1,
        "{human}"
    );
    assert!(!human.contains("expected Holds"), "{human}");
}

#[test]
fn human_keeps_differing_engine_counts_but_combines_the_outcome() {
    let report = rendered_report(vec![
        rendered_job("tlc", Actual::Holds, true, Some(4), None),
        rendered_job("native", Actual::Holds, true, Some(5), Some(5)),
    ]);
    let human = report.human();
    assert!(
        human.starts_with(
            "model.tal, spec main: 4 states (tlc), 5 states, 5 transitions (native)\n"
        ),
        "{human}"
    );
    assert_eq!(human.matches("✓ safe holds").count(), 1, "{human}");
}

#[test]
fn human_engine_only_result_keeps_its_suffix() {
    let mut tlc = rendered_job("tlc", Actual::ToolError, false, None, None);
    tlc.error = Some("TLC can't handle a number this big".into());
    let native = rendered_job("native", Actual::Holds, true, Some(1), Some(1));
    let mut report = rendered_report(vec![tlc, native]);
    report.comparison = Some(ComparisonSummary {
        tlc_cannot_check_count: 1,
        tlc_cannot_check: vec![ComparisonJob {
            property: "safe".into(),
            scenario: "main".into(),
            spec: "main".into(),
            reason: None,
        }],
        engines_disagree_count: 0,
        engines_disagree: vec![],
        symbolic: None,
    });
    let human = report.human();
    assert!(human.contains("✓ safe holds (native)"), "{human}");
    assert!(!human.contains("• safe: TLC cannot check"), "{human}");
    assert!(!human.contains("TLC can't handle"), "{human}");
}

#[test]
fn human_joins_three_agreeing_engine_names_grammatically() {
    let report = rendered_report(vec![
        rendered_job("tlc", Actual::Holds, true, Some(1), None),
        rendered_job("native", Actual::Holds, true, Some(1), Some(1)),
        rendered_job("z3", Actual::Holds, true, Some(1), Some(1)),
    ]);
    let human = report.human();
    assert!(
        human.starts_with(
            "model.tal, spec main: 1 state, 1 transition (tlc, native and z3 agree)\n"
        ),
        "{human}"
    );
    assert_eq!(human.matches("✓ safe holds").count(), 1, "{human}");
}

#[test]
fn human_combines_both_symbolic_results() {
    let mut symbolic = rendered_job("symbolic", Actual::BoundedHolds, false, None, None);
    symbolic.bound = Some(8);
    let mut apalache = rendered_job("apalache", Actual::BoundedHolds, false, None, None);
    apalache.bound = Some(8);
    let human = rendered_report(vec![symbolic, apalache]).human();
    assert!(
        human.starts_with(
            "model.tal, spec main: bounded to length 8 (symbolic and apalache agree)\n"
        ),
        "{human}"
    );
    assert_eq!(
        human
            .matches("• safe: bounded to length 8: no violation")
            .count(),
        1,
        "{human}"
    );
}

#[test]
fn human_keeps_both_symbolic_timeouts_inconclusive() {
    let mut symbolic = rendered_job("symbolic", Actual::BoundedHolds, false, None, None);
    symbolic.bound = Some(8);
    let mut apalache = rendered_job("apalache", Actual::Timeout, false, None, None);
    apalache.error = Some("Apalache timed out and was terminated".into());
    let mut report = rendered_report(vec![symbolic, apalache]);
    report.comparison = Some(ComparisonSummary {
        tlc_cannot_check_count: 0,
        tlc_cannot_check: vec![],
        engines_disagree_count: 0,
        engines_disagree: vec![],
        symbolic: Some(SymbolicComparison {
            definite_count: 0,
            inconclusive_count: 1,
            inconclusive: vec![ComparisonJob {
                property: "safe".into(),
                scenario: "main".into(),
                spec: "main".into(),
                reason: None,
            }],
        }),
    });
    let human = report.human();
    assert!(
        human.contains("• safe: inconclusive, got bounded to length 8: no violation (symbolic)"),
        "{human}"
    );
    assert!(
        human.contains("• safe: inconclusive, got Timeout (apalache)"),
        "{human}"
    );
    assert!(!human.contains("✗ safe:"), "{human}");
}

#[test]
fn human_prints_a_failure_beside_a_timeout() {
    let mut symbolic = rendered_job("symbolic", Actual::Counterexample, false, None, None);
    symbolic.bound = Some(8);
    let mut apalache = rendered_job("apalache", Actual::Timeout, false, None, None);
    apalache.error = Some("Apalache timed out and was terminated".into());
    let mut report = rendered_report(vec![symbolic, apalache]);
    report.comparison = Some(ComparisonSummary {
        tlc_cannot_check_count: 0,
        tlc_cannot_check: vec![],
        engines_disagree_count: 0,
        engines_disagree: vec![],
        symbolic: Some(SymbolicComparison {
            definite_count: 1,
            inconclusive_count: 1,
            inconclusive: vec![ComparisonJob {
                property: "safe".into(),
                scenario: "main".into(),
                spec: "main".into(),
                reason: None,
            }],
        }),
    });
    let human = report.human();
    assert!(
        human.contains("✗ safe: expected Holds, got Counterexample (symbolic)"),
        "{human}"
    );
    assert!(
        human.contains("• safe: inconclusive, got Timeout (apalache)"),
        "{human}"
    );
    assert!(
        human.contains("Inconclusive, an engine timed out (1): safe\n"),
        "{human}"
    );
}

#[test]
fn colored_report_adds_only_codes_and_keeps_the_columns() {
    let failed = rendered_job("native", Actual::Counterexample, false, Some(1), Some(1));
    let mut passed = rendered_job("native", Actual::Holds, true, Some(1), Some(1));
    passed.property = "a_much_longer_property_name".into();
    let report = rendered_report(vec![failed, passed]);
    let colored = report.human_colored(true);
    let mut stripped = String::new();
    let mut rest = colored.as_str();
    while let Some(start) = rest.find('\x1b') {
        stripped.push_str(&rest[..start]);
        rest = &rest[start + rest[start..].find('m').unwrap() + 1..];
    }
    stripped.push_str(rest);
    assert_eq!(stripped, report.human());
    assert!(!report.human().contains('\x1b'));
    assert!(
        colored.contains("\x1b[31mCounterexample\x1b[0m"),
        "{colored}"
    );
    assert!(colored.contains("\x1b[32m✓\x1b[0m"), "{colored}");
    assert!(
        colored.contains("\x1b[2mmodel.tal:12\x1b[0m\n"),
        "{colored}"
    );
}

#[test]
fn colored_change_marks_the_new_value() {
    let change = Change {
        path: "phase".into(),
        before: Some(Value::Atom("Waiting".into())),
        after: Value::Atom("Done".into()),
        via: None,
    };
    assert_eq!(change.human(Paint::new(false)), "phase: Waiting → Done");
    assert_eq!(
        change.human(Paint::new(true)),
        "phase: Waiting → \x1b[1mDone\x1b[0m"
    );
}
