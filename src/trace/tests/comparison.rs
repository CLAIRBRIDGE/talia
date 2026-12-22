use super::*;

#[test]
fn tlc_integer_limit_is_not_a_disagreement_only_with_native_warning() {
    let source = Span {
        file: "integer.tal".into(),
        line: 2,
        column: 16,
        start: 10,
        end: 20,
        node: None,
    };
    let job = |engine: &str, actual: Actual, matched: bool, error: Option<&str>| JobReport {
        property: "<structural>".into(),
        kind: "structural".into(),
        scenario: "main".into(),
        spec: "main".into(),
        step: false,
        source: source.clone(),
        expected: "Holds".into(),
        actual,
        matched,
        states: None,
        trace: None,
        error: error.map(str::to_string),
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
        view: None,
        index_name: None,
        index_results: vec![],
        replay: None,
    };
    let tlc = Report {
        stopped: None,
        jobs: vec![job(
            "tlc",
            Actual::ToolError,
            false,
            Some("TLC can't handle a number this big"),
        )],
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
    let mut native = Report {
        stopped: None,
        jobs: vec![job("native", Actual::Holds, true, None)],
        warnings: vec![Warning {
            kind: WarningKind::OutsideTlcRange,
            message: "values exceed TLC's 32-bit range; TLC cannot cross-check this model".into(),
            source,
            value: Some(Value::Int("3000000000".into())),
            places: Vec::new(),
            trace: None,
        }],
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: crate::modules::NameTable::default(),
        clauses: vec![],
    };
    let (matched, comparison) = compare_tlc_native(&tlc, &native);
    assert!(matched);
    assert_eq!(comparison.tlc_cannot_check_count, 1);
    assert_eq!(comparison.tlc_cannot_check[0].property, "<structural>");
    assert_eq!(comparison.engines_disagree_count, 0);

    native.warnings.clear();
    let (matched, comparison) = compare_tlc_native(&tlc, &native);
    assert!(!matched);
    assert_eq!(comparison.tlc_cannot_check_count, 0);
    assert_eq!(comparison.engines_disagree_count, 1);
    assert_eq!(comparison.engines_disagree[0].property, "<structural>");
    let mut combined = tlc.clone();
    combined.jobs.extend(native.jobs.clone());
    combined.comparison = Some(comparison);
    assert!(
        combined
            .human()
            .contains("engines disagree: types and ranges\n")
    );
    assert!(combined.json().contains(
            "\"engines_disagree\":[{\"property\":\"<structural>\",\"scenario\":\"main\",\"spec\":\"main\"}]"
        ));
}

#[test]
fn symbolic_apalache_timeout_is_inconclusive_and_needs_a_definite_pair() {
    let job = |engine: &str, property: &str, actual: Actual| JobReport {
        property: property.into(),
        kind: "invariant".into(),
        scenario: "main".into(),
        spec: "main".into(),
        step: false,
        source: Span {
            file: "model.tal".into(),
            line: 1,
            column: 1,
            start: 0,
            end: 1,
            node: None,
        },
        expected: "Holds".into(),
        matched: false,
        actual,
        states: None,
        trace: None,
        error: None,
        reason: None,
        engine: engine.into(),
        bound: Some(8),
        transitions: None,
        transitions_by_site: vec![],
        diagnosis: None,
        depends_on: vec![],
        incomplete: None,
        dependency_note: None,
        symmetry: None,
        view: None,
        index_name: None,
        index_results: vec![],
        replay: None,
    };
    let report = |jobs| Report {
        stopped: None,
        jobs,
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
    let symbolic = report(vec![
        job("symbolic", "slow", Actual::BoundedHolds),
        job("symbolic", "safe", Actual::BoundedHolds),
    ]);
    let apalache = report(vec![
        job("apalache", "slow", Actual::Timeout),
        job("apalache", "safe", Actual::BoundedHolds),
    ]);
    let (matched, comparison) = compare_symbolic_apalache(&symbolic, &apalache);
    assert!(matched);
    let summary = comparison.symbolic.clone().unwrap();
    assert_eq!(summary.definite_count, 1);
    assert_eq!(summary.inconclusive_count, 1);
    assert_eq!(summary.inconclusive[0].property, "slow");
    let mut combined = symbolic.clone();
    combined.jobs.extend(apalache.jobs.clone());
    combined.comparison = Some(comparison);
    assert!(combined.json().contains(
            "\"comparison\":{\"definite_count\":1,\"inconclusive_count\":1,\"inconclusive\":[{\"property\":\"slow\""
        ));
    assert!(
        combined
            .human()
            .contains("Inconclusive, an engine timed out (1): slow\n")
    );

    let (matched, comparison) = compare_symbolic_apalache(
        &report(vec![job("symbolic", "slow", Actual::BoundedHolds)]),
        &report(vec![job("apalache", "slow", Actual::Timeout)]),
    );
    assert!(!matched);
    assert_eq!(comparison.symbolic.unwrap().inconclusive_count, 1);

    let (matched, _) = compare_symbolic_apalache(
        &report(vec![job("symbolic", "safe", Actual::BoundedHolds)]),
        &report(vec![job("apalache", "safe", Actual::BoundedUnreachable)]),
    );
    assert!(!matched);

    let temporal = |engine: &str, actual: Actual| JobReport {
        kind: "temporal".into(),
        ..job(engine, "live", actual)
    };
    let (matched, comparison) = compare_symbolic_apalache(
        &report(vec![
            job("symbolic", "safe", Actual::BoundedHolds),
            temporal("symbolic", Actual::Counterexample),
        ]),
        &report(vec![
            job("apalache", "safe", Actual::BoundedHolds),
            temporal("apalache", Actual::NotChecked),
        ]),
    );
    assert!(!matched);
    assert_eq!(comparison.symbolic.unwrap().definite_count, 1);
    let expected_lasso = JobReport {
        expected: "Counterexample".into(),
        matched: true,
        ..temporal("symbolic", Actual::Counterexample)
    };
    let (matched, comparison) = compare_symbolic_apalache(
        &report(vec![
            job("symbolic", "safe", Actual::BoundedHolds),
            expected_lasso,
        ]),
        &report(vec![
            job("apalache", "safe", Actual::BoundedHolds),
            temporal("apalache", Actual::NotChecked),
        ]),
    );
    assert!(matched);
    assert_eq!(comparison.symbolic.unwrap().definite_count, 1);
}

fn table_job(engine: &str, property: &str, class: char) -> JobReport {
    let (kind, step, actual) = match class {
        'M' => ("invariant", false, Actual::BoundedHolds),
        'F' => ("invariant", false, Actual::Counterexample),
        'T' => ("invariant", false, Actual::Timeout),
        'E' => ("invariant", false, Actual::ToolError),
        'U' => ("temporal", false, Actual::NotChecked),
        'N' => ("invariant", true, Actual::NotChecked),
        'D' => ("invariant", false, Actual::Deadlock),
        _ => unreachable!(),
    };
    JobReport {
        property: property.into(),
        kind: kind.into(),
        scenario: "main".into(),
        spec: "main".into(),
        step,
        source: Span {
            file: "model.tal".into(),
            line: 1,
            column: 1,
            start: 0,
            end: 1,
            node: None,
        },
        expected: "Holds".into(),
        matched: false,
        actual,
        states: None,
        trace: None,
        error: None,
        reason: None,
        engine: engine.into(),
        bound: Some(8),
        transitions: None,
        transitions_by_site: vec![],
        diagnosis: None,
        depends_on: vec![],
        incomplete: None,
        dependency_note: None,
        symmetry: None,
        view: None,
        index_name: None,
        index_results: vec![],
        replay: None,
    }
}

fn table_report(jobs: Vec<JobReport>) -> Report {
    Report {
        stopped: None,
        jobs,
        warnings: vec![],
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: crate::modules::NameTable::default(),
        clauses: vec![],
    }
}

#[test]
fn symbolic_apalache_decision_table() {
    let passes_with_clean_pair = ["MM", "MT", "MU", "TM", "TT", "TU", "TN"];
    let mut checked = 0;
    for left in ['M', 'F', 'T', 'E'] {
        for right in ['M', 'F', 'T', 'E', 'U', 'N', 'D'] {
            let row = format!("{left}{right}");
            let apalache = table_job("apalache", "row", right);
            let z3 = JobReport {
                kind: apalache.kind.clone(),
                step: apalache.step,
                ..table_job("symbolic", "row", left)
            };
            let inconclusive = left == 'T' || right == 'T';
            let definite = !inconclusive && right != 'U' && right != 'D';
            let clean = |engine| table_job(engine, "clean", 'M');
            let (matched, comparison) = compare_symbolic_apalache(
                &table_report(vec![z3.clone(), clean("symbolic")]),
                &table_report(vec![apalache.clone(), clean("apalache")]),
            );
            let summary = comparison.symbolic.unwrap();
            assert_eq!(
                matched,
                passes_with_clean_pair.contains(&row.as_str()),
                "{row} beside a clean pair"
            );
            assert_eq!(summary.definite_count, 1 + usize::from(definite), "{row}");
            assert_eq!(
                summary.inconclusive_count,
                usize::from(inconclusive),
                "{row}"
            );
            let (alone, _) =
                compare_symbolic_apalache(&table_report(vec![z3]), &table_report(vec![apalache]));
            assert_eq!(alone, row == "MM", "{row} alone");
            checked += 1;
        }
    }
    assert_eq!(checked, 28);
    let expect_deadlock = |engine, class, matched| JobReport {
        expected: "Deadlock".into(),
        matched,
        ..table_job(engine, "stuck", class)
    };
    let clean = |engine| table_job(engine, "clean", 'M');
    let (matched, comparison) = compare_symbolic_apalache(
        &table_report(vec![
            expect_deadlock("symbolic", 'M', false),
            clean("symbolic"),
        ]),
        &table_report(vec![
            expect_deadlock("apalache", 'D', true),
            clean("apalache"),
        ]),
    );
    assert!(!matched);
    let summary = comparison.symbolic.unwrap();
    assert_eq!(summary.definite_count, 1);
    assert_eq!(summary.inconclusive_count, 0);
    let (matched, _) = compare_symbolic_apalache(
        &table_report(vec![
            expect_deadlock("symbolic", 'F', false),
            clean("symbolic"),
        ]),
        &table_report(vec![
            expect_deadlock("apalache", 'D', true),
            clean("apalache"),
        ]),
    );
    assert!(!matched);
}

#[test]
fn parity_fails_every_side_against_its_expect() {
    let side = |engine: &str, actual: Actual, matched: bool, error: Option<&str>| JobReport {
        error: error.map(str::to_string),
        matched,
        actual,
        bound: None,
        ..table_job(engine, "safe", 'M')
    };
    let failed = |engine| side(engine, Actual::Counterexample, false, None);
    let timed_out = |engine| side(engine, Actual::Timeout, false, None);
    let (matched, comparison) = compare_tlc_native(
        &table_report(vec![timed_out("tlc")]),
        &table_report(vec![failed("native")]),
    );
    assert!(!matched);
    assert_eq!(comparison.engines_disagree_count, 1);
    let (matched, _) = compare_tlc_native(
        &table_report(vec![failed("tlc")]),
        &table_report(vec![timed_out("native")]),
    );
    assert!(!matched);
    let expected = |engine| JobReport {
        expected: "Counterexample".into(),
        matched: true,
        ..failed(engine)
    };
    let (matched, _) = compare_tlc_native(
        &table_report(vec![timed_out("tlc")]),
        &table_report(vec![expected("native")]),
    );
    assert!(!matched);
    let limit = side(
        "tlc",
        Actual::ToolError,
        false,
        Some("TLC can't handle a number this big"),
    );
    let mut native = table_report(vec![failed("native")]);
    native.warnings.push(Warning {
        kind: WarningKind::OutsideTlcRange,
        message: "values exceed TLC's 32-bit range".into(),
        source: limit.source.clone(),
        value: None,
        places: Vec::new(),
        trace: None,
    });
    let (matched, comparison) = compare_tlc_native(&table_report(vec![limit]), &native);
    assert!(!matched);
    assert_eq!(comparison.tlc_cannot_check_count, 1);
    assert_eq!(comparison.engines_disagree_count, 0);
}

#[test]
fn symbolic_apalache_bounded_miss_fails_its_expect() {
    let missed = |engine: &str| JobReport {
        expected: "Counterexample".into(),
        ..table_job(engine, "row", 'M')
    };
    let clean = |engine| table_job(engine, "clean", 'M');
    let (matched, comparison) = compare_symbolic_apalache(
        &table_report(vec![missed("symbolic"), clean("symbolic")]),
        &table_report(vec![missed("apalache"), clean("apalache")]),
    );
    assert!(!matched);
    let summary = comparison.symbolic.unwrap();
    assert_eq!(summary.definite_count, 2);
    assert_eq!(summary.inconclusive_count, 0);
    let (matched, comparison) = compare_symbolic_apalache(
        &table_report(vec![missed("symbolic"), clean("symbolic")]),
        &table_report(vec![table_job("apalache", "row", 'T'), clean("apalache")]),
    );
    assert!(!matched);
    let mut report = table_report(vec![missed("symbolic"), table_job("apalache", "row", 'T')]);
    report.comparison = Some(comparison);
    let human = report.human();
    assert!(
        human.contains("✗ row: expected Counterexample, found none to length 8 (symbolic)"),
        "{human}"
    );
    let (matched, _) = compare_symbolic_apalache(
        &table_report(vec![table_job("symbolic", "row", 'M'), clean("symbolic")]),
        &table_report(vec![table_job("apalache", "row", 'M'), clean("apalache")]),
    );
    assert!(matched);
}
