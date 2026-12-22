use super::*;

fn span(line: usize) -> Span {
    Span {
        file: "model.tal".into(),
        line,
        column: 1,
        start: 0,
        end: 1,
        node: None,
    }
}

fn step(index: usize, name: &str, changes: Vec<Change>) -> Step {
    Step {
        index,
        initial: index == 0,
        action: Action {
            name: name.into(),
            arguments: vec![],
            source: (index > 0).then(|| span(20)),
        },
        branch: None,
        changes,
        mapped: None,
        fits: None,
    }
}

fn lasso(end: TraceEnd) -> Trace {
    let change = |before: Option<&str>, after: &str| Change {
        path: "phase".into(),
        before: before.map(|value| Value::Atom(value.into())),
        after: Value::Atom(after.into()),
        via: None,
    };
    Trace {
        steps: vec![
            step(0, "init", vec![change(None, "Idle")]),
            step(1, "start", vec![change(Some("Idle"), "Busy")]),
        ],
        end: Some(end),
        stored: Default::default(),
    }
}

fn dependency(meaning: &str) -> FairnessDependency {
    FairnessDependency {
        text: "fair start".into(),
        source: span(30),
        meaning: meaning.into(),
    }
}

fn whole_report() -> Report {
    let mut lasso_job = rendered_job("native", Actual::Counterexample, false, Some(3), Some(4));
    lasso_job.property = "progress".into();
    lasso_job.kind = "temporal".into();
    lasso_job.expected = "Holds".into();
    lasso_job.trace = Some(lasso(TraceEnd::Loop { step: 1 }));
    lasso_job.diagnosis = Some(Diagnosis {
        kind: "no_fairness_stuttering:main".into(),
        actions: vec![],
        loop_actions: vec![],
    });
    let mut stutter_job = rendered_job("native", Actual::Counterexample, false, Some(3), Some(4));
    stutter_job.property = "finishes".into();
    stutter_job.kind = "temporal".into();
    stutter_job.trace = Some(lasso(TraceEnd::Stuttering { step: 1 }));
    let mut fair_job = rendered_job("native", Actual::Holds, true, Some(3), Some(4));
    fair_job.property = "eventually_done".into();
    fair_job.kind = "temporal".into();
    fair_job.depends_on = vec![dependency("start runs whenever it can"), dependency("")];
    let mut report = rendered_report(vec![lasso_job, stutter_job, fair_job]);
    report.warnings = vec![Warning {
        kind: WarningKind::UnusedScenario,
        message: "scenario spare is not run by any spec\nhelp: run it from a spec or delete it"
            .into(),
        source: span(40),
        value: None,
        places: vec![],
        trace: None,
    }];
    report
}

#[test]
fn with_colour_off_the_whole_report_is_the_report_before_the_colours() {
    let human = whole_report().human();
    assert!(
        human.contains("warning: ") && human.contains("  diagnosis: "),
        "{human}"
    );
    assert!(
        human.contains("↺ loops to step 1") && human.contains("↺ stutters forever from step 1"),
        "{human}"
    );
    assert!(
        human.contains("holds only because of fair start (start runs whenever it can)"),
        "{human}"
    );
    assert_eq!(human, include_str!("fixtures/colours-report.txt"));
    assert_eq!(whole_report().human_colored(false), human);
    assert_eq!(
        whole_report().human_colored(true),
        include_str!("fixtures/colours-report.ansi")
    );
}

#[test]
fn the_warning_prefix_is_coloured_and_nothing_else_of_its_line() {
    let coloured = whole_report().human_colored(true);
    let line = coloured
        .lines()
        .find(|line| line.contains("spare"))
        .unwrap();
    assert_eq!(
        line,
        "\x1b[33mwarning:\x1b[0m scenario spare is not run by any spec \x1b[2m(model.tal:40)\x1b[0m"
    );
    let plain = whole_report().human();
    assert_eq!(
        plain.lines().find(|line| line.contains("spare")).unwrap(),
        "warning: scenario spare is not run by any spec (model.tal:40)"
    );
}

#[test]
fn the_diagnosis_prefix_is_coloured_and_nothing_else_of_its_line() {
    let coloured = whole_report().human_colored(true);
    let line = coloured
        .lines()
        .find(|line| line.contains("diagnosis:"))
        .unwrap();
    assert_eq!(
        line,
        "  \x1b[33mdiagnosis:\x1b[0m spec main has no fairness; add `spec main { fair X }`"
    );
    let plain = whole_report().human();
    assert_eq!(
        plain
            .lines()
            .find(|line| line.contains("diagnosis:"))
            .unwrap(),
        "  diagnosis: spec main has no fairness; add `spec main { fair X }`"
    );
}

#[test]
fn the_loop_markers_are_red_without_their_indent() {
    let coloured = whole_report().human_colored(true);
    let loops = coloured
        .lines()
        .find(|line| line.contains("loops to step"))
        .unwrap();
    assert_eq!(loops, "  \x1b[31m↺ loops to step 1\x1b[0m");
    let stutters = coloured
        .lines()
        .find(|line| line.contains("stutters forever"))
        .unwrap();
    assert_eq!(stutters, "  \x1b[31m↺ stutters forever from step 1\x1b[0m");
    let plain = whole_report().human();
    assert!(plain.lines().any(|line| line == "  ↺ loops to step 1"));
    assert!(
        plain
            .lines()
            .any(|line| line == "  ↺ stutters forever from step 1")
    );
}

#[test]
fn the_fairness_dependency_has_a_passing_prefix_a_bold_clause_and_a_dim_meaning() {
    let paint = Paint::new(true);
    assert_eq!(
        dependency("start runs whenever it can").human_painted(paint),
        "\x1b[32mholds only because of\x1b[0m \x1b[1mfair start\x1b[0m \x1b[2m(start runs whenever it can)\x1b[0m"
    );
    assert_eq!(
        dependency("").human_painted(paint),
        "\x1b[32mholds only because of\x1b[0m \x1b[1mfair start\x1b[0m"
    );
    for meaning in ["start runs whenever it can", ""] {
        assert_eq!(
            dependency(meaning).human_painted(Paint::new(false)),
            dependency(meaning).human()
        );
    }
    let coloured = whole_report().human_colored(true);
    let line = coloured
        .lines()
        .find(|line| line.contains("whenever"))
        .unwrap();
    assert_eq!(
        line,
        "  \x1b[32mholds only because of\x1b[0m \x1b[1mfair start\x1b[0m \x1b[2m(start runs whenever it can)\x1b[0m, \x1b[2mmodel.tal:30\x1b[0m"
    );
}

fn extra_report() -> Report {
    let mut job = rendered_job("native", Actual::Counterexample, false, Some(3), Some(4));
    job.property = "safe".into();
    job.kind = "invariant".into();
    job.expected = "Holds".into();
    job.trace = Some(Trace {
        steps: vec![step(0, "init", vec![]), step(1, "bump", vec![])],
        end: None,
        stored: Default::default(),
    });
    job.replay = Some(ReplayMark {
        checked: true,
        steps: 1,
        fault: None,
        end: ReplayEnd::Invariant,
        inductive: false,
        path: Some(true),
        property: Some(true),
        fairness: None,
        not_checked: None,
        loop_step: None,
    });
    let mut report = rendered_report(vec![job]);
    report.clauses = vec![
        "full states, no fingerprints: spec main checks liveness, which reads every state again"
            .into(),
        "constraint bounded: 12 states not expanded".into(),
    ];
    let mut wide_span = span(14);
    wide_span.column = 5;
    report.warnings = vec![
        Warning {
            kind: WarningKind::OutsideTlcRange,
            message: String::new(),
            source: wide_span,
            value: Some(Value::Int("3000000000".into())),
            places: vec![],
            trace: None,
        },
        crate::trace::fingerprint_note::FingerprintReference {
            states: 120,
            max_state_bytes: 32,
            field_blocks: 0,
            incomplete: false,
            classification: false,
        }
        .warning(span(1)),
    ];
    report
}

#[test]
fn extra_colour_fixture_matches_replay_range_and_collision_lines() {
    let report = extra_report();
    assert_eq!(report.human(), include_str!("fixtures/colours-extra.txt"));
    assert_eq!(
        report.human_colored(true),
        include_str!("fixtures/colours-extra.ansi")
    );
}
