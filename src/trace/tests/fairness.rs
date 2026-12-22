use super::*;

#[test]
fn env_fairness_is_a_structured_warning() {
    let path = "tests/fixtures/contracts/env_fairness.tal";
    let (checked, _) = contract(path);
    let warnings = fairness_warnings(&checked);
    assert_eq!(warnings.len(), 3);
    assert!(warnings.iter().any(|warning| {
        warning.message.contains("env action deliver")
            && warning.message.contains("through action environment")
    }));
    assert!(warnings.iter().any(|warning| {
        warning
            .message
            .contains("directly covers env action environment")
    }));
    assert!(warnings.iter().any(|warning| {
        warning
            .message
            .contains("directly covers env action deliver")
    }));
    let report = Report {
        stopped: None,
        jobs: vec![],
        warnings,
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: crate::modules::NameTable::default(),
        clauses: vec![],
    };
    assert!(
        report
            .json()
            .contains("\"warnings\":[{\"kind\":\"fairness\",\"message\":")
    );
}

#[test]
fn diagnoses_simple_stutter_with_weak_fairness_suggestion() {
    let (checked, build) = simple();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let decoder = Decoder::new(&build, &checked);
    let decoded = parse_decoded_trace(
        include_str!("../../../tests/fixtures/traces/simple-temporal.log"),
        &decoder,
    )
    .unwrap();
    let diagnosis = diagnose_liveness(
        &compilation.source,
        &checked,
        "two_workers",
        "main",
        &decoded,
    )
    .unwrap();
    assert_eq!(diagnosis.kind, "fairness_gap");
    assert!(diagnosis.actions.iter().any(|action| {
        matches!(action.name.as_str(), "observe_neighbor" | "publish_flag")
            && action.enabled_pattern == "continuous"
            && action.suggested_fairness == format!("fair {}", action.name)
    }));
    let json = serde_json::to_string(&diagnosis).unwrap();
    assert!(json.contains("\"kind\":\"fairness_gap\""), "{json}");
    assert!(
        json.contains("\"enabled_pattern\":\"continuous\""),
        "{json}"
    );
    assert!(
        diagnosis
            .human()
            .iter()
            .any(|line| line.contains("stays enabled from step 1 and never happens")),
        "{:?}",
        diagnosis.human()
    );
}

#[test]
fn diagnoses_strong_fairness_fixture_as_intermittent() {
    let path = "tests/fixtures/contracts/strong_fairness.tal";
    let (checked, _) = contract(path);
    let compilation = backend::compile(&checked, "Model").unwrap();
    let values = |open| {
        BTreeMap::from([
            ("open".into(), Value::Bool(open)),
            ("taken".into(), Value::Bool(false)),
        ])
    };
    let decoded = DecodedTrace {
        states: vec![values(false), values(true)],
        trace: Trace {
            steps: vec![
                Step {
                    index: 0,
                    initial: true,
                    action: Action {
                        name: "init".into(),
                        arguments: vec![],
                        source: None,
                    },
                    branch: None,
                    changes: vec![],
                    mapped: None,
                    fits: None,
                },
                Step {
                    index: 1,
                    initial: false,
                    action: Action {
                        name: "toggle".into(),
                        arguments: vec![],
                        source: None,
                    },
                    branch: None,
                    changes: vec![],
                    mapped: None,
                    fits: None,
                },
            ],
            end: Some(TraceEnd::Loop { step: 0 }),
            stored: Default::default(),
        },
    };
    let diagnosis =
        diagnose_liveness(&compilation.source, &checked, "weak", "weak", &decoded).unwrap();
    let take = diagnosis
        .actions
        .iter()
        .find(|action| action.name == "take")
        .unwrap();
    assert_eq!(take.enabled_pattern, "intermittent");
    assert_eq!(take.suggested_fairness, "strong fair take");
    assert!(
        diagnosis
            .human()
            .iter()
            .any(|line| line.contains("only strong fair take would rule this run out"))
    );
}

#[test]
fn synthesized_fairness_variant_reuses_the_compile_pipeline() {
    let provider = modules::FileMapProvider::new(std::collections::BTreeMap::from([
        (
            "simple.tal".into(),
            include_str!("../../../examples/public/drafts/simple.tal").into(),
        ),
        (
            "simple-fair.tal".into(),
            include_str!("../../../examples/public/drafts/simple-fair.tal").into(),
        ),
    ]))
    .unwrap();
    let project = modules::load(&provider, "simple-fair.tal").unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let assumptions = fairness_assumptions(&checked, "fair_main");
    assert_eq!(assumptions.len(), 1);
    assert_eq!(assumptions[0].text, "fair worker_progress");
    let declarations = without_fairness(
        &checked.authored_declarations,
        "fair_main",
        &assumptions[0].source,
    );
    let variant = check::check_with_names(declarations, checked.names.clone()).unwrap();
    let compilation = backend::compile(&variant, "Model").unwrap();
    assert!(!compilation.artifacts.source.contains("WF_"));
}

#[test]
fn stuttering_without_fairness_hint_names_the_spec_block() {
    let diagnosis = Diagnosis {
        kind: "no_fairness_stuttering:main".into(),
        actions: Vec::new(),
        loop_actions: Vec::new(),
    };
    assert_eq!(
        diagnosis.human(),
        vec!["spec main has no fairness; add `spec main { fair X }`"]
    );
}
