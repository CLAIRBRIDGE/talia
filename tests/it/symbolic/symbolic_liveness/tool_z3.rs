use super::*;

#[test]
fn temporal_replay_z3_lassos_when_available() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "temporal_replay_z3_lassos_when_available",
    ) {
        return;
    }
    let (checked, compilation) = compile_files(&["tests/fixtures/liveness/ring.tal"]);
    let pairs = both(&checked, &compilation, 3);
    assert_agrees("ring replay", &pairs, 3);
    assert!(
        pairs
            .iter()
            .any(|(_, job)| job.actual == Actual::Counterexample)
    );
}

#[test]
fn z3_lasso_search_agrees_with_native_liveness_on_the_fixtures() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_lasso_search_agrees_with_native_liveness_on_the_fixtures",
    ) {
        return;
    }
    let cases: &[&[&str]] = &[
        &[
            "examples/public/drafts/simple.tal",
            "examples/public/drafts/simple-execution.tal",
        ],
        &[
            "examples/public/drafts/simple.tal",
            "examples/public/drafts/simple-fair.tal",
        ],
        &[
            "examples/public/drafts/handshake.tal",
            "examples/public/drafts/handshake-execution.tal",
        ],
        &["tests/fixtures/contracts/allow_stuttering.tal"],
        &["tests/fixtures/contracts/env_fairness.tal"],
        &["tests/fixtures/contracts/fair_instance_choice.tal"],
        &["tests/fixtures/contracts/fairness_report.tal"],
        &["tests/fixtures/contracts/fairness_scope.tal"],
        &["tests/fixtures/contracts/implied_main.tal"],
        &["tests/fixtures/contracts/local_empty_types.tal"],
        &["tests/fixtures/contracts/spec_clauses.tal"],
        &["tests/fixtures/contracts/spec_expectations.tal"],
        &["tests/fixtures/contracts/strong_fairness.tal"],
        &["tests/fixtures/contracts/temporal_equality.tal"],
        &["tests/fixtures/constraints/state.tal"],
        &["tests/fixtures/liveness/constraint.tal"],
        &["tests/fixtures/liveness/ring.tal"],
        &["tests/fixtures/liveness/strong_frame.tal"],
    ];
    for paths in cases {
        let (checked, compilation) = compile_files(paths);
        assert_agrees(
            &paths.join(" + "),
            &both(&checked, &compilation, LENGTH),
            LENGTH,
        );
    }

    let blocks = tutorial_blocks();
    let (checked, compilation) = compile_sources(&[
        ("orders.tal".into(), blocks[0].clone()),
        (
            "orders-run.tal".into(),
            format!("{}\n{}", blocks[1], blocks[2]),
        ),
    ]);
    let pairs = both(&checked, &compilation, LENGTH);
    assert_agrees("tutorial orders", &pairs, LENGTH);
    assert_eq!(
        outcome(&pairs, "paid_orders_leave_paid", "two_orders").actual,
        Actual::Counterexample
    );
    assert_eq!(
        outcome(&pairs, "paid_orders_leave_paid", "two_orders_fair").actual,
        Actual::BoundedHolds
    );
}

#[test]
fn z3_fairness_rules_out_the_runs_it_should() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_fairness_rules_out_the_runs_it_should",
    ) {
        return;
    }
    let (checked, compilation) = compile_files(&[
        "examples/public/drafts/simple.tal",
        "examples/public/drafts/simple-execution.tal",
    ]);
    let unfair = both(&checked, &compilation, LENGTH);
    let job = outcome(&unfair, "everyone_eventually_finishes", "main");
    assert_eq!(job.actual, Actual::Counterexample);
    assert!(matches!(
        job.trace.as_ref().unwrap().end,
        Some(TraceEnd::Stuttering { .. })
    ));
    let (checked, compilation) = compile_files(&[
        "examples/public/drafts/simple.tal",
        "examples/public/drafts/simple-fair.tal",
    ]);
    let fair = both(&checked, &compilation, LENGTH);
    assert!(
        fair.iter()
            .filter(|(native, _)| native.property == "everyone_eventually_finishes")
            .all(|(_, z3)| z3.actual == Actual::BoundedHolds)
    );

    let (checked, compilation) = compile_files(&["tests/fixtures/contracts/fairness_scope.tal"]);
    let scope = both(&checked, &compilation, LENGTH);
    assert_eq!(
        outcome(&scope, "every_instance_runs", "per_instance").actual,
        Actual::BoundedHolds
    );
    assert_eq!(
        outcome(&scope, "every_instance_runs", "whole_branch").actual,
        Actual::Counterexample
    );
    assert_eq!(
        outcome(&scope, "every_instance_runs", "one_instance").actual,
        Actual::Counterexample
    );

    let (checked, compilation) = compile_files(&["tests/fixtures/liveness/constraint.tal"]);
    let constrained = both(&checked, &compilation, LENGTH);
    assert_eq!(
        outcome(&constrained, "reaches_two", "main").actual,
        Actual::BoundedHolds
    );
    let stopped = outcome(&constrained, "reaches_three", "main");
    assert_eq!(stopped.actual, Actual::BoundedHolds);
    assert!(stopped.trace.is_none());
}

#[test]
fn z3_strong_fairness_and_fairness_frames_match_native() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_strong_fairness_and_fairness_frames_match_native",
    ) {
        return;
    }
    let (checked, compilation) = compile_files(&["tests/fixtures/contracts/strong_fairness.tal"]);
    let strong = both(&checked, &compilation, LENGTH);
    assert_eq!(
        outcome(&strong, "eventually_taken", "weak").actual,
        Actual::Counterexample
    );
    assert_eq!(
        outcome(&strong, "eventually_taken", "strong").actual,
        Actual::BoundedHolds
    );

    let (checked, compilation) = compile_files(&["tests/fixtures/contracts/spec_clauses.tal"]);
    let frames = both(&checked, &compilation, LENGTH);
    assert_eq!(
        outcome(&frames, "eventually_progress", "full").actual,
        Actual::Counterexample
    );
    assert_eq!(
        outcome(&frames, "eventually_progress", "subset").actual,
        Actual::BoundedHolds
    );

    let (checked, compilation) = compile_files(&["tests/fixtures/liveness/strong_frame.tal"]);
    let both_kinds = both(&checked, &compilation, LENGTH);
    assert_eq!(
        outcome(&both_kinds, "eventually_taken", "strong_any_step").actual,
        Actual::Counterexample
    );
    assert_eq!(
        outcome(&both_kinds, "eventually_taken", "strong_on_taken").actual,
        Actual::BoundedHolds
    );
    assert_eq!(
        outcome(&both_kinds, "eventually_taken", "weak_on_taken").actual,
        Actual::Counterexample
    );

    let (checked, compilation) = compile_files(&["tests/fixtures/contracts/implied_main.tal"]);
    let implied = both(&checked, &compilation, LENGTH);
    let (native, z3) = &implied[0];
    assert_eq!(z3.actual, Actual::Counterexample);
    assert_eq!(z3.diagnosis, native.diagnosis);
    assert_eq!(
        z3.diagnosis
            .as_ref()
            .map(|diagnosis| diagnosis.kind.as_str()),
        Some("no_fairness_stuttering:main")
    );
}

#[test]
fn z3_finds_a_lasso_only_when_it_fits_the_length() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_finds_a_lasso_only_when_it_fits_the_length",
    ) {
        return;
    }
    let (checked, compilation) = compile_files(&["tests/fixtures/liveness/ring.tal"]);
    let short = both(&checked, &compilation, 2);
    let settles = outcome(&short, "token_settles", "fair_ring");
    assert_eq!(settles.actual, Actual::BoundedHolds);
    assert_eq!(settles.bound, Some(2));
    let exact = both(&checked, &compilation, 3);
    let settles = outcome(&exact, "token_settles", "fair_ring");
    assert_eq!(settles.actual, Actual::Counterexample);
    let trace = settles.trace.as_ref().unwrap();
    assert_eq!(trace.steps.len(), 4);
    assert_eq!(trace.end, Some(TraceEnd::Loop { step: 0 }));
    assert_eq!(
        outcome(&exact, "token_returns", "fair_ring").actual,
        Actual::BoundedHolds
    );
}

#[test]
fn z3_temporal_report_marks_the_loop_and_the_bounded_outcome() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_temporal_report_marks_the_loop_and_the_bounded_outcome",
    ) {
        return;
    }
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/liveness/ring.tal",
            "--engine",
            "symbolic",
            "--length",
            "3",
        ])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{text}");
    assert!(
        text.contains("• token_returns: no counterexample up to 3 steps"),
        "{text}"
    );
    assert!(text.contains("↺ loops to step 0"), "{text}");
    assert!(text.contains("↺ stutters forever from step"), "{text}");
    assert!(!text.contains("NotChecked"), "{text}");
}

#[test]
fn z3_lasso_with_array_states_decodes_and_replays() {
    use talia::trace::Value;
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_lasso_with_array_states_decodes_and_replays",
    ) {
        return;
    }
    let (checked, compilation) = compile_files(&["tests/fixtures/liveness/array_lasso.tal"]);
    let pairs = both(&checked, &compilation, 6);
    assert_agrees("array lasso", &pairs, 6);
    let z3 = outcome(&pairs, "settles", "fair_turns");
    assert_eq!(z3.actual, Actual::Counterexample, "{:?}", z3.error);
    let replay = z3.replay.as_ref().expect("a replayed lasso");
    assert!(replay.checked && replay.fault.is_none(), "{replay:?}");
    let trace = z3.trace.as_ref().unwrap();
    assert!(
        matches!(trace.end, Some(TraceEnd::Loop { .. })),
        "{trace:?}"
    );
    let last = |path: &str| {
        trace
            .steps
            .iter()
            .flat_map(|step| &step.changes)
            .rfind(|change| change.path == path)
            .map(|change| change.after.clone())
            .unwrap_or_else(|| panic!("no {path}: {trace:?}"))
    };
    let atom = |name: &str| Value::Atom(name.into());
    let both_modes = Value::Set(vec![atom("Idle"), atom("Busy")]);
    assert_eq!(last("seen"), both_modes, "{trace:?}");
    let Value::Tuple(pair) = last("last") else {
        panic!("{trace:?}")
    };
    assert_eq!(pair[0], both_modes, "{trace:?}");
    for key in ["Idle", "Busy"] {
        assert_eq!(
            last(&format!("marks[{key}]")),
            Value::Bool(true),
            "{trace:?}"
        );
    }
}
