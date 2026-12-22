use super::unchecked_tests::{assert_unchecked, rerun};
use super::*;

#[test]
fn temporal_replay_dead_state_stutter_forms() {
    let source = LOOP
        .replace("  fair spin\n", "")
        .replace("action spin {", "action spin { require False\n");
    let ends = [
        trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 })),
        trace(
            &[("init", 0), ("stutter", 0)],
            Some(TraceEnd::Loop { step: 0 }),
        ),
    ];
    for engine in ["native", "tlc", "symbolic", "apalache"] {
        for printed in &ends {
            let report = injected(&source, printed.clone(), engine);
            if matches!(engine, "symbolic" | "apalache") {
                assert_unchecked(
                    &report,
                    "the engine does not check deadlock; the stuttering end at a state with no step is not judged",
                    true,
                    false,
                );
            } else {
                assert_refused(
                    &report,
                    printed,
                    "the stuttering end has no step without allow Deadlock",
                    "test mode",
                );
            }
            let allowed = source.replace("spec main {", "spec main {\n allow Deadlock\n");
            let report = injected(&allowed, printed.clone(), engine);
            assert!(
                report.jobs[0].replay.as_ref().unwrap().checked,
                "{report:#?}"
            );
        }
    }
}

#[test]
fn temporal_replay_malformed_shapes_are_faults() {
    let mut index = cycle();
    index.steps[1].index = 7;
    let mut initial = cycle();
    initial.steps[1].initial = true;
    let mut view = cycle();
    view.steps[2].action.name = "kept by view seen".into();
    let mut view_first = cycle();
    view_first.steps[0].action.name = "kept by view seen".into();
    for (printed, fact) in [
        (index.clone(), "step 1 is out of order"),
        (initial, "step 1 is out of order"),
        (
            trace(
                &[("init", 0), ("spin", 1)],
                Some(TraceEnd::Stuttering { step: 0 }),
            ),
            "the stuttering end is not at the last state",
        ),
        (view, "a kept-by-view step has no view in this job"),
        (view_first, "a kept-by-view step has no view in this job"),
    ] {
        for engine in ["native", "tlc", "symbolic", "apalache"] {
            let report = injected(LOOP, printed.clone(), engine);
            assert_refused(&report, &printed, fact, "test mode");
        }
    }
    let source = LOOP.replace("spec main {", "derived seen = n\nspec main {\n view seen\n");
    for engine in ["native", "tlc"] {
        let mut printed = index.clone();
        printed.steps[1].action.name = "kept by view seen".into();
        let report = injected(&source, printed.clone(), engine);
        assert_refused(&report, &printed, "step 1 is out of order", "test mode");
    }
}

#[test]
fn temporal_replay_stopped_loop_and_excluded_closure() {
    let source = LOOP.replace("spec main {", "spec main {\n action constraint n' == 1\n");
    for engine in ["native", "tlc", "symbolic", "apalache"] {
        let printed = cycle();
        let report = injected(&source, printed.clone(), engine);
        assert_refused(
            &report,
            &printed,
            "the loop closes on a stopped state",
            "test mode",
        );
    }
    let printed = trace(
        &[("init", 0), ("spin", 1)],
        Some(TraceEnd::Loop { step: 0 }),
    );
    let report = injected(&source, printed.clone(), "tlc");
    assert_refused(
        &report,
        &printed,
        "the closing step is excluded by an action constraint",
        "test mode",
    );
    let state_stop = LOOP.replace(
        "spec main {",
        "derived low = n == 0\nspec main {\n constraint low\n",
    );
    let printed = trace(
        &[("init", 0), ("spin", 1), ("stutter", 1)],
        Some(TraceEnd::Loop { step: 1 }),
    );
    refused(&state_stop, printed, "the loop closes on a stopped state");
}

#[test]
fn temporal_replay_trace_read_errors() {
    let mut wrong_type = trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 }));
    wrong_type.steps[0].changes[0].after = trace::Value::Bool(false);
    let mut opaque = wrong_type.clone();
    opaque.steps[0].changes[0].after =
        trace::Value::Int("999999999999999999999999999999999999".into());
    let mut unknown = trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 }));
    let mut extra = unknown.steps[0].changes[0].clone();
    extra.path = "unknown".into();
    unknown.steps[0].changes.push(extra);
    for (printed, reason) in [
        (wrong_type, "is no value of its type"),
        (opaque, "is no value of its type"),
        (unknown, "which is no state of the model"),
    ] {
        for engine in ["native", "tlc", "symbolic", "apalache"] {
            let report = injected(LOOP, printed.clone(), engine);
            if engine == "native" {
                assert_refused(&report, &printed, reason, "test mode");
            } else {
                assert_unchecked(&report, reason, false, false);
            }
        }
    }
    let mut changes = cycle();
    changes.steps[1].changes[0].before = Some(trace::Value::Int("9".into()));
    for engine in ["native", "tlc", "symbolic", "apalache"] {
        let report = injected(LOOP, changes.clone(), engine);
        assert_refused(
            &report,
            &changes,
            "the changes of the trace do not apply",
            "test mode",
        );
    }
}

#[test]
fn temporal_replay_nested_fair_action_unfair_loop_is_refused() {
    let source = "state n: Int
init { n = 0 }
action tick { next { n' = 1 - n } }
action both { tick }
action idle { next { n' = n } }
step { choose { both
 idle } }
temporal p { eventually { n == 1 } }
spec main {
 fair tick
 expect Counterexample for p
}
";
    let printed = trace(
        &[("init", 0), ("idle", 0)],
        Some(TraceEnd::Loop { step: 0 }),
    );
    refused(
        source,
        printed,
        "the loop breaks weak fairness of tick: enabled but never taken",
    );
}

#[test]
fn temporal_replay_refinement_symbolic_stutter() {
    let source = LOOP.replace("spec main {", "derived mapped = False\nspec main {\n");
    let printed = trace(&[("init", 0), ("stutter", 0)], None);
    let report = rerun(&source, printed.clone(), "symbolic", |_, jobs, report| {
        let job = jobs.iter_mut().find(|job| job.property == "p").unwrap();
        job.kind = "refinement".into();
        job.refinement = Some(crate::artifact::JobRefinement {
            instance: "a".into(),
            init: "mapped".into(),
            step: "mapped".into(),
            abstract_spec: "main".into(),
            tlc_spec: "main".into(),
            index_domain: None,
            fairness: vec![],
        });
        report.jobs[0].kind = "refinement".into();
    });
    let mark = report.jobs[0].replay.as_ref().unwrap();
    assert!(mark.checked, "{report:#?}");
    assert_eq!(mark.property, Some(true));
    let mut unequal = printed;
    unequal.steps[1].changes.push(Change {
        path: "n".into(),
        before: Some(trace::Value::Int("0".into())),
        after: trace::Value::Int("1".into()),
        via: None,
    });
    let report = injected(&source, unequal.clone(), "symbolic");
    assert_refused(
        &report,
        &unequal,
        "stutters between unequal states",
        "test mode",
    );
}
