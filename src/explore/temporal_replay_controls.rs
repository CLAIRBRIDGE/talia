use super::cases::assert_partial;
use super::*;

fn pending(trace: Trace, engine: &str) -> Report {
    let mut report = injected(LOOP, cycle(), "native");
    let job = &mut report.jobs[0];
    job.trace = Some(trace);
    job.engine = engine.into();
    job.replay = None;
    job.reason = Some("retained search reason".into());
    job.error = Some("retained search detail".into());
    report
}

fn check_exit_code(report: &Report) -> i32 {
    assert!(!report.was_interrupted());
    if report.matched() { 0 } else { 1 }
}

fn preserving(
    checked: &Checked,
    compilation: &backend::Compilation,
    jobs: &[Job],
    report: &mut Report,
) {
    let mut other = report.clone();
    other.jobs[0].matched = !other.jobs[0].matched;
    for report in [report, &mut other] {
        let matched = report.jobs[0].matched;
        let exit_code = check_exit_code(report);
        let before: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
        replay_traces(&compilation.source, checked, jobs, report, &|_| {
            "test".into()
        });
        let mut after: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
        after["jobs"][0].as_object_mut().unwrap().remove("replay");
        assert_eq!(before, after, "only replay may change on a pass or partial");
        assert_eq!(report.jobs[0].matched, matched);
        assert_eq!(check_exit_code(report), exit_code);
    }
}

#[test]
fn temporal_replay_preserves_passes_and_partial_reports() {
    let (checked, mut compilation) = compile(LOOP);
    let mut report = pending(cycle(), "native");
    preserving(
        &checked,
        &compilation,
        &compilation.artifacts.jobs,
        &mut report,
    );
    assert!(report.jobs[0].replay.as_ref().unwrap().checked);

    let merged = LOOP
        .replace(
            "spec main {",
            "derived seen = n * 0\nspec main {\n view seen\n",
        )
        .replace("  fair spin\n", "");
    let (view_checked, view_compilation) = compile(&merged);
    let mut view = cycle();
    view.steps[2].action.name = "kept by view seen".into();
    let mut report = pending(view, "native");
    preserving(
        &view_checked,
        &view_compilation,
        &view_compilation.artifacts.jobs,
        &mut report,
    );
    let mark = report.jobs[0].replay.as_ref().unwrap();
    assert!(mark.checked && mark.not_checked.is_none(), "{mark:?}");
    assert_eq!(
        (mark.path, mark.property, mark.fairness),
        (Some(true), Some(true), Some(true))
    );

    let mut jobs = compilation.artifacts.jobs.clone();
    jobs.iter_mut()
        .find(|job| job.property == "p")
        .unwrap()
        .kind = "refinement_fairness".into();
    let mut report = pending(cycle(), "native");
    report.jobs[0].kind = "refinement_fairness".into();
    preserving(&checked, &compilation, &jobs, &mut report);
    assert_partial(&report, "the refinement metadata is missing", true);

    let expression = {
        let arena = switched_arena(DisabledOptimizations::all());
        let explorer = Explorer::unobserved(&compilation.source, &checked, &arena);
        let job = compilation
            .artifacts
            .jobs
            .iter()
            .find(|job| job.property == "p")
            .unwrap();
        replay_facts::property_expression(&explorer, job).unwrap()
    };
    compilation.source.expressions[expression.0].kind = core::ExprKind::Tuple(vec![]);
    let mut report = pending(cycle(), "native");
    preserving(
        &checked,
        &compilation,
        &compilation.artifacts.jobs,
        &mut report,
    );
    assert_partial(&report, "outside the evaluator's fragment", true);
}

#[test]
fn temporal_replay_external_view_is_partial_before_reading_any_step() {
    let source = LOOP.replace("spec main {", "derived seen = n\nspec main { view seen");
    let (checked, compilation) = compile(&source);
    for end in [TraceEnd::Loop { step: 0 }, TraceEnd::Stuttering { step: 0 }] {
        let mut report = pending(trace(&[("init", 99)], Some(end)), "tlc");
        preserving(
            &checked,
            &compilation,
            &compilation.artifacts.jobs,
            &mut report,
        );
        let mark = report.jobs[0].replay.as_ref().unwrap();
        assert!(!mark.checked);
        assert_eq!(mark.path, Some(false));
        assert_eq!(mark.property, None);
        assert_eq!(mark.fairness, Some(false));
        assert!(mark.fault.is_none());
        assert!(
            mark.not_checked
                .as_ref()
                .unwrap()
                .contains("trace is under a view")
        );
        assert!(
            report
                .human()
                .contains("lasso not checked: the trace is under a view")
        );
    }
    let mut report = pending(cycle(), "native");
    preserving(
        &checked,
        &compilation,
        &compilation.artifacts.jobs,
        &mut report,
    );
    assert!(report.jobs[0].replay.as_ref().unwrap().checked);
}

#[test]
fn temporal_replay_unknown_shapes_are_partial() {
    let (checked, compilation) = compile(LOOP);
    for trace in [
        trace(&[], None),
        trace(&[("init", 0)], Some(TraceEnd::Loop { step: 4 })),
    ] {
        let mut report = pending(trace, "native");
        preserving(
            &checked,
            &compilation,
            &compilation.artifacts.jobs,
            &mut report,
        );
        let mark = report.jobs[0].replay.as_ref().unwrap();
        assert!(!mark.checked);
        assert_eq!(mark.path, Some(false));
        assert!(mark.not_checked.is_some());
        assert!(mark.fault.is_none());
    }
}

#[test]
fn temporal_replay_stopped_terminals_are_faults() {
    for clause in ["constraint low", "action constraint n' == 0"] {
        let source = LOOP.replace(
            "spec main {",
            &format!("derived low = n == 0\nspec main {{\n {clause}\n"),
        );
        for engine in ["native", "tlc", "symbolic", "apalache"] {
            let trace = trace(
                &[("init", 0), ("spin", 1)],
                Some(TraceEnd::Stuttering { step: 1 }),
            );
            let report = injected(&source, trace.clone(), engine);
            assert_refused(
                &report,
                &trace,
                "the stuttering end is at a stopped state",
                "test mode",
            );
        }
    }
}

#[test]
fn temporal_replay_failed_fact_fails_exit_aggregation() {
    let (checked, compilation) = compile(LOOP);
    let mut report = pending(
        trace(&[("init", 1)], Some(TraceEnd::Stuttering { step: 0 })),
        "native",
    );
    assert!(report.jobs[0].matched);
    assert_eq!(check_exit_code(&report), 0);
    report.jobs[0].reason = Some("not selected".into());
    let trace = report.jobs[0].trace.clone().unwrap();
    let mut before: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    replay_traces(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &mut report,
        &|_| "test".into(),
    );
    let mut after: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    assert_refused(&report, &trace, "not an initial state", "test");
    assert!(!report.matched());
    assert_eq!(check_exit_code(&report), 1);
    for key in ["actual", "error", "replay", "matched", "reason"] {
        before["jobs"][0].as_object_mut().unwrap().remove(key);
        after["jobs"][0].as_object_mut().unwrap().remove(key);
    }
    assert_eq!(before, after);
}

#[test]
fn temporal_replay_finite_symbolic_stutters() {
    let source = LOOP
        .replace("  fair spin\n", "")
        .replace("eventually { n == 2 }", "always { n == 1 }");
    for engine in ["native", "tlc", "symbolic"] {
        let printed = trace(&[("init", 0), ("stutter", 0)], None);
        let report = injected(&source, printed.clone(), engine);
        if engine == "symbolic" {
            let mark = report.jobs[0].replay.as_ref().unwrap();
            assert!(mark.checked, "{report:#?}");
            assert_eq!(mark.property, Some(true));
        } else {
            assert_refused(
                &report,
                &printed,
                "step 1 (stutter) is not a step of the model",
                "test mode",
            );
        }
    }
}
