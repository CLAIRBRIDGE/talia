use super::*;

pub(super) fn assert_unchecked(report: &Report, reason: &str, path: bool, fairness: bool) {
    let job = &report.jobs[0];
    assert_eq!(job.actual, Actual::Counterexample, "{job:#?}");
    assert!(job.matched);
    let mark = job.replay.as_ref().unwrap();
    assert!(!mark.checked, "{mark:?}");
    assert!(mark.fault.is_none(), "{mark:?}");
    assert_eq!(mark.path, Some(path));
    assert_eq!(mark.property, None);
    assert_eq!(mark.fairness, Some(fairness));
    assert!(
        mark.not_checked.as_deref().unwrap().contains(reason),
        "{mark:?}"
    );
    let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    assert!(json["jobs"][0]["replay"].get("property").is_none());
    let text = report.human();
    assert!(text.contains("not checked:"), "{text}");
    assert!(text.contains(reason), "{text}");
}

pub(super) fn rerun(
    source: &str,
    printed: Trace,
    engine: &str,
    edit: impl FnOnce(&mut core::Model, &mut Vec<Job>, &mut Report),
) -> Report {
    let (checked, mut compilation) = compile(source);
    let mut report = injected(LOOP, cycle(), "native");
    report.names = checked.names.clone();
    report.jobs[0].trace = Some(printed);
    report.jobs[0].engine = engine.into();
    report.jobs[0].replay = None;
    report.jobs[0].reason = Some("retained search reason".into());
    report.jobs[0].error = Some("retained search detail".into());
    edit(
        &mut compilation.source,
        &mut compilation.artifacts.jobs,
        &mut report,
    );
    let before: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    replay_traces(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &mut report,
        &|_| "test mode".into(),
    );
    let mut after: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    after["jobs"][0].as_object_mut().unwrap().remove("replay");
    assert_eq!(
        before, after,
        "a successful or partial replay preserves the report"
    );
    report
}

fn unreadable(model: &mut core::Model) -> ExprId {
    let id = ExprId(model.expressions.len());
    let mut expression = model.expressions[0].clone();
    expression.kind = core::ExprKind::Unreachable("injected unreadable expression".into());
    model.expressions.push(expression);
    id
}

fn fair_clause(model: &mut core::Model) -> &mut core::Fairness {
    model
        .definitions
        .iter_mut()
        .find_map(|definition| match &mut definition.kind {
            DefinitionKind::Spec { fairness, .. } => fairness.first_mut(),
            _ => None,
        })
        .unwrap()
}

#[test]
fn temporal_replay_fairness_read_reasons() {
    for (case, reason) in [
        (0, "a fairness scope cannot be read"),
        (1, "fairness arguments cannot be read"),
        (2, "a fair name is no action of the model"),
    ] {
        let report = rerun(LOOP, cycle(), "native", |model, _, _| {
            let bad = unreadable(model);
            let state = model.states[0];
            let fair = fair_clause(model);
            match case {
                0 => fair.bounds = vec![(fair.target, bad)],
                1 => fair.arguments = vec![bad],
                _ => fair.target = state,
            }
        });
        assert_unchecked(&report, reason, true, false);
        assert!(report.jobs[0].trace.as_ref().unwrap().end.is_some());
    }
    let source = LOOP
        .replace("step { spin }", "action other { spin }\nstep { spin }")
        .replace("fair spin", "fair other");
    let report = rerun(&source, cycle(), "native", |model, _, _| {
        let bad = unreadable(model);
        model.expressions[bad.0].ty = ValueType::Bool;
        let symbol = model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == "other")
            .unwrap();
        let body = model
            .definitions
            .iter()
            .find_map(|definition| {
                if definition.symbol.0 != symbol {
                    return None;
                }
                match definition.kind {
                    DefinitionKind::Action { body, .. } => Some(body),
                    _ => None,
                }
            })
            .unwrap();
        let original = core::ActionId(model.actions.len());
        let action = model.actions[body.0].clone();
        model.actions.push(action);
        model.actions[body.0].kind = core::ActionKind::Guard {
            condition: bad,
            body: original,
        };
    });
    assert_unchecked(&report, "a fair relation cannot be read", true, false);
}

#[test]
fn temporal_replay_path_computation_reasons() {
    for initial in [true, false] {
        let printed = trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 }));
        let report = rerun(LOOP, printed, "native", |model, _, _| {
            let bad = unreadable(model);
            let body = if initial {
                model
                    .definitions
                    .iter()
                    .find_map(|definition| match definition.kind {
                        DefinitionKind::Init(body) => Some(body),
                        _ => None,
                    })
                    .unwrap()
            } else {
                let spin = model
                    .symbols
                    .iter()
                    .position(|symbol| symbol.source_name == "spin")
                    .unwrap();
                model
                    .definitions
                    .iter()
                    .find_map(|definition| {
                        if definition.symbol.0 != spin {
                            return None;
                        }
                        match definition.kind {
                            DefinitionKind::Action { body, .. } => Some(body),
                            _ => None,
                        }
                    })
                    .unwrap()
            };
            let core::ActionKind::Updates(updates) = &mut model.actions[body.0].kind else {
                panic!("the control action is a single update");
            };
            let core::Write::Set { value, .. } = &mut updates.writes[0] else {
                panic!("the control writes n");
            };
            *value = bad;
        });
        assert_unchecked(
            &report,
            if initial {
                "the initial states cannot be computed"
            } else {
                "the steps of state 0 cannot be computed"
            },
            !initial,
            false,
        );
    }
}

#[test]
fn temporal_replay_missing_model_and_job_reasons() {
    let report = rerun(LOOP, cycle(), "native", |_, jobs, _| jobs.clear());
    assert_unchecked(&report, "its job is not a job of the model", false, false);
    let (_, compilation) = compile(LOOP);
    let mut report = injected(LOOP, cycle(), "native");
    report.jobs[0].replay = None;
    let before = report.jobs[0].clone();
    replay_without_model(
        &compilation.artifacts.jobs,
        &mut report,
        "unreadable model",
        &|_| "test mode".into(),
    );
    assert_unchecked(
        &report,
        "the native engine cannot read the model: unreadable model",
        false,
        false,
    );
    assert_eq!(report.jobs[0].trace, before.trace);
    assert_eq!(report.jobs[0].matched, before.matched);
    assert_eq!(report.jobs[0].error, before.error);
    assert_eq!(report.jobs[0].reason, before.reason);
}

#[test]
fn temporal_replay_refinement_metadata_reasons() {
    for metadata in [false, true] {
        for finite in [false, true] {
            let printed = if finite {
                trace(&[("init", 0), ("spin", 1)], None)
            } else {
                trace(&[("init", 0)], None)
            };
            let report = rerun(LOOP, printed, "native", |_, jobs, report| {
                let job = jobs.iter_mut().find(|job| job.property == "p").unwrap();
                job.kind = "refinement".into();
                if metadata {
                    job.refinement = Some(crate::artifact::JobRefinement {
                        instance: "a".into(),
                        init: "missing_init".into(),
                        step: "missing_step".into(),
                        abstract_spec: "main".into(),
                        tlc_spec: "main".into(),
                        index_domain: None,
                        fairness: vec![],
                    });
                }
                report.jobs[0].kind = "refinement".into();
            });
            let reason = if !metadata {
                "the refinement metadata is missing"
            } else if finite {
                "missing_step is no mapped refinement predicate"
            } else {
                "missing_init is no mapped refinement predicate"
            };
            assert_unchecked(&report, reason, true, false);
        }
    }
}

#[test]
fn temporal_replay_view_step_at_the_first_state_is_a_fault() {
    let source = LOOP.replace("spec main {", "derived seen = n\nspec main {\n view seen\n");
    let mut printed = cycle();
    printed.steps[0].action.name = "kept by view seen".into();
    refused(&source, printed, "the first state is a kept-by-view step");
}
