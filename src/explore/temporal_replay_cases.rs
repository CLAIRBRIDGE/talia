use super::*;

fn mode_reports(checked: &Checked, compilation: &backend::Compilation) -> Vec<Report> {
    let mut reports = vec![];
    for fingerprint in [false, true] {
        for liveness_search in [false, true] {
            for batch_publication in [false, true] {
                reports.push(check_with_options(
                    &compilation.source,
                    checked,
                    &compilation.artifacts.jobs,
                    &Options {
                        workers: 1,
                        fingerprint,
                        disabled_optimizations: DisabledOptimizations {
                            liveness_search,
                            batch_publication,
                            ..DisabledOptimizations::default()
                        },
                        ..Options::default()
                    },
                    false,
                ));
            }
        }
    }
    reports
}

#[test]
fn temporal_replay_shapes() {
    let stutter = LOOP.replace("  fair spin\n", "");
    let deadlock = LOOP
        .replace("action spin {", "action spin { require n == 0\n")
        .replace("spec main {", "spec main { allow Deadlock");
    let strong = LOOP.replace("fair spin", "strong fair spin");
    let step_atom = LOOP.replace(
        "eventually { n == 2 }",
        "always { eventually { n' == n + 2 } }",
    );
    let always = LOOP.replace("eventually { n == 2 }", "always { n == 0 }");
    let initial = LOOP.replace("eventually { n == 2 }", "always { n == 1 }");
    let initial_condition =
        LOOP.replace("eventually { n == 2 }", "n == 1 && eventually { n == 2 }");
    let cases = [
        ("loop", LOOP),
        ("stutter", &stutter),
        ("deadlock", &deadlock),
        ("strong fairness", &strong),
        ("step atom", &step_atom),
        ("always", &always),
        ("initial", &initial),
        ("initial condition", &initial_condition),
    ];
    let root = std::env::temp_dir().join(format!("talia-temporal-replay-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    for fingerprint in [false, true] {
        for old_search in [false, true] {
            for batch_off in [false, true] {
                for disk in [false, true] {
                    let options = Options {
                        workers: 1,
                        fingerprint,
                        disabled_optimizations: DisabledOptimizations {
                            liveness_search: old_search,
                            batch_publication: batch_off,
                            ..DisabledOptimizations::default()
                        },
                        memory_limit_mb: disk.then_some(0),
                        disk_limit_bytes: disk.then_some(1024 * 1024),
                        spill_directory: disk.then(|| root.clone()),
                        ..Options::default()
                    };
                    for (name, source) in cases {
                        let (checked, compilation) = compile(source);
                        let report = check_with_options(
                            &compilation.source,
                            &checked,
                            &compilation.artifacts.jobs,
                            &options,
                            false,
                        );
                        let job = report.jobs.iter().find(|job| job.property == "p").unwrap();
                        assert_eq!(job.actual, Actual::Counterexample, "{name}: {job:#?}");
                        let mark = job.replay.as_ref().unwrap();
                        assert!(mark.checked, "{name}: {job:#?}");
                        assert_eq!(mark.path, Some(true));
                        assert_eq!(mark.property, Some(true));
                        assert_eq!(
                            mark.fairness,
                            Some(job.trace.as_ref().unwrap().end.is_some())
                        );
                    }
                }
            }
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn temporal_replay_deadlock_result() {
    let source = LOOP.replace("action spin {", "action spin { require False\n");
    let (checked, compilation) = compile(&source);
    let report = crate::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = report.jobs.iter().find(|job| job.property == "p").unwrap();
    assert_eq!(job.actual, Actual::Deadlock, "{job:#?}");
    let mark = job.replay.as_ref().unwrap();
    assert!(mark.checked);
    assert_eq!(mark.path, None);
    assert_eq!(mark.property, None);
    assert_eq!(mark.fairness, None);
    let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    let replay = &json["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "p")
        .unwrap()["replay"];
    for field in ["path", "property", "fairness"] {
        assert!(replay.get(field).is_none(), "{replay}");
    }
}

#[test]
fn temporal_replay_symmetry_and_refinement() {
    let source = include_str!("../../tests/fixtures/temporal_steps/symmetric.tal");
    let (checked, compilation) = compile(source);
    let mut lassos = 0;
    for report in mode_reports(&checked, &compilation) {
        for job in &report.jobs {
            assert_ne!(job.actual, Actual::ToolError, "{job:#?}");
            if job.actual == Actual::Counterexample && job.kind == "temporal" {
                assert!(job.replay.as_ref().unwrap().checked, "{job:#?}");
                lassos += 1;
            }
        }
    }
    assert!(lassos > 0);
    for start in [0, 1] {
        let abstract_source = "state count: Int\ninit { count = 0 }\npub action inc { require count < 2\n next { count' = count + 1 } }\nstep { inc }\nspec main { allow Deadlock }\n";
        let concrete = format!(
            "use abs\nstate x: Int\ninst a = abs() maps {{ count = x }}\ninit {{ x = {start} }}\naction jump {{ require x == 0\n next {{ x' = 2 }} }}\nstep {{ jump }}\nspec main {{ allow Deadlock\n refines a }}\n"
        );
        let provider = crate::modules::FileMapProvider::new(BTreeMap::from([
            ("abs.tal".into(), abstract_source.into()),
            ("model.tal".into(), concrete.clone()),
        ]))
        .unwrap();
        let loaded = crate::modules::load(&provider, "model.tal").unwrap();
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let mut reports = mode_reports(&checked, &compilation);
        for report in &reports {
            let job = report
                .jobs
                .iter()
                .find(|job| job.kind == "refinement")
                .unwrap();
            assert_eq!(job.actual, Actual::Counterexample, "{job:#?}");
            assert!(job.replay.as_ref().unwrap().checked, "{job:#?}");
        }
        let mut report = reports.pop().unwrap();
        let arena = switched_arena(DisabledOptimizations::all());
        let mut explorer = Explorer::new(&compilation.source, &checked, &arena);
        apply_switches(&mut explorer, DisabledOptimizations::all());
        let states = if start == 1 {
            vec![State(vec![Value::Int(0)])]
        } else {
            vec![State(vec![Value::Int(0)]), State(vec![Value::Int(1)])]
        };
        let definition = compilation
            .artifacts
            .jobs
            .iter()
            .find(|job| job.kind == "refinement")
            .unwrap();
        let error = match refinement_end(&explorer, definition, &states).unwrap_err() {
            replay_path::Failure::Fact(text) => text,
            replay_path::Failure::Unchecked(text) => panic!("not checked: {text}"),
        };
        assert!(error.contains(if start == 1 {
            "initial mapping"
        } else {
            "last step"
        }));
        let honest = if start == 1 {
            concrete.replace("x = 1", "x = 0")
        } else {
            concrete.replace("x' = 2", "x' = 1")
        };
        let provider = crate::modules::FileMapProvider::new(BTreeMap::from([
            ("abs.tal".into(), abstract_source.into()),
            ("model.tal".into(), honest),
        ]))
        .unwrap();
        let loaded = crate::modules::load(&provider, "model.tal").unwrap();
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        report.jobs.retain(|job| job.kind == "refinement");
        let job = &mut report.jobs[0];
        job.replay = None;
        job.expected = "Counterexample".into();
        job.matched = true;
        job.reason = Some("not selected".into());
        let last = job.trace.as_mut().unwrap().steps.last_mut().unwrap();
        last.changes[0].after = trace::Value::Int(if start == 1 { "0" } else { "1" }.into());
        let trace = job.trace.clone().unwrap();
        replay_traces(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            &mut report,
            &|_| "test".into(),
        );
        assert_refused(
            &report,
            &trace,
            if start == 1 {
                "the initial mapping is an abstract initial state"
            } else {
                "the last step is a mapped abstract step"
            },
            "test",
        );
    }
}

pub(super) fn assert_partial(report: &Report, reason: &str, fairness: bool) {
    let job = &report.jobs[0];
    assert_eq!(job.actual, Actual::Counterexample, "{job:#?}");
    let mark = job.replay.as_ref().unwrap();
    assert!(!mark.checked);
    assert_eq!(mark.path, Some(true));
    assert_eq!(mark.property, None);
    assert_eq!(mark.fairness, Some(fairness));
    assert!(mark.not_checked.as_ref().unwrap().contains(reason));
    let text = report.human();
    assert!(text.contains("path replayed; not checked:"), "{text}");
    let line = text
        .lines()
        .find(|line| line.contains("path replayed;"))
        .unwrap();
    assert!(!line.contains("breaks"), "{line}");
    let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    assert_eq!(json["jobs"][0]["replay"]["path"], true);
    assert!(json["jobs"][0]["replay"].get("property").is_none());
}

#[test]
fn temporal_replay_partials() {
    let mut view = cycle();
    view.steps[2].action.name = "kept by view seen".into();
    refused(
        LOOP,
        view.clone(),
        "a kept-by-view step has no view in this job",
    );
    let source = LOOP.replace("spec main {", "derived seen = n\nspec main {\n view seen\n");
    refused(
        &source,
        view.clone(),
        "goes between states with different view values",
    );
    let merged = LOOP.replace(
        "spec main {",
        "derived seen = n * 0\nspec main {\n view seen\n",
    );
    let report = injected(&merged, view.clone(), "native");
    let mark = report.jobs[0].replay.as_ref().unwrap();
    assert!(!mark.checked, "{mark:?}");
    assert_eq!(
        (mark.path, mark.property, mark.fairness),
        (Some(true), Some(true), Some(false))
    );
    assert!(
        mark.not_checked
            .as_ref()
            .unwrap()
            .contains("the fairness of the spec across a kept-by-view step")
    );
    let mut corrupt = trace(
        &[("init", 0), ("spin", 5), ("spin", 0)],
        Some(TraceEnd::Loop { step: 0 }),
    );
    corrupt.steps[2].action.name = "kept by view seen".into();
    refused(&merged, corrupt, "is not a step of the model");

    let (checked, mut compilation) = compile(LOOP);
    let mut report = injected(LOOP, cycle(), "native");
    let mut jobs = compilation.artifacts.jobs.clone();
    jobs.iter_mut()
        .find(|job| job.property == "p")
        .unwrap()
        .kind = "refinement_fairness".into();
    report.jobs[0].kind = "refinement_fairness".into();
    report.jobs[0].replay = None;
    replay_traces(&compilation.source, &checked, &jobs, &mut report, &|_| {
        "test".into()
    });
    assert_partial(&report, "the refinement metadata is missing", true);

    let expression = {
        let arena = switched_arena(DisabledOptimizations::all());
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let job = compilation
            .artifacts
            .jobs
            .iter()
            .find(|job| job.property == "p")
            .unwrap();
        replay_facts::property_expression(&explorer, job).unwrap()
    };
    compilation.source.expressions[expression.0].kind = core::ExprKind::Tuple(vec![]);
    let mut report = injected(LOOP, cycle(), "tlc");
    report.jobs[0].replay = None;
    replay_traces(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &mut report,
        &|_| "test".into(),
    );
    assert_partial(&report, "outside the evaluator's fragment", true);
}

#[test]
fn a_stuttering_end_where_only_a_failed_assert_is_left_is_refused() {
    let source = LOOP.replace(
        "action spin {",
        "action spin {\n  assert small { n < 1 }\n  require n < 1\n",
    );
    refused(
        &source,
        trace(
            &[("init", 0), ("spin", 1)],
            Some(TraceEnd::Stuttering { step: 1 }),
        ),
        "the stuttering end has no step without allow Deadlock",
    );
}
