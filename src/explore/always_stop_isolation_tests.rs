use super::*;

fn completed_reports<'a>(
    explorer: &Explorer<'a>,
    jobs: &[Job],
    graph: &Graph<'a>,
    parity: bool,
) -> Vec<u8> {
    assert!(!graph.timed_out && !graph.interrupted && !graph.incomplete);
    assert!(graph.error.is_none(), "{:?}", graph.error);
    let reports: Vec<_> = jobs
        .iter()
        .map(|job| {
            report_job(
                explorer,
                explorer.checked,
                job,
                graph,
                false,
                false,
                None,
                parity,
                None,
            )
        })
        .collect();
    serde_json::to_vec(&reports).unwrap()
}

#[test]
fn always_state_completed_search_matches_ordinary_search() {
    for source in [
        MODEL.to_string(),
        MODEL.replace("always { x < 5 }", "always { 1 // x > 0 }"),
    ] {
        let (checked, compilation) = compile(&source);
        let jobs = &compilation.artifacts.jobs;
        for workers in [1, 4] {
            for parity in [false, true] {
                let options = Options {
                    workers,
                    tlc_parity: parity,
                    ..Options::default()
                };
                let arena = ValueArena::default();
                let explorer = Explorer::new(&compilation.source, &checked, &arena);
                let graph = explore_graph(&explorer, "main", jobs, None, None, &options);

                let ordinary_arena = ValueArena::default();
                let ordinary = Explorer::new(&compilation.source, &checked, &ordinary_arena);
                let ordinary_jobs: Vec<_> = jobs
                    .iter()
                    .filter(|job| body(&ordinary, job).is_none())
                    .cloned()
                    .collect();
                assert!(ordinary_jobs.iter().any(|job| job.kind == "temporal"));
                let reference =
                    explore_graph(&ordinary, "main", &ordinary_jobs, None, None, &options);
                assert!(reference.stopped_always.is_empty());
                assert_eq!(
                    completed_reports(&explorer, jobs, &graph, parity),
                    completed_reports(&ordinary, jobs, &reference, parity),
                    "workers={workers}, parity={parity}, source={source}",
                );
            }
        }
    }
}

#[test]
fn always_state_late_stop_uses_recorded_safety_witness() {
    let (checked, compilation) = compile(MODEL);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    for stop in [
        reporting::Stop::Interrupt,
        reporting::Stop::Timeout,
        reporting::Stop::Budget(budget(&graph, "max_millis")),
    ] {
        let mut safety = report(&explorer, &checked, jobs, &graph, "small_i", None, false);
        let mut temporal = report(&explorer, &checked, jobs, &graph, "small_t", None, false);
        reporting::after_late_stop(&mut safety, job(jobs, "small_i"), &stop, None, false);
        after_late_stop(
            &explorer,
            &graph,
            job(jobs, "small_t"),
            &mut temporal,
            &stop,
            None,
            false,
            || (false, None),
        );
        same_witness(&safety, &temporal);
        for property in [
            "live",
            "nested",
            "step_body",
            "step_atom",
            "combined",
            "normalized",
        ] {
            let other = job(jobs, property);
            assert!(body(&explorer, other).is_none());
            assert!(!graph.stopped_always.contains_key(property));
            let mut actual = report(&explorer, &checked, jobs, &graph, property, None, false);
            let mut original = actual.clone();
            reporting::after_late_stop(&mut original, other, &stop, None, false);
            after_late_stop(
                &explorer,
                &graph,
                other,
                &mut actual,
                &stop,
                None,
                false,
                || (false, None),
            );
            assert_eq!(
                serde_json::to_value(&actual).unwrap(),
                serde_json::to_value(&original).unwrap(),
                "{property}, {stop:?}",
            );
            if property == "live" && matches!(stop, reporting::Stop::Timeout) {
                assert_eq!(actual.actual, Actual::Counterexample);
                assert!(actual.trace.is_some());
            }
        }
    }
}

#[test]
fn always_state_error_visibility_uses_final_reports() {
    let source = include_str!("../../tests/fixtures/always-stop/knock.tal");
    let (checked, compilation) = compile(source);
    let jobs: Vec<_> = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| matches!(job.property.as_str(), "early" | "small_t"))
        .cloned()
        .collect();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(&explorer, "main", &jobs, None, None, &Options::default());
    assert!(graph.properties.contains_key("small_t"));
    for cut in [false, true] {
        inject(&mut graph, "disk", &explorer);
        graph.deadline = cut.then(Instant::now);
        graph.liveness_deadline = std::sync::OnceLock::new();
        let mut actual = HashMap::default();
        let mut reference: Vec<_> = jobs
            .iter()
            .map(|job| {
                let mut job = job.clone();
                if job.property == "small_t" {
                    job.kind = "invariant".into();
                }
                reporting::report_original(
                    &explorer, &checked, &job, &graph, false, false, None, false, None,
                )
            })
            .collect();
        for job in &jobs {
            let mut report = report_job(
                &explorer, &checked, job, &graph, false, false, None, false, None,
            );
            if !cut && job.property == "small_t" {
                report.actual = Actual::ToolError;
                report.matched = false;
                report.error = graph.error.as_ref().map(ToString::to_string);
                let peer = reference
                    .iter_mut()
                    .find(|report| report.property == "small_t")
                    .unwrap();
                *peer = report.clone();
            }
            actual.insert(job.name.clone(), report);
        }
        let mut group: Vec<_> = reference.iter_mut().collect();
        let _ = reporting::fail_unshown_error(&mut group, &graph);
        reporting::finalize_error(&jobs, &mut actual, &graph);
        let early = job(&jobs, "early");
        let original = reference
            .iter()
            .find(|report| report.property == "early")
            .unwrap();
        assert_eq!(original.matched, !cut);
        assert_eq!(original.error.is_some(), cut);
        assert_eq!(
            serde_json::to_value(&actual[&early.name]).unwrap(),
            serde_json::to_value(original).unwrap(),
        );
    }
}

#[test]
fn always_state_new_late_timeout_leaves_other_reports_unchanged() {
    let (checked, compilation) = compile(MODEL);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    let mut reports = HashMap::default();
    for job in jobs {
        reports.insert(
            job.name.clone(),
            report_job(
                &explorer, &checked, job, &graph, false, false, None, false, None,
            ),
        );
    }
    let before: HashMap<_, _> = reports
        .iter()
        .map(|(name, report)| (name.clone(), serde_json::to_value(report).unwrap()))
        .collect();
    graph.deadline = Some(Instant::now());
    assert!(reconcile_recorded(
        &explorer,
        &graph,
        jobs,
        &mut reports,
        &Options::default(),
        false,
        &HashMap::default(),
    ));
    for job in jobs.iter().filter(|job| body(&explorer, job).is_none()) {
        let report = &reports[&job.name];
        assert!(late_stop(&graph, &Options::default(), false, job, report).is_none());
        assert_eq!(serde_json::to_value(report).unwrap(), before[&job.name]);
    }
}

#[test]
fn always_state_run_matching_uses_final_reports() {
    for initial in [0, 7] {
        let source = MODEL.replace("init { x = 0 }", &format!("init {{ x = {initial} }}"));
        let (checked, compilation) = compile(&source);
        let jobs: Vec<_> = compilation
            .artifacts
            .jobs
            .iter()
            .filter(|job| matches!(job.property.as_str(), "small_i" | "small_t"))
            .cloned()
            .collect();
        let arena = ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let mut graph = explore_graph(&explorer, "main", &jobs, None, None, &Options::default());
        for kind in ["interrupt", "max_states", "timeout"] {
            inject(&mut graph, kind, &explorer);
            let details = budget(&graph, "max_states");
            let stop = (kind == "max_states").then_some(&details);
            let reference: Vec<_> = jobs
                .iter()
                .map(|job| {
                    let mut job = job.clone();
                    if job.property == "small_t" {
                        job.kind = "invariant".into();
                    }
                    reporting::report_original(
                        &explorer, &checked, &job, &graph, false, false, None, false, stop,
                    )
                })
                .collect();
            let reports: Vec<_> = jobs
                .iter()
                .map(|job| {
                    report_job(
                        &explorer, &checked, job, &graph, false, false, None, false, stop,
                    )
                })
                .collect();
            let safety = reports
                .iter()
                .position(|report| report.property == "small_i")
                .unwrap();
            assert_eq!(
                serde_json::to_value(&reports[safety]).unwrap(),
                serde_json::to_value(&reference[safety]).unwrap(),
            );
            let temporal = reports
                .iter()
                .find(|report| report.property == "small_t")
                .unwrap();
            assert_eq!(temporal.matched, reports[safety].matched, "{kind}");
            assert!(
                reports[safety].matched,
                "{kind}: a kept, expected counterexample"
            );
            let expected = &reports[safety];
            same_witness(expected, temporal);
            assert_eq!(
                serde_json::to_value(&temporal.incomplete).unwrap(),
                serde_json::to_value(&expected.incomplete).unwrap(),
            );
        }
    }
}

#[test]
fn always_state_final_error_visibility_matches_invariant_group() {
    let (checked, compilation) = compile(MODEL);
    for failing_peer in [false, true] {
        let jobs: Vec<_> = compilation
            .artifacts
            .jobs
            .iter()
            .filter(|job| {
                matches!(job.property.as_str(), "small_i" | "small_t")
                    || (failing_peer && job.property == "live")
            })
            .cloned()
            .collect();
        let arena = ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let mut graph = explore_graph(&explorer, "main", &jobs, None, None, &Options::default());
        inject(&mut graph, "disk", &explorer);
        let mut reports = HashMap::default();
        for job in &jobs {
            reports.insert(
                job.name.clone(),
                report_job(
                    &explorer, &checked, job, &graph, false, false, None, false, None,
                ),
            );
        }
        let safety = &reports[&job(&jobs, "small_i").name];
        assert!(safety.matched);
        assert!(safety.error.is_none());
        let mut expected = safety.clone();
        if !failing_peer {
            let error = graph.error.as_ref().unwrap().to_string();
            let mut group = [&mut expected];
            assert_eq!(
                reporting::fail_unshown_error(&mut group, &graph),
                Some(error)
            );
        }
        reporting::finalize_error(&jobs, &mut reports, &graph);
        let safety = &reports[&job(&jobs, "small_i").name];
        assert_eq!(
            serde_json::to_value(safety).unwrap(),
            serde_json::to_value(&expected).unwrap(),
        );
        let temporal = &reports[&job(&jobs, "small_t").name];
        same_witness(&expected, temporal);
        assert!(temporal.incomplete.is_none() && safety.incomplete.is_none());
        assert_eq!(temporal.matched, failing_peer);
        let error = graph.error.as_ref().unwrap().to_string();
        assert!(reports.values().any(|report| {
            !report.matched
                && report
                    .error
                    .as_deref()
                    .is_some_and(|text| text.contains(&error))
        }));
    }
}

#[test]
fn always_state_stop_at_first_preserves_other_property_facts() {
    let source = "state x: Int\ninit { x = 7 }\naction stay { next { x' = x } }\nstep { stay }\ninvariant first { x < 5 }\ninvariant later { x < 5 }\ntemporal small_t { always { x < 5 } }\ntemporal other { eventually { x == 7 } }\nspec main { allow Deadlock }\n";
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    let options = Options {
        stop_at_first: true,
        disabled_optimizations: DisabledOptimizations {
            seen_disk: true,
            ..DisabledOptimizations::default()
        },
        ..Options::default()
    };
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let graph = explore_graph(&explorer, "main", jobs, None, None, &options);
    let ordinary: Vec<_> = jobs
        .iter()
        .filter(|job| body(&explorer, job).is_none())
        .cloned()
        .collect();
    let reference = explore_graph(&explorer, "main", &ordinary, None, None, &options);
    assert!(graph.properties.contains_key("first"));
    assert!(!graph.properties.contains_key("later"));
    assert_eq!(graph.properties["small_t"], graph.properties["first"]);
    assert_eq!(graph.stopped_job, reference.stopped_job);
    for job in &ordinary {
        let actual = report_job(
            &explorer, &checked, job, &graph, false, false, None, false, None,
        );
        let original = report_job(
            &explorer, &checked, job, &reference, false, false, None, false, None,
        );
        assert_eq!(
            serde_json::to_value(actual).unwrap(),
            serde_json::to_value(original).unwrap()
        );
    }
}
