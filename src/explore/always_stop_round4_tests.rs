use super::*;

#[test]
fn always_state_late_timeout_keeps_recorded_witness() {
    let source = include_str!("../../tests/fixtures/always-stop/late.tal");
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    for workers in [1, 4] {
        for parity in [false, true] {
            for point in ["before", "own", "later"] {
                let arena = ValueArena::default();
                let explorer = Explorer::new(&compilation.source, &checked, &arena);
                let options = Options {
                    workers,
                    tlc_parity: parity,
                    ..Options::default()
                };
                let mut graph = explore_graph(&explorer, "main", jobs, None, None, &options);
                assert!(!graph.timed_out);
                assert_eq!(graph.properties["small_t"], graph.properties["small_i"]);
                if point != "later" {
                    graph.deadline = Some(Instant::now());
                }
                if point == "before" {
                    let slow = report(&explorer, &checked, jobs, &graph, "slow", None, parity);
                    assert_eq!(slow.actual, Actual::Timeout);
                }
                if point == "own" {
                    graph.deadlock = None;
                }
                let mut temporal =
                    report(&explorer, &checked, jobs, &graph, "small_t", None, parity);
                if point != "later" {
                    assert_eq!(temporal.actual, Actual::Timeout);
                }
                if point == "later" {
                    graph.deadline = Some(Instant::now());
                    let slow = report(&explorer, &checked, jobs, &graph, "slow", None, parity);
                    assert_eq!(slow.actual, Actual::Timeout);
                }
                let stop = late_stop(&graph, &options, false, job(jobs, "small_t"), &temporal)
                    .expect("an elapsed --timeout deadline is a late stop");
                assert!(matches!(stop, reporting::Stop::Timeout));
                if point == "later" {
                    let mut reports = HashMap::default();
                    reports.insert(job(jobs, "small_t").name.clone(), temporal);
                    assert!(reconcile_recorded(
                        &explorer,
                        &graph,
                        jobs,
                        &mut reports,
                        &options,
                        false,
                        &HashMap::default(),
                    ));
                    temporal = reports.remove(&job(jobs, "small_t").name).unwrap();
                } else {
                    after_late_stop(
                        &explorer,
                        &graph,
                        job(jobs, "small_t"),
                        &mut temporal,
                        &stop,
                        None,
                        parity,
                        || (false, None),
                    );
                }
                let safety = report(&explorer, &checked, jobs, &graph, "small_i", None, parity);
                assert_eq!(temporal.actual, Actual::Counterexample);
                same_witness(&safety, &temporal);
            }
        }
    }
}

#[test]
fn always_state_earlier_budget_note_survives_late_interrupt() {
    let (checked, compilation) = compile(MODEL);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    inject(&mut graph, "max_states", &explorer);
    let details = budget(&graph, "max_states");
    for parity in [false, true] {
        let mut safety = report(
            &explorer,
            &checked,
            jobs,
            &graph,
            "small_i",
            Some(&details),
            parity,
        );
        let mut temporal = report(
            &explorer,
            &checked,
            jobs,
            &graph,
            "small_t",
            Some(&details),
            parity,
        );
        let before = temporal.error.clone();
        reporting::after_late_stop(
            &mut safety,
            job(jobs, "small_i"),
            &reporting::Stop::Interrupt,
            None,
            parity,
        );
        after_late_stop(
            &explorer,
            &graph,
            job(jobs, "small_t"),
            &mut temporal,
            &reporting::Stop::Interrupt,
            None,
            parity,
            || (false, None),
        );
        assert_eq!(temporal.error, before);
        assert!(
            temporal
                .error
                .as_deref()
                .unwrap()
                .contains("the state budget")
        );
        same_witness(&safety, &temporal);
    }
}

#[test]
fn always_state_original_stored_and_initial_decisions_remain() {
    for kind in ["memory", "disk", "depth"] {
        let (checked, compilation) = compile(MODEL);
        let arena = ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let jobs = &compilation.artifacts.jobs;
        let cancelled = AtomicBool::new(false);
        let mut graph = explore_graph(
            &explorer,
            "main",
            jobs,
            None,
            Some(ExploreLimit {
                max_duration: Duration::from_secs(60),
                max_states: 2,
                cancelled: &cancelled,
            }),
            &Options::default(),
        );
        assert!(graph.properties.contains_key("small_t"));
        inject(&mut graph, kind, &explorer);
        graph.deadline = None;
        let temporal = report(&explorer, &checked, jobs, &graph, "small_t", None, false);
        assert_eq!(temporal.actual, Actual::Counterexample, "{temporal:#?}");
        assert_eq!(temporal.trace.unwrap().steps.len(), 2);
    }
    let source = MODEL.replace("init { x = 0 }", "init { x = 7 }");
    let (checked, compilation) = compile(&source);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let jobs = &compilation.artifacts.jobs;
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    graph.properties.remove("small_t");
    inject(&mut graph, "timeout", &explorer);
    assert_eq!(
        report(&explorer, &checked, jobs, &graph, "small_t", None, false).actual,
        Actual::Counterexample
    );
}

#[test]
fn always_state_original_constraint_scan_remains_after_stop() {
    let source = MODEL
        .replace("spec main", "derived cap = x < 5\nspec main")
        .replace("allow Deadlock", "allow Deadlock\n  constraint cap");
    let (checked, compilation) = compile(&source);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let jobs = &compilation.artifacts.jobs;
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    graph.properties.remove("small_t");
    assert!(!graph.constraint_stopped.is_empty());
    inject(&mut graph, "timeout", &explorer);
    graph.deadline = None;
    assert_eq!(
        report(&explorer, &checked, jobs, &graph, "small_t", None, false).actual,
        Actual::Counterexample
    );
}

#[path = "always_stop_fair_tests.rs"]
mod fair;

#[test]
fn always_state_late_time_budget_uses_budget_note() {
    let (checked, compilation) = compile(MODEL);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let time = Arc::new(crate::budget::Budget::new(None, Some(60_000)).unwrap());
    let options = Options {
        budget: Some(Arc::clone(&time)),
        ..Options::default()
    };
    let graph = explore_graph(&explorer, "main", jobs, None, None, &options);
    let mut temporal = report(&explorer, &checked, jobs, &graph, "small_t", None, false);
    let mut safety = report(&explorer, &checked, jobs, &graph, "small_i", None, false);
    time.test_expire_time_budget();
    let stop = late_stop(&graph, &options, false, job(jobs, "small_t"), &temporal).unwrap();
    assert!(matches!(stop, reporting::Stop::Budget(_)));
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
    assert!(
        temporal
            .error
            .as_deref()
            .unwrap()
            .contains("the time budget")
    );
    same_witness(&safety, &temporal);
}

#[test]
fn always_state_finished_graph_deadline_does_not_stop_later_searches() {
    let (checked, compilation) = compile(MODEL);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    let temporal = report(&explorer, &checked, jobs, &graph, "small_t", None, false);
    let before = serde_json::to_value(&temporal).unwrap();
    let mut reports = HashMap::default();
    reports.insert(job(jobs, "small_t").name.clone(), temporal);
    graph.deadline = Some(Instant::now());
    let key = ("main".to_string(), "main".to_string(), false);
    let graphs = BTreeMap::from([(key.clone(), graph)]);
    let grouped = BTreeMap::from([(key.clone(), jobs.to_vec())]);
    let decided = std::collections::BTreeSet::new();
    let annotated = HashMap::default();
    assert!(!reconcile_all(
        &explorer,
        &graphs,
        &grouped,
        &decided,
        &mut reports,
        &Options::default(),
        &annotated
    ));
    assert_eq!(
        serde_json::to_value(&reports[&job(jobs, "small_t").name]).unwrap(),
        before
    );
    let time = Arc::new(crate::budget::Budget::new(None, Some(60_000)).unwrap());
    time.test_expire_time_budget();
    let options = Options {
        budget: Some(time),
        ..Options::default()
    };
    assert!(reconcile_all(
        &explorer,
        &graphs,
        &grouped,
        &decided,
        &mut reports,
        &options,
        &annotated
    ));
    let kept = &reports[&job(jobs, "small_t").name];
    assert_eq!(kept.actual, Actual::Counterexample);
    assert!(kept.replay.as_ref().unwrap().checked);
    assert!(kept.trace.as_ref().unwrap().end.is_none());
    assert!(kept.error.as_deref().unwrap().contains("the time budget"));
}
