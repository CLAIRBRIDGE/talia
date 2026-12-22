use super::*;

fn assert_budget_report(report: &JobReport, job: &Job, budget: &crate::budget::Incomplete) {
    assert_eq!(report.actual, Actual::NotChecked, "{report:#?}");
    assert!(!report.matched);
    assert_eq!(report.reason.as_deref(), Some("budget exhausted"));
    assert!(report.error.is_none());
    assert!(report.trace.is_none());
    assert!(report.replay.is_none());
    assert_eq!(report.incomplete.as_ref().unwrap().budget, budget.budget);
    let expected = check_budget::stopped(
        job,
        Some(budget.clone()),
        report.states.zip(report.transitions),
    );
    assert_eq!(
        serde_json::to_value(report).unwrap(),
        serde_json::to_value(expected).unwrap()
    );
}

#[test]
fn state_budget_reports_match_base_on_each_search_path() {
    let source = include_str!("../../tests/fixtures/batch-publication/temporal-resource.tal")
        .replace("\n  allow Deadlock", "");
    let checked = check::check(parser::parse("budget-prefix.tal", &source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let safety_jobs: Vec<_> = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| job.kind != "temporal")
        .cloned()
        .collect();
    for ordered in [false, true] {
        for disabled in [false, true] {
            for workers in [1, 4] {
                let arena = ValueArena::default();
                let explorer = Explorer::new(&compilation.source, &checked, &arena);
                let options = Options {
                    workers,
                    budget: Some(Arc::new(
                        crate::budget::Budget::new(Some(14), None).unwrap(),
                    )),
                    disabled_optimizations: DisabledOptimizations {
                        batch_publication: disabled,
                        ..DisabledOptimizations::default()
                    },
                    ..Options::default()
                };
                let jobs = if ordered {
                    &compilation.artifacts.jobs
                } else {
                    &safety_jobs
                };
                let mut graph = explore_graph(&explorer, "main", jobs, None, None, &options);
                let mut properties: Vec<_> = graph.properties.iter().collect();
                properties.sort();
                let mut stopped: Vec<_> = graph.stopped_always.iter().collect();
                stopped.sort();
                let found = format!(
                    "ordered={ordered} disabled={disabled} workers={workers}: states {} transitions {} initial {} properties {properties:?} \
                     stopped_always {stopped:?} structural {:?} deadlock {:?} incomplete {} rank of the first violation {:?}",
                    graph.states.len(),
                    graph.transitions,
                    graph.initial_count,
                    graph.structural_failure,
                    graph.deadlock,
                    graph.incomplete,
                    graph
                        .properties
                        .get("unchanged_state")
                        .map(|state| graph_read::check_rank(&graph, *state))
                );
                eprintln!("{found}");
                assert!(graph.incomplete, "{found}");
                assert_eq!(graph.states.len(), 14, "{found}");
                for budget in ["max_states", "max_millis"] {
                    let details = crate::budget::Incomplete {
                        budget,
                        states: 14,
                        transitions: graph.transitions as u64,
                        elapsed_ms: 0,
                    };
                    let tie = graph.properties.get("unchanged_state").map_or(0, |state| {
                        graph_read::check_rank(&graph, *state).saturating_sub(1)
                    });
                    for parity in [false, true] {
                        for deadlock in [None, Some(tie)] {
                            graph.deadlock = deadlock;
                            for job in &compilation.artifacts.jobs {
                                let report = report_job(
                                    &explorer,
                                    &checked,
                                    job,
                                    &graph,
                                    false,
                                    false,
                                    None,
                                    parity,
                                    Some(&details),
                                );
                                if job.kind == "temporal"
                                    && (job.property != "unchanged"
                                        || !graph.stopped_always.contains_key(&job.property))
                                {
                                    assert_budget_report(&report, job, &details);
                                } else if matches!(
                                    job.property.as_str(),
                                    "unchanged_state" | "unchanged"
                                ) {
                                    assert_eq!(
                                        report.actual,
                                        Actual::Counterexample,
                                        "{found}; job {} {}; graph.deadlock {:?}; parity {parity}; budget {budget}; deadlock {deadlock:?}",
                                        job.kind,
                                        job.property,
                                        graph.deadlock
                                    );
                                    assert_eq!(report.trace.as_ref().unwrap().steps.len(), 2);
                                    assert!(report.incomplete.is_none());
                                } else if deadlock.is_some() {
                                    assert_eq!(report.actual, Actual::Deadlock);
                                    assert!(report.trace.is_some());
                                    assert!(report.incomplete.is_none());
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn late_budget_keeps_state_always_and_replaces_other_temporal_results() {
    let source = r#"
state n: Int
init { n = 0 }
action advance { require n < 2
  next { n' = n + 1 } }
step { advance }
invariant below_two { n < 2 }
reach two { n == 2 }
temporal eventually_two { eventually { n == 2 } }
temporal always_below_two { always { n < 2 } }
temporal tautology { always { True } }
spec main {}
"#;
    let checked = check::check(parser::parse("late-budget.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    for disabled in [false, true] {
        let arena = ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let options = Options {
            disabled_optimizations: DisabledOptimizations {
                batch_publication: disabled,
                ..DisabledOptimizations::default()
            },
            ..Options::default()
        };
        let graph = explore_graph(
            &explorer,
            "main",
            &compilation.artifacts.jobs,
            None,
            None,
            &options,
        );
        for budget in ["max_states", "max_millis"] {
            let details = crate::budget::Incomplete {
                budget,
                states: graph.states.len() as u64,
                transitions: graph.transitions as u64,
                elapsed_ms: 0,
            };
            for parity in [false, true] {
                for job in &compilation.artifacts.jobs {
                    let mut report = report_job(
                        &explorer, &checked, job, &graph, false, false, None, parity, None,
                    );
                    let expected = match job.property.as_str() {
                        "below_two" | "always_below_two" => Actual::Counterexample,
                        "two" => Actual::Witness,
                        "tautology" => Actual::Deadlock,
                        _ => Actual::Deadlock,
                    };
                    assert_eq!(report.actual, expected, "{report:#?}");
                    let trace = report.trace.clone();
                    let own = Some((graph.states.len() as u64, graph.transitions));
                    search_setup::always_stop::after_late_stop(
                        &explorer,
                        &graph,
                        job,
                        &mut report,
                        &reporting::Stop::Budget(details.clone()),
                        own,
                        parity,
                        || (false, None),
                    );
                    if job.kind == "temporal" && job.property != "always_below_two" {
                        assert_budget_report(&report, job, &details);
                    } else {
                        assert_eq!(report.actual, expected);
                        assert!(report.trace.is_some());
                        assert_eq!(
                            serde_json::to_value(&report.trace).unwrap(),
                            serde_json::to_value(&trace).unwrap()
                        );
                    }
                }
            }
        }
    }
}
