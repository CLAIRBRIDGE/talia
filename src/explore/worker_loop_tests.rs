use super::*;
use crate::{backend, check, parser};

#[test]
fn worker_switches_keep_results() {
    let source = r#"
state a: Int
state b: Int
init { a = 0
  b = 0 }
action go(d: Int) { next { a' = (a + d) % 60
  b' = (b + 1) % 3 } }
step { choose d in 1..3 { go(d) } }
pub derived small = a < 50
invariant bounded { a < 60 }
spec main {
  constraint small
  check bounded
  expect Holds for bounded
}
"#;
    let checked = check::check(parser::parse("worker-switches.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "WorkerSwitches").unwrap();
    let jobs = &compilation.artifacts.jobs;
    let report = |workers, disabled_optimizations| {
        check_with_options(
            &compilation.source,
            &checked,
            jobs,
            &Options {
                workers,
                disabled_optimizations,
                ..Options::default()
            },
            true,
        )
    };
    let baseline = report(1, DisabledOptimizations::default());
    let switches = [
        DisabledOptimizations::default(),
        DisabledOptimizations {
            classification_cache: true,
            ..Default::default()
        },
        DisabledOptimizations {
            frontier_order: true,
            ..Default::default()
        },
        DisabledOptimizations {
            worker_pool: true,
            ..Default::default()
        },
    ];
    for disabled in switches {
        for workers in [1, 4] {
            let report = report(workers, disabled);
            for (actual, expected) in report.jobs.iter().zip(&baseline.jobs) {
                assert_eq!(actual.actual, expected.actual, "{disabled:?}");
                assert_eq!(actual.states, expected.states, "{disabled:?}");
                assert_eq!(actual.transitions, expected.transitions, "{disabled:?}");
            }
        }
    }
}

#[test]
fn cancelled_claim_on_the_last_level_is_not_a_full_search() {
    let source = r#"
state x: Int
init { x = 0 }
action first {
  require x == 0
  next { x' = 1 }
}
action second {
  require x == 1
  next { x' = 2 }
}
step {
  choose {
    first
    second
  }
}
invariant below_two { x < 2 }
spec main {
  allow Deadlock
}
"#;
    let checked = check::check(parser::parse("cancelled-claim.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "CancelledClaim").unwrap();
    let jobs = &compilation.artifacts.jobs;
    let report = |cancel_claim_at| {
        check_with_options(
            &compilation.source,
            &checked,
            jobs,
            &Options {
                workers: 1,
                cancel_claim_at,
                ..Options::default()
            },
            true,
        )
    };
    let job = |report: &Report, property: &str| {
        report
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap()
            .actual
            .clone()
    };
    let full = report(None);
    assert_eq!(job(&full, "below_two"), Actual::Counterexample);
    let count = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(2));
    let cancelled = report(Some(count.clone()));
    assert_eq!(count.load(std::sync::atomic::Ordering::Relaxed), 0);
    assert_ne!(job(&cancelled, "below_two"), Actual::Counterexample);
    for job in &cancelled.jobs {
        assert!(!job.matched, "{}: {:?}", job.property, job.actual);
        assert_ne!(job.actual, Actual::Holds, "{}", job.property);
    }
}

fn compare(source: &str) {
    let checked = check::check(parser::parse("worker-loop.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "WorkerLoop").unwrap();
    let jobs: Vec<_> = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| job.kind != "temporal")
        .cloned()
        .collect();
    let baseline = check_with_options(
        &compilation.source,
        &checked,
        &jobs,
        &Options {
            workers: 1,
            deterministic: true,
            ..Options::default()
        },
        true,
    );
    for workers in [1, 12] {
        for fingerprint in [false, true] {
            for memory_limit_mb in [None, Some(0)] {
                let report = check_with_options(
                    &compilation.source,
                    &checked,
                    &jobs,
                    &Options {
                        workers,
                        fingerprint,
                        memory_limit_mb,
                        ..Options::default()
                    },
                    true,
                );
                let (notes, clauses): (Vec<_>, Vec<_>) = report
                    .clauses
                    .iter()
                    .cloned()
                    .partition(|clause| clause.starts_with("full states, no fingerprints:"));
                assert!(notes.len() <= usize::from(fingerprint), "{notes:?}");
                assert_eq!(clauses, baseline.clauses);
                assert_eq!(report.jobs.len(), baseline.jobs.len());
                for (actual, expected) in report.jobs.iter().zip(&baseline.jobs) {
                    assert_eq!(
                        actual.actual, expected.actual,
                        "{}: {actual:#?}",
                        actual.property
                    );
                    assert_eq!(actual.states, expected.states, "{}", actual.property);
                    assert_eq!(
                        actual.transitions, expected.transitions,
                        "{}",
                        actual.property
                    );
                    assert_eq!(actual.error, expected.error, "{}", actual.property);
                    assert_eq!(
                        actual.trace.as_ref().map(|trace| trace.steps.len()),
                        expected.trace.as_ref().map(|trace| trace.steps.len()),
                        "{}",
                        actual.property
                    );
                    assert_eq!(actual.transitions_by_site, expected.transitions_by_site);
                }
            }
        }
    }
}

#[test]
fn safety_workers_preserve_constraint_view_counts_and_shortest_witnesses() {
    for source in [
        include_str!("../../tests/fixtures/constraints/state.tal"),
        include_str!("../../tests/fixtures/constraints/action.tal"),
        include_str!("../../tests/fixtures/constraints/several-start.tal"),
        include_str!("../../tests/fixtures/constraints/combined.tal"),
        include_str!("../../tests/fixtures/constraints/view.tal"),
        include_str!("../../tests/fixtures/symmetry/multi-orbit.tal"),
        include_str!("../../tests/fixtures/contracts/asserts.tal"),
    ] {
        compare(source);
    }
}

#[test]
fn safety_workers_deduplicate_destinations_and_keep_shortest_parents() {
    compare(
        r#"
state x: 0..4
state y: 0..4
init { x = 0
 y = 0 }
action left { require x < 4
 next { x' = x + 1 } }
action duplicate { require x < 4
 next { x' = x + 1 } }
action right { require y < 4
 next { y' = y + 1 } }
step { choose { left
 duplicate
 right } }
invariant bounded { x + y < 7 }
reach corner { x == 4 && y == 4 }
spec main { allow Deadlock }
"#,
    );
}

#[test]
fn parallel_state_budget_caps_storage_and_keeps_parent_links_valid() {
    let source = r#"
state x: 0..20
state y: 0..20
init { x = 0
 y = 0 }
action left { require x < 20
 next { x' = x + 1 } }
action right { require y < 20
 next { y' = y + 1 } }
step { choose { left
 right } }
invariant safe { x <= 20 && y <= 20 }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("worker-budget.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "WorkerBudget").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let graph = explore_graph(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        None,
        &Options {
            workers: 12,
            budget: Some(Arc::new(crate::budget::Budget::new(Some(8), None).unwrap())),
            memory_limit_mb: Some(0),
            ..Options::default()
        },
    );
    assert!(graph.incomplete);
    assert_eq!(graph.states.len(), 8);
    assert_eq!(graph.parents.len(), 8);
    for id in 0..graph.parents.len() {
        if let Some(parent) = graph.parents.get(id).unwrap().unwrap() {
            assert!(parent.state() < id);
            assert!((parent.label as usize) < graph.labels.len());
        }
    }
}

#[test]
fn stopped_initial_states_still_enforce_spill_disk_budget() {
    let source = include_str!("../../tests/fixtures/constraints/several-start.tal");
    let checked = check::check(parser::parse("worker-spill.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "WorkerSpill").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    for deterministic in [false, true] {
        let graph = explore_graph(
            &explorer,
            "main",
            &compilation.artifacts.jobs,
            None,
            None,
            &Options {
                workers: 12,
                deterministic,
                memory_limit_mb: Some(0),
                disk_limit_bytes: Some(0),
                ..Options::default()
            },
        );
        assert_eq!(
            graph.error.as_ref().map(|error| error.message.as_str()),
            Some("spill disk limit reached at 1 states (0 MB)")
        );
        assert_eq!(graph.states.len(), 1);
    }
}

#[test]
fn budget_stop_reports_only_states_that_pass_the_state_constraint() {
    let source = r#"
state x: 0..1
state y: 0..20
init { choose n in 0..1 { x = n
 y = 0 } }
step { next { y' = y + 1 } }
derived accepted = x == 1
invariant safe { y <= 20 }
spec main { constraint accepted
 allow Deadlock }
"#;
    let successor_source = r#"
state x: 0..1
state y: 0..20
init { x = 1
 y = 0 }
step { choose { next { x' = 0 }
 next { y' = y + 1 } } }
derived accepted = x == 1
invariant safe { y <= 20 }
spec main { constraint accepted
 allow Deadlock }
"#;
    for (source, initial_rejected) in [(source, true), (successor_source, false)] {
        let checked =
            check::check(parser::parse("constraint-budget.tal", source).unwrap()).unwrap();
        let compilation = backend::compile(&checked, "ConstraintBudget").unwrap();
        for workers in [1, 12] {
            for deterministic in [false, true] {
                for max_states in [6] {
                    let report = check_with_options(
                        &compilation.source,
                        &checked,
                        &compilation.artifacts.jobs,
                        &Options {
                            workers,
                            deterministic,
                            budget: Some(Arc::new(
                                crate::budget::Budget::new(Some(max_states), None).unwrap(),
                            )),
                            ..Options::default()
                        },
                        false,
                    );
                    let expected = if initial_rejected {
                        if max_states == 1 { 0 } else { 5 }
                    } else {
                        max_states.div_ceil(2)
                    };
                    assert!(!report.jobs.is_empty());
                    for job in &report.jobs {
                        let stop = job
                            .incomplete
                            .as_ref()
                            .expect("state budget must stop the run");
                        assert_eq!(stop.budget, "max_states");
                        if !initial_rejected {
                            assert!((3..=4).contains(&stop.states), "{stop:?}");
                        } else {
                            assert_eq!(
                                stop.states, expected,
                                "{workers} workers, deterministic={deterministic}, initial_rejected={initial_rejected}"
                            );
                        }
                        assert_eq!(job.states, Some(stop.states));
                    }
                }
            }
        }
    }
}
