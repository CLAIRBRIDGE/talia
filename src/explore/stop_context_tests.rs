use super::*;
use crate::{backend, budget::Budget, check, parser};
use std::cell::Cell;

thread_local! {
    static TRIGGER: Cell<Option<(bool, usize)>> = const { Cell::new(None) };
}

pub(super) fn before_poll(stop: StopContext<'_>, evaluation: bool) {
    let Some((target, remaining)) = TRIGGER.get() else {
        return;
    };
    if target != evaluation {
        return;
    }
    if remaining > 1 {
        TRIGGER.set(Some((target, remaining - 1)));
        return;
    }
    TRIGGER.set(None);
    if let Some(limit) = stop.limit {
        limit.cancelled.store(true, Ordering::Relaxed);
    } else {
        stop.budget.unwrap().test_expire_time_budget();
    }
}

fn fixture(source: &str, test: impl FnOnce(&core::Model, &Checked, &[Job])) {
    let checked = check::check(parser::parse("stop.tal", source).unwrap()).unwrap();
    let compiled = backend::compile(&checked, "Stop").unwrap();
    test(&compiled.source, &checked, &compiled.artifacts.jobs);
}

fn budget() -> Options {
    Options {
        budget: Some(Arc::new(Budget::new(None, Some(60000)).unwrap())),
        workers: 1,
        ..Options::default()
    }
}

const DUPLICATES: &str = "state x: Int
init { choose i in 1..256 { x = i - i } }
step { next {} }
invariant ok { x == 0 }
spec main { allow Deadlock }";

#[test]
fn stop_inside_constants_domains_and_initial_actions() {
    for source in [
        "const ps = list.permutations(1..6)\nstate x: Int\ninit { x = ps.size }",
        "state x: Int\ninit { choose s in set.subsets(1..10) { x = s.size } }",
        "state x: Int\ninit { choose i in 1..8 { choose j in 1..8 { choose k in 1..8 { x = i + j + k } } } }",
    ] {
        fixture(
            &format!("{source}\nstep {{ next {{}} }}\nspec main {{ allow Deadlock }}"),
            |model, checked, _| {
                let options = budget();
                let arena = ValueArena::default();
                let mut explorer = Explorer::new(model, checked, &arena);
                explorer.stop = Some(StopContext::new(&options, Instant::now(), None));
                TRIGGER.set(Some((true, 5)));
                let error = explorer.initial_states("main").unwrap_err();
                assert_eq!(error.stop, Some(StopCause::Budget), "{source}");
            },
        );
    }
}

#[test]
fn rejected_successors_poll_with_and_without_reuse() {
    fixture(
        "const ids = 1..512
state x: Int
init { x = ids.size }
action take(i) { require i > x
 next { x' = i } }
step { choose i in ids { take(i) } }
spec main { allow Deadlock }",
        |model, checked, _| {
            for no_buffers in [false, true] {
                let options = budget();
                let arena = ValueArena::default();
                let mut explorer = Explorer::new(model, checked, &arena);
                explorer.no_action_buffers = no_buffers;
                let states = explorer.initial_states("main").unwrap();
                explorer.stop = Some(StopContext::new(&options, Instant::now(), None));
                TRIGGER.set(Some((true, 4)));
                let error = explorer.successors("main", &states[0]).unwrap_err();
                assert_eq!(error.stop, Some(StopCause::Budget));
            }
        },
    );
}

#[test]
fn preview_cancellation_during_generation_and_duplicate_admission() {
    fixture(DUPLICATES, |model, checked, jobs| {
        for (evaluation, polls, admitted) in [(true, 7, 0), (false, 3, 1)] {
            let options = Options {
                workers: 1,
                ..Options::default()
            };
            let cancelled = AtomicBool::new(false);
            let limit = Some(ExploreLimit {
                cancelled: &cancelled,
                max_states: 2,
                max_duration: Duration::from_secs(60),
            });
            let arena = ValueArena::default();
            let mut explorer = Explorer::new(model, checked, &arena);
            let started = Instant::now();
            explorer.stop = Some(StopContext::new(&options, started, limit));
            TRIGGER.set(Some((evaluation, polls)));
            let graph =
                search_setup::prepare(&explorer, "main", jobs, None, &options, started, limit)
                    .err()
                    .unwrap();
            assert!(cancelled.load(Ordering::Relaxed));
            assert_eq!(graph.states.len(), admitted);
            assert!(
                graph.incomplete && !graph.interrupted && !graph.timed_out && graph.error.is_none()
            );
        }
    });
}

#[test]
fn preview_charges_only_distinct_initial_states() {
    fixture(
        &DUPLICATES.replace("i - i", "if i <= 200 { 0 } else { i }"),
        |model, checked, jobs| {
            let options = Options::default();
            let cancelled = AtomicBool::new(false);
            let limit = Some(ExploreLimit {
                cancelled: &cancelled,
                max_states: 2,
                max_duration: Duration::from_secs(60),
            });
            let arena = ValueArena::default();
            let explorer = Explorer::new(model, checked, &arena);
            let graph = search_setup::prepare(
                &explorer,
                "main",
                jobs,
                None,
                &options,
                Instant::now(),
                limit,
            )
            .err()
            .unwrap();
            assert!(graph.incomplete);
            assert_eq!(graph.states.len(), 2);
        },
    );
}

#[test]
fn deadlines_and_shared_budgets_have_different_reports() {
    fixture(DUPLICATES, |model, checked, jobs| {
        for simulation in [false, true] {
            for time_budget in [false, true] {
                let mut options = if time_budget {
                    budget()
                } else {
                    Options {
                        timeout: Some(Duration::ZERO),
                        ..Options::default()
                    }
                };
                if simulation {
                    options.simulation = Some(SimulationOptions {
                        behaviors: 1,
                        depth: 1,
                        seed: 1,
                    });
                }
                if time_budget {
                    TRIGGER.set(Some((true, 7)));
                }
                let report = checking::check_with_limit_on_evaluation_stack(
                    model, checked, jobs, None, false, &options,
                )
                .0;
                let job = report.jobs.iter().find(|j| j.property == "ok").unwrap();
                let cause = report.stopped.unwrap().cause;
                if time_budget {
                    assert_eq!(cause, "the time budget");
                    assert!(report.jobs.iter().any(|j| {
                        j.incomplete
                            .as_ref()
                            .is_some_and(|b| b.budget == "max_millis")
                    }));
                } else {
                    assert_eq!(cause, "the timeout");
                    assert!(matches!(job.actual, Actual::Timeout), "{job:?}");
                }
            }
        }
    });
}

#[test]
fn a_model_error_with_timeout_text_stays_an_error() {
    fixture(
        "state x: Int
init { x = if False { 1 } else { unreachable(\"timed out\") } }
step { next {} }
invariant valid { x == 1 }
spec main { allow Deadlock }",
        |model, checked, jobs| {
            let report = checking::check_with_limit_on_evaluation_stack(
                model,
                checked,
                jobs,
                None,
                false,
                &Options::default(),
            )
            .0;
            assert!(report.stopped.is_none());
            assert!(report.jobs.iter().any(|job| {
                job.actual == Actual::ToolError
                    && job
                        .error
                        .as_deref()
                        .is_some_and(|error| error.contains("reached unreachable: timed out"))
            }));
        },
    );
}

#[test]
fn a_preview_duration_is_independent_of_the_search_timeout() {
    fixture(DUPLICATES, |model, checked, jobs| {
        let cancelled = AtomicBool::new(false);
        let limit = Some(ExploreLimit {
            max_states: 10,
            max_duration: Duration::ZERO,
            cancelled: &cancelled,
        });
        let options = Options {
            timeout: Some(Duration::from_secs(60)),
            ..Options::default()
        };
        let report = checking::check_with_limit_on_evaluation_stack(
            model, checked, jobs, limit, false, &options,
        )
        .0;
        let job = report.jobs.iter().find(|job| job.property == "ok").unwrap();
        assert_eq!(job.actual, Actual::NotChecked);
        assert_eq!(job.error.as_deref(), Some("bounded preview incomplete"));
        assert!(job.incomplete.is_none());
    });
}
