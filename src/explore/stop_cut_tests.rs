use super::*;
use crate::{backend, check, parser};

const MODEL: &str = "state x: Int
init { x = 0 }
action up { require x < 3
  next { x' = x + 1 } }
step { up }
invariant small { x < 9 }
temporal live { eventually { x == 3 } }
spec main {
  fair up
}
";

fn job<'j>(jobs: &'j [Job], property: &str) -> &'j Job {
    jobs.iter().find(|job| job.property == property).unwrap()
}

fn with_graph(test: impl FnOnce(&mut Graph<'_>, &Job, &Job)) {
    let checked = check::check(parser::parse("stop-cut.tal", MODEL).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    assert!(search_complete(&graph));
    test(&mut graph, job(jobs, "small"), job(jobs, "live"));
}

#[test]
fn the_stop_of_a_job_after_a_cut_follows_the_flags_and_the_job() {
    with_graph(|graph, safety, liveness| {
        graph.timed_out = true;
        let timeout = |graph: &Graph<'_>, job| stop_for_job(graph, job, None);
        assert!(matches!(timeout(graph, safety), Some(Stop::Timeout)));
        graph.liveness_cut = true;
        assert!(timeout(graph, safety).is_none());
        assert!(matches!(timeout(graph, liveness), Some(Stop::Timeout)));
        graph.timed_out = false;
        graph.interrupted = true;
        assert!(timeout(graph, safety).is_none());
        assert!(matches!(timeout(graph, liveness), Some(Stop::Interrupt)));
        graph.timed_out = true;
        graph.interrupted = false;
        let details = crate::budget::Incomplete {
            budget: "max_millis",
            states: 0,
            transitions: 0,
            elapsed_ms: 0,
        };
        assert!(stop_for_job(graph, safety, Some(&details)).is_none());
        assert!(matches!(
            stop_for_job(graph, liveness, Some(&details)),
            Some(Stop::Budget(_))
        ));
        graph.liveness_cut = false;
        assert!(matches!(
            stop_for_job(graph, safety, Some(&details)),
            Some(Stop::Budget(_))
        ));
        graph.liveness_cut = true;
        graph.incomplete = true;
        assert!(matches!(timeout(graph, safety), Some(Stop::Timeout)));
        graph.incomplete = false;
        graph.stopped_job = Some((safety.property.clone(), safety.spec.clone()));
        assert!(matches!(timeout(graph, safety), Some(Stop::Timeout)));
        graph.stopped_job = None;
        assert!(timeout(graph, safety).is_none());
    });
}

#[test]
fn an_interrupt_keeps_a_result_only_after_a_complete_search_of_this_graph() {
    with_graph(|graph, safety, liveness| {
        assert!(interrupt_keeps_result(graph, safety));
        assert!(!interrupt_keeps_result(graph, liveness));
        graph.stopped_job = Some((safety.property.clone(), safety.spec.clone()));
        assert!(!search_complete(graph));
        assert!(!interrupt_keeps_result(graph, safety));
        graph.stopped_job = None;
        graph.incomplete = true;
        assert!(!interrupt_keeps_result(graph, safety));
        graph.liveness_cut = true;
        assert!(interrupt_keeps_result(graph, safety));
    });
}
