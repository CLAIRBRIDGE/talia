use super::*;
use crate::{backend, check, parser};

const MODEL: &str = "state x: Int
init { x = 0 }
action up { require x < 3
  next { x' = x + 1 } }
step { up }
invariant small { x < 9 }
spec main {
  fair up
}
";

fn with_graph(test: impl FnOnce(&mut Graph<'_>)) {
    let checked = check::check(parser::parse("record.tal", MODEL).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    test(&mut graph);
}

fn watch(options: &Options) -> Watch<'_, '_> {
    Watch {
        options,
        started: Instant::now(),
        limit: None,
    }
}

#[test]
fn a_real_expired_timeout_records_only_timed_out() {
    with_graph(|graph| {
        let options = Options {
            timeout: Some(Duration::ZERO),
            ..Options::default()
        };
        graph.deadline = Some(Instant::now());
        watch(&options).record(graph);
        assert!(graph.timed_out);
        assert!(!graph.incomplete && !graph.interrupted);
    });
}

#[test]
fn a_recorded_stop_stays_as_it_is_and_a_cut_with_no_cause_is_incomplete() {
    with_graph(|graph| {
        let options = Options::default();
        graph.timed_out = true;
        watch(&options).record(graph);
        assert!(graph.timed_out && !graph.incomplete);
        graph.timed_out = false;
        watch(&options).record(graph);
        assert!(graph.incomplete && !graph.timed_out);
    });
}

#[test]
fn the_sweep_ceiling_is_the_stop_of_a_default_run_and_the_limit_otherwise() {
    let mib = 1024 * 1024;
    let explicit = Options {
        memory_limit_mb: Some(100),
        ..Options::default()
    };
    assert_eq!(sweep_ceiling(&explicit), Some(100 * mib));
    let default = Options {
        memory_limit_mb: Some(100),
        memory_stop_mb: Some(120),
        ..Options::default()
    };
    assert_eq!(sweep_ceiling(&default), Some(120 * mib));
    let mut off = default.clone();
    off.disabled_optimizations.sweep_ceiling = true;
    assert_eq!(sweep_ceiling(&off), Some(100 * mib));
    let below = Options {
        memory_limit_mb: Some(100),
        memory_stop_mb: Some(80),
        ..Options::default()
    };
    assert_eq!(sweep_ceiling(&below), Some(100 * mib));
    let forced = Options {
        memory_limit_mb: Some(0),
        memory_stop_mb: Some(120),
        ..Options::default()
    };
    assert_eq!(sweep_ceiling(&forced), Some(0));
    assert_eq!(sweep_ceiling(&Options::default()), None);
}
