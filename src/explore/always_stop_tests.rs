use super::*;
use crate::{backend, check, parser};

const MODEL: &str = "state x: Int
init { x = 0 }
action jump { require x == 0
  next { x' = 7 } }
action advance { require x >= 7 && x < 9
  next { x' = x + 1 } }
step { choose { jump
  advance } }
invariant small_i { x < 5 }
temporal small_t { always { x < 5 } }
temporal nested { always { eventually { x < 5 } } }
temporal step_body { always { eventually { x' < 5 } } }
temporal step_atom { eventually { always { jump } } }
temporal live { eventually { x == 100 } }
temporal combined { always { x < 5 } && eventually { x == 100 } }
temporal normalized { !eventually { x >= 5 } }
spec main {
  allow Deadlock
  expect Counterexample for small_i, small_t
}
";

fn compile(source: &str) -> (Checked, backend::Compilation) {
    let checked = check::check(parser::parse("always-stop.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

#[test]
fn always_step_body_is_rejected_by_the_compiler() {
    for body in ["x' < 5", "jump"] {
        let source = format!(
            "state x: Int\ninit {{ x = 0 }}\naction jump {{ next {{ x' = 7 }} }}\nstep {{ jump }}\ntemporal invalid {{ always {{ {body} }} }}\nspec main {{\n  allow Deadlock\n}}\n"
        );
        let parsed = parser::parse("always-step.tal", &source).unwrap();
        let error = check::check(parsed)
            .err()
            .expect("a direct step body is illegal");
        assert_eq!(
            error.message,
            "temporal properties read a step only in always { eventually { ... } } or eventually { always { ... } }; a property about every step is an invariant that reads x'"
        );
    }
}

fn job<'j>(jobs: &'j [Job], property: &str) -> &'j Job {
    jobs.iter().find(|job| job.property == property).unwrap()
}

fn report<'a>(
    explorer: &Explorer<'a>,
    checked: &Checked,
    jobs: &[Job],
    graph: &Graph<'a>,
    property: &str,
    budget: Option<&crate::budget::Incomplete>,
    parity: bool,
) -> JobReport {
    report_job(
        explorer,
        checked,
        job(jobs, property),
        graph,
        false,
        false,
        None,
        parity,
        budget,
    )
}

fn budget(graph: &Graph<'_>, kind: &'static str) -> crate::budget::Incomplete {
    crate::budget::Incomplete {
        budget: kind,
        states: graph.states.len() as u64,
        transitions: graph.transitions as u64,
        elapsed_ms: 0,
    }
}

fn inject(graph: &mut Graph<'_>, kind: &str, explorer: &Explorer<'_>) {
    graph.timed_out = kind == "timeout";
    graph.interrupted = matches!(kind, "interrupt" | "memory-watch");
    graph.incomplete = matches!(kind, "max_states" | "max_millis" | "preview");
    graph.error = match kind {
        "memory" => Some(engine_error(
            explorer,
            "memory limit reached at boundary".into(),
        )),
        "depth" => Some(engine_error(
            explorer,
            "recursive evaluation exceeded the depth limit of 2048 calls".into(),
        )),
        "disk" => Some(engine_error(
            explorer,
            "spill disk limit reached at boundary".into(),
        )),
        _ => None,
    };
    graph.deadline = Some(Instant::now());
}

fn same_witness(safety: &JobReport, temporal: &JobReport) {
    assert_eq!(temporal.actual, safety.actual, "{temporal:#?}");
    assert_eq!(temporal.matched, safety.matched);
    assert_eq!(temporal.error, safety.error);
    assert_eq!(temporal.reason, safety.reason);
    assert_eq!(temporal.states, safety.states);
    assert_eq!(temporal.transitions, safety.transitions);
    assert_eq!(
        serde_json::to_value(&temporal.trace).unwrap(),
        serde_json::to_value(&safety.trace).unwrap()
    );
    assert!(temporal.trace.as_ref().unwrap().end.is_none());
    let replay = temporal.replay.as_ref().unwrap();
    assert!(replay.checked, "{replay:#?}");
    assert_eq!(replay.end, trace::ReplayEnd::Invariant);
}

#[test]
fn always_state_stop_matrix() {
    let source = MODEL.replace(
        "init { x = 0 }",
        "state lane: Int\ninit { choose value in 0..5 { lane = value\n x = 0 } }",
    );
    let (checked, compilation) = compile(&source);
    let jobs = &compilation.artifacts.jobs;
    for deterministic in [false, true] {
        for workers in [1, 4] {
            for fingerprint in [false, true] {
                for disabled in [
                    DisabledOptimizations::default(),
                    DisabledOptimizations {
                        batch_publication: true,
                        ..DisabledOptimizations::default()
                    },
                    DisabledOptimizations {
                        parallel_publish: true,
                        ..DisabledOptimizations::default()
                    },
                    DisabledOptimizations {
                        dynamic_expansion: true,
                        ..DisabledOptimizations::default()
                    },
                    DisabledOptimizations {
                        worker_pool: true,
                        ..DisabledOptimizations::default()
                    },
                    DisabledOptimizations {
                        level_disk: true,
                        ..DisabledOptimizations::default()
                    },
                    DisabledOptimizations {
                        spill_io: true,
                        ..DisabledOptimizations::default()
                    },
                    DisabledOptimizations {
                        direct_io: true,
                        ..DisabledOptimizations::default()
                    },
                    DisabledOptimizations {
                        liveness_search: true,
                        ..DisabledOptimizations::default()
                    },
                    DisabledOptimizations {
                        liveness_poll: true,
                        ..DisabledOptimizations::default()
                    },
                    DisabledOptimizations::all(),
                ] {
                    let arena = ValueArena::default();
                    let mut explorer = Explorer::new(&compilation.source, &checked, &arena);
                    crate::explore::checking::apply_switches(&mut explorer, disabled);
                    let options = Options {
                        workers,
                        deterministic,
                        fingerprint,
                        disabled_optimizations: disabled,
                        ..Options::default()
                    };
                    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &options);
                    assert_eq!(graph.properties["small_i"], graph.properties["small_t"]);
                    for kind in [
                        "timeout",
                        "max_millis",
                        "max_states",
                        "interrupt",
                        "memory-watch",
                        "memory",
                        "disk",
                        "depth",
                        "preview",
                    ] {
                        inject(&mut graph, kind, &explorer);
                        let details = budget(
                            &graph,
                            if kind == "max_states" {
                                "max_states"
                            } else {
                                "max_millis"
                            },
                        );
                        let details =
                            matches!(kind, "max_states" | "max_millis").then_some(&details);
                        for parity in [false, true] {
                            let safety = report(
                                &explorer, &checked, jobs, &graph, "small_i", details, parity,
                            );
                            let temporal = report(
                                &explorer, &checked, jobs, &graph, "small_t", details, parity,
                            );
                            assert_eq!(temporal.actual, Actual::Counterexample);
                            same_witness(&safety, &temporal);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn always_state_before_violation_and_unpublished_state_stay_undecided() {
    let (checked, compilation) = compile(MODEL);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let jobs = &compilation.artifacts.jobs;
    for limit in [1, 2] {
        let cancelled = AtomicBool::new(false);
        let at = limit;
        let limit = ExploreLimit {
            max_duration: Duration::from_secs(60),
            max_states: limit,
            cancelled: &cancelled,
        };
        let mut graph = explore_graph(
            &explorer,
            "main",
            jobs,
            None,
            Some(limit),
            &Options::default(),
        );
        assert_eq!(graph.properties.contains_key("small_i"), at == 2);
        assert_eq!(graph.properties.contains_key("small_t"), at == 2);
        if at == 2 {
            continue;
        }
        for (kind, actual) in [
            ("timeout", Actual::Timeout),
            ("interrupt", Actual::ToolError),
            ("memory", Actual::ToolError),
            ("disk", Actual::ToolError),
            ("depth", Actual::ToolError),
            ("max_millis", Actual::NotChecked),
        ] {
            inject(&mut graph, kind, &explorer);
            let details = budget(&graph, "max_millis");
            let stopped = report(
                &explorer,
                &checked,
                jobs,
                &graph,
                "small_t",
                (kind == "max_millis").then_some(&details),
                false,
            );
            assert_eq!(stopped.actual, actual, "{stopped:#?}");
            assert!(stopped.trace.is_none());
        }
    }
}

#[test]
fn always_state_excludes_other_forms() {
    let (checked, compilation) = compile(MODEL);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let jobs = &compilation.artifacts.jobs;
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    for property in [
        "nested",
        "step_body",
        "step_atom",
        "live",
        "combined",
        "normalized",
    ] {
        assert!(body(&explorer, job(jobs, property)).is_none());
        assert!(!graph.properties.contains_key(property));
        for (kind, actual) in [
            ("timeout", Actual::Timeout),
            ("interrupt", Actual::ToolError),
            ("max_millis", Actual::NotChecked),
        ] {
            inject(&mut graph, kind, &explorer);
            let details = budget(&graph, "max_millis");
            let stopped = report(
                &explorer,
                &checked,
                jobs,
                &graph,
                property,
                (kind == "max_millis").then_some(&details),
                false,
            );
            assert_eq!(stopped.actual, actual, "{stopped:#?}");
            assert!(stopped.trace.is_none());
        }
    }
}

#[test]
fn always_state_constraints_and_view_use_invariant_witness() {
    for clause in ["constraint cap", "action constraint x' < 5", "view visible"] {
        let source = MODEL
            .replace(
                "spec main",
                "derived cap = x < 5\nderived visible = x\nspec main",
            )
            .replace("allow Deadlock", &format!("allow Deadlock\n  {clause}"));
        let (checked, compilation) = compile(&source);
        let jobs = &compilation.artifacts.jobs;
        let arena = ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
        assert_eq!(graph.properties["small_i"], graph.properties["small_t"]);
        inject(&mut graph, "timeout", &explorer);
        same_witness(
            &report(&explorer, &checked, jobs, &graph, "small_i", None, false),
            &report(&explorer, &checked, jobs, &graph, "small_t", None, false),
        );
    }
}

#[test]
fn always_state_completed_reports_ignore_auxiliary_facts() {
    let (checked, compilation) = compile(MODEL);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    let before: Vec<_> = jobs
        .iter()
        .map(|job| {
            serde_json::to_value(report_job(
                &explorer, &checked, job, &graph, false, false, None, false, None,
            ))
            .unwrap()
        })
        .collect();
    graph.properties.remove("small_t");
    graph.stopped_always.clear();
    let after: Vec<_> = jobs
        .iter()
        .map(|job| {
            serde_json::to_value(report_job(
                &explorer, &checked, job, &graph, false, false, None, false, None,
            ))
            .unwrap()
        })
        .collect();
    assert_eq!(before, after);
}

#[test]
fn always_state_replay_rejects_corruption() {
    let (checked, compilation) = compile(MODEL);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    inject(&mut graph, "timeout", &explorer);
    let valid = report(&explorer, &checked, jobs, &graph, "small_t", None, false);
    for mutation in ["edge", "end", "loop"] {
        let mut broken = valid.clone();
        let trace = broken.trace.as_mut().unwrap();
        match mutation {
            "edge" => trace.steps[1].action.name = "absent".into(),
            "end" => {
                trace.steps.truncate(1);
            }
            "loop" => trace.end = Some(trace::TraceEnd::Loop { step: 0 }),
            _ => unreachable!(),
        }
        crate::explore::checking::replay_stopped_always(
            &explorer,
            job(jobs, "small_t"),
            &mut broken,
        );
        assert_eq!(broken.actual, Actual::ToolError, "{mutation}: {broken:#?}");
        assert!(!broken.replay.unwrap().checked);
    }
}

#[cfg(feature = "native")]
#[path = "always_stop_modes_tests.rs"]
mod modes;

#[test]
fn always_state_unreadable_body_cannot_be_rescued_by_a_later_state() {
    let source = MODEL.replace("always { x < 5 }", "always { 1 // x > 0 }");
    let (checked, compilation) = compile(&source);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    assert!(!graph.stopped_always["small_t"]);
    assert!(!graph.properties.contains_key("small_t"));
    inject(&mut graph, "timeout", &explorer);
    assert_eq!(
        report(&explorer, &checked, jobs, &graph, "small_t", None, false).actual,
        Actual::Timeout
    );
}

#[test]
fn always_state_shared_read_uses_invariant_diagnostics() {
    let source = "const big = 2147483648\nstate x: Int\ninit { x = 0 }\naction up { require x < 1\n next { x' = x + 1 } }\nstep { up }\ntemporal small { always { x + big > 0 } }\nspec main {\n allow Deadlock\n}\n";
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    assert!(explorer.integer_range.warning().is_some());
    assert_eq!(
        report(&explorer, &checked, jobs, &graph, "small", None, false).actual,
        Actual::Holds
    );
    assert_eq!(
        explorer.integer_range.warning().unwrap().value,
        Some(trace::Value::Int("2147483648".into()))
    );
}

#[path = "always_stop_isolation_tests.rs"]
mod isolation;

#[path = "always_stop_round4_tests.rs"]
mod round4;
