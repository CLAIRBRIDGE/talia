use super::*;
use crate::check::{check as check_model, check_with_names};
use crate::{backend, modules, parser};

const STEPS: &str = "state n: Int
init { n = 0 }
action up {
  require n < 3
  next { n' = n + 1 }
}
action leap {
  require n == 1
  next { n' = n + 2 }
}
step {
  choose {
    up
    leap
  }
}
invariant small { n < 2 }
invariant slow { n' <= n + 1 }
reach two { n == 2 }
spec main { allow Deadlock }
";

const ASSERT: &str = "state n: Int
init { n = 0 }
action up {
  require n < 3
  assert below_two { n < 2 }
  next { n' = n + 1 }
}
step { up }
spec main { allow Deadlock }
";

const DEADLOCK: &str = "state n: Int
init { n = 0 }
action up {
  require n < 2
  next { n' = n + 1 }
}
step { up }
invariant fine { n < 9 }
spec main {}
";

const CLAUSES: &str = "state n: Int
init { n = 0 }
action up {
  require n < 4
  next { n' = n + 1 }
}
step { up }
derived low = n < 2
invariant small { n < 2 }
invariant tiny { n < 3 }
spec bounded {
  constraint low
  allow Deadlock
}
spec stepped {
  action constraint n' < 2 || n < 1
  allow Deadlock
}
";

const VIEW: &str = "state n: Int
state m: Int
init {
  n = 0
  m = 0
}
action up {
  require n < 3
  next { n' = n + 1 }
}
action flip { next { m' = 1 - m } }
step {
  choose {
    up
    flip
  }
}
derived seen = n
invariant small { n < 3 }
spec main {
  view seen
  allow Deadlock
}
";

const SYMMETRY: &str = "type Node {
  A
  B
}
const nodes = Node
state on[nodes]: Bool
state count: Int
init {
  on = {node in nodes |-> False}
  count = 0
}
action set(node: Node) {
  require !on[node]
  next {
    on'[node] = True
    count' = count + 1
  }
}
step { choose node in nodes { set(node) } }
invariant one { count < 2 }
spec main {
  symmetric nodes
  allow Deadlock
}
";

fn compile(source: &str) -> (Checked, backend::Compilation) {
    let checked = check_model(parser::parse("replay.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn checked_with(source: &str, options: &Options) -> Report {
    let (checked, compilation) = compile(source);
    check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        options,
        true,
    )
}

fn job<'r>(report: &'r Report, property: &str, spec: &str) -> &'r JobReport {
    report
        .jobs
        .iter()
        .find(|job| job.property == property && job.spec == spec)
        .unwrap_or_else(|| panic!("no job {property}: {:#?}", report.jobs))
}

static REPLAY_SPILL: AtomicU64 = AtomicU64::new(0);

fn modes() -> Vec<(&'static str, Options, Option<PathBuf>)> {
    let root = std::env::temp_dir().join(format!(
        "talia-replay-spill-{}-{}",
        std::process::id(),
        REPLAY_SPILL.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&root).unwrap();
    let plain = |workers| Options {
        workers,
        ..Options::default()
    };
    vec![
        ("exact, 1 worker", plain(1), None),
        ("exact, 4 workers", plain(4), None),
        (
            "fingerprint",
            Options {
                fingerprint: true,
                ..plain(2)
            },
            None,
        ),
        (
            "deterministic",
            Options {
                deterministic: true,
                ..plain(3)
            },
            None,
        ),
        (
            "spilled",
            Options {
                memory_limit_mb: Some(0),
                disk_limit_bytes: Some(1024 * 1024),
                spill_directory: Some(root.clone()),
                ..plain(1)
            },
            Some(root),
        ),
        (
            "tlc parity",
            Options {
                tlc_parity: true,
                ..plain(1)
            },
            None,
        ),
    ]
}

#[test]
fn a_real_trace_of_each_kind_passes_in_each_native_mode() {
    let cases: &[(&str, &str, &str, Actual, usize)] = &[
        (STEPS, "small", "main", Actual::Counterexample, 2),
        (STEPS, "slow", "main", Actual::Counterexample, 2),
        (STEPS, "two", "main", Actual::Witness, 2),
        (ASSERT, "below_two", "main", Actual::Counterexample, 3),
        (DEADLOCK, "fine", "main", Actual::Deadlock, 2),
        (CLAUSES, "small", "bounded", Actual::Counterexample, 2),
        (CLAUSES, "small", "stepped", Actual::Counterexample, 2),
        (VIEW, "small", "main", Actual::Counterexample, 3),
        (SYMMETRY, "one", "main", Actual::Counterexample, 2),
    ];
    for (mode, options, spill) in modes() {
        for (source, property, spec, actual, steps) in cases {
            let report = checked_with(source, &options);
            let job = job(&report, property, spec);
            assert_eq!(&job.actual, actual, "{mode} {property}: {job:#?}");
            let mark = job.replay.as_ref().expect("a replayed trace");
            assert!(mark.checked, "{mode} {property}: {mark:?}");
            assert_eq!(mark.steps, *steps, "{mode} {property}");
        }
        if let Some(root) = spill {
            fs::remove_dir_all(root).unwrap();
        }
    }
}

#[test]
fn a_simulation_trace_passes_the_replay() {
    let options = Options {
        simulation: Some(SimulationOptions {
            behaviors: 50,
            depth: 6,
            seed: 7,
        }),
        ..Options::default()
    };
    let report = checked_with(STEPS, &options);
    let small = job(&report, "small", "main");
    assert_eq!(small.actual, Actual::Counterexample, "{small:#?}");
    assert!(small.replay.as_ref().is_some_and(|mark| mark.checked));
}

fn trace_of(values: &[(&str, i64)]) -> Trace {
    let value = |n: i64| trace::Value::Int(n.to_string());
    let steps = values
        .iter()
        .enumerate()
        .map(|(index, (action, n))| Step {
            index,
            initial: index == 0,
            action: trace::Action {
                name: (*action).into(),
                arguments: vec![],
                source: None,
            },
            branch: None,
            changes: match index {
                0 => vec![Change {
                    path: "n".into(),
                    before: None,
                    after: value(*n),
                    via: None,
                }],
                _ if values[index - 1].1 == *n => vec![],
                _ => vec![Change {
                    path: "n".into(),
                    before: Some(value(values[index - 1].1)),
                    after: value(*n),
                    via: None,
                }],
            },
            mapped: None,
            fits: None,
        })
        .collect();
    Trace {
        steps,
        end: None,
        stored: Default::default(),
    }
}

fn replayed(source: &str, property: &str, spec: &str, trace: Trace) -> JobReport {
    replayed_on(None, source, property, spec, trace)
}

fn replayed_on(
    engine: Option<&str>,
    source: &str,
    property: &str,
    spec: &str,
    trace: Trace,
) -> JobReport {
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    let mut report = check(&compilation.source, &checked, jobs);
    let found = report
        .jobs
        .iter()
        .position(|job| job.property == property && job.spec == spec)
        .unwrap();
    let mut job = report.jobs.swap_remove(found);
    if job.trace.is_none() {
        job.actual = Actual::Counterexample;
    }
    (job.trace, job.replay) = (Some(trace), None);
    if let Some(engine) = engine {
        job.engine = engine.into();
    }
    report.jobs = vec![job];
    let mode = |_: &Job| "test mode".to_string();
    replay_traces(&compilation.source, &checked, jobs, &mut report, &mode);
    report.jobs.remove(0)
}

fn refused(source: &str, property: &str, spec: &str, trace: Trace, fact: &str) {
    let job = replayed(source, property, spec, trace.clone());
    assert_eq!(job.actual, Actual::ToolError, "{job:#?}");
    let mark = job.replay.as_ref().unwrap();
    assert!(!mark.checked);
    assert_eq!(mark.fault.as_deref(), Some(fact), "{job:#?}");
    let error = job.error.as_deref().unwrap();
    assert!(
        error.starts_with("Talia fault: the trace of this ")
            && error.contains("from engine native (test mode)")
            && error.contains(fact)
            && error.contains("Please report this fault of Talia"),
        "{error}"
    );
    assert_eq!(job.trace.as_ref(), Some(&trace), "the trace stays");
}

fn accepted(source: &str, property: &str, spec: &str, trace: Trace) {
    let job = replayed(source, property, spec, trace);
    assert!(
        job.replay.as_ref().is_some_and(|mark| mark.checked),
        "{job:#?}"
    );
}

#[test]
fn a_corrupted_trace_is_refused_with_the_fact_that_fails() {
    let real = [("init", 0), ("up", 1), ("up", 2)];
    accepted(STEPS, "small", "main", trace_of(&real));
    let wrong_start = [("init", 1), ("up", 2)];
    refused(
        STEPS,
        "small",
        "main",
        trace_of(&wrong_start),
        "state 0 is not an initial state",
    );
    let swapped = [("init", 0), ("up", 2), ("up", 2)];
    refused(
        STEPS,
        "small",
        "main",
        trace_of(&swapped),
        "step 1 (up) is not a step of the model from state 0",
    );
    let label = [("init", 0), ("leap", 1), ("up", 2)];
    refused(
        STEPS,
        "small",
        "main",
        trace_of(&label),
        "step 1 (leap) is not a step of the model from state 0",
    );
    let kept = [("init", 0), ("up", 1)];
    refused(
        STEPS,
        "small",
        "main",
        trace_of(&kept),
        "the last state does not break small",
    );
    accepted(
        STEPS,
        "slow",
        "main",
        trace_of(&[("init", 0), ("up", 1), ("leap", 3)]),
    );
    refused(
        STEPS,
        "slow",
        "main",
        trace_of(&kept),
        "the last step does not break slow",
    );
    refused(
        STEPS,
        "two",
        "main",
        trace_of(&kept),
        "the last state does not reach two",
    );
    let assert = [("init", 0), ("up", 1), ("up", 2), ("up", 2)];
    accepted(ASSERT, "below_two", "main", trace_of(&assert));
    refused(
        ASSERT,
        "below_two",
        "main",
        trace_of(&assert[..3]),
        "step 2 (up) is not a step of the model from state 1 that fails the assert below_two",
    );
    accepted(DEADLOCK, "fine", "main", trace_of(&real));
    let mut deadlock = replayed(DEADLOCK, "fine", "main", trace_of(&real[..2]));
    assert_eq!(deadlock.actual, Actual::ToolError);
    let fault = deadlock.replay.take().unwrap().fault.unwrap();
    assert_eq!(fault, "the last state has 1 step(s)");
}

#[test]
fn a_stopped_state_takes_no_step_but_may_end_the_trace() {
    let real = [("init", 0), ("up", 1), ("up", 2)];
    accepted(CLAUSES, "small", "bounded", trace_of(&real));
    refused(
        CLAUSES,
        "tiny",
        "bounded",
        trace_of(&[("init", 0), ("up", 1), ("up", 2), ("up", 3)]),
        "state 2 is excluded by constraint low, so it has no step, but step 3 (up) leaves it",
    );
    accepted(CLAUSES, "small", "stepped", trace_of(&real));
    refused(
        CLAUSES,
        "tiny",
        "stepped",
        trace_of(&[("init", 0), ("up", 1), ("up", 2), ("up", 3)]),
        "state 2 is reached by a step that an action constraint excludes, so it has no step, but step 3 (up) leaves it",
    );
}

#[path = "counterexample_replay_cases.rs"]
mod cases;

#[path = "counterexample_replay_helper_tests.rs"]
mod helper;
