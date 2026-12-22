use super::*;

#[test]
fn the_false_apalache_counterexample_of_the_unroll_bound_is_refused() {
    let source = include_str!("../../tests/fixtures/contracts/recursion_bound_falling_measure.tal");
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    let mut report = check(&compilation.source, &checked, jobs);
    let found = report
        .jobs
        .iter()
        .position(|job| job.property == "p" && job.scenario == "low")
        .unwrap();
    let mut job = report.jobs.swap_remove(found);
    assert_eq!(job.actual, Actual::Holds, "{job:#?}");
    let mut trace = trace_of(&[("init", 5)]);
    trace.steps[0].changes[0].path = "result".into();
    (job.actual, job.engine, job.trace) = (Actual::Counterexample, "apalache".into(), Some(trace));
    report.jobs = vec![job];
    let mode = |_: &Job| "length 10".to_string();
    replay_traces(&compilation.source, &checked, jobs, &mut report, &mode);
    let job = &report.jobs[0];
    assert_eq!(job.actual, Actual::ToolError);
    let error = job.error.as_deref().unwrap();
    assert!(
        error.contains("from engine apalache (length 10)")
            && error.contains("state 0 is not an initial state"),
        "{error}"
    );
}

#[test]
fn a_deadlock_at_a_state_whose_step_fails_is_refused() {
    let source = include_str!("../../tests/fixtures/contracts/empty_choice.tal");
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    let mut report = check(&compilation.source, &checked, jobs);
    let mut job = report.jobs.remove(0);
    let trace = Trace {
        steps: vec![Step {
            index: 0,
            initial: true,
            action: trace::Action {
                name: "init".into(),
                arguments: vec![],
                source: None,
            },
            branch: None,
            changes: vec![Change {
                path: "value".into(),
                before: None,
                after: trace::Value::Bool(false),
                via: None,
            }],
            mapped: None,
            fits: None,
        }],
        end: None,
        stored: Default::default(),
    };
    (job.actual, job.engine, job.trace) = (Actual::Deadlock, "apalache".into(), Some(trace));
    report.jobs = vec![job];
    let mode = |_: &Job| "length 4".to_string();
    replay_traces(&compilation.source, &checked, jobs, &mut report, &mode);
    let fault = report.jobs[0]
        .replay
        .as_ref()
        .unwrap()
        .fault
        .clone()
        .unwrap();
    assert!(
        fault.starts_with("the steps of the last state cannot be computed: "),
        "{fault}"
    );
}

#[test]
fn a_stutter_step_is_a_step_of_a_bounded_trace_only() {
    let stutter = [("init", 0), ("up", 1), ("stutter", 1), ("up", 2)];
    let symbolic = |engine: &str| {
        let (checked, compilation) = compile(STEPS);
        let jobs = &compilation.artifacts.jobs;
        let mut report = check(&compilation.source, &checked, jobs);
        report.jobs.retain(|job| job.property == "small");
        (report.jobs[0].engine, report.jobs[0].trace) = (engine.into(), Some(trace_of(&stutter)));
        report.jobs[0].replay = None;
        let mode = |_: &Job| "length 4".to_string();
        replay_traces(&compilation.source, &checked, jobs, &mut report, &mode);
        report.jobs.remove(0)
    };
    assert!(symbolic("symbolic").replay.unwrap().checked);
    let native = symbolic("native").replay.unwrap();
    assert_eq!(
        native.fault.as_deref(),
        Some("step 2 (stutter) is not a step of the model from state 1")
    );
}

#[test]
fn the_report_says_that_the_trace_was_replayed() {
    let report = checked_with(STEPS, &Options::default());
    let text = report.human();
    assert!(
        text.contains("trace replayed: state 0 is an initial state, the 2 steps are steps of the model, and the last state breaks small"),
        "{text}"
    );
    assert!(
        text.contains("trace replayed: state 0 is an initial state, the 2 steps are steps of the model, and the last state reaches two"),
        "{text}"
    );
    assert!(text.contains("and the last step breaks slow"), "{text}");
    let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    let small = json["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "small")
        .unwrap();
    assert_eq!(
        small["replay"],
        serde_json::json!({"checked": true, "steps": 2})
    );
}

const CELL: &str = "pub state n: Int
init { n = 0 }
pub action inc {
  require n < 2
  next { n' = n + 1 }
}
invariant small { n < 2 }
";

const INDEXED: &str = "use cell
inst cs[i in 0..1] = cell()
step {
  choose {
    choose i in 0..1 { cs[i].inc }
    next {}
  }
}
spec main {
  check cs.small
}
";

#[test]
fn an_indexed_counterexample_with_no_failing_index_is_a_fault() {
    let sources = BTreeMap::from([
        ("cell.tal".to_string(), CELL.to_string()),
        ("main.tal".to_string(), INDEXED.to_string()),
    ]);
    let provider = modules::FileMapProvider::new(sources).unwrap();
    let loaded = modules::load(&provider, "main.tal").unwrap();
    let checked = check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let jobs = &compilation.artifacts.jobs;
    let mut report = check(&compilation.source, &checked, jobs);
    let index = report
        .jobs
        .iter()
        .position(|job| job.actual == Actual::Counterexample && job.index_name.is_some())
        .unwrap_or_else(|| panic!("{:#?}", report.jobs));
    assert!(report.jobs[index].replay.as_ref().unwrap().checked);
    report.jobs[index].index_name = None;
    let mode = |_: &Job| "test mode".to_string();
    check_index_names(&checked, jobs, &mut report, &mode);
    let job = &report.jobs[index];
    assert_eq!(job.actual, Actual::ToolError);
    let fault = job.replay.as_ref().unwrap().fault.clone().unwrap();
    assert!(
        fault.starts_with("no index of the instance breaks "),
        "{fault}"
    );
}
