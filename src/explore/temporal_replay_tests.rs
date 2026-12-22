use super::*;
use crate::trace::TraceEnd;
use crate::{backend, check, parser};

const LOOP: &str = "state n: Int
init { n = 0 }
action spin { next { n' = 1 - n } }
step { spin }
temporal p { eventually { n == 2 } }
spec main {
  fair spin
  expect Counterexample for p
}
";

fn compile(source: &str) -> (Checked, backend::Compilation) {
    let checked = check::check(parser::parse("replay.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn trace(values: &[(&str, i64)], end: Option<TraceEnd>) -> Trace {
    let value = |n: i64| trace::Value::Int(n.to_string());
    Trace {
        steps: values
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
                changes: if index == 0 || values[index - 1].1 != *n {
                    vec![Change {
                        path: "n".into(),
                        before: (index > 0).then(|| value(values[index - 1].1)),
                        after: value(*n),
                        via: None,
                    }]
                } else {
                    vec![]
                },
                mapped: None,
                fits: None,
            })
            .collect(),
        end,
        stored: Default::default(),
    }
}

fn cycle() -> Trace {
    trace(
        &[("init", 0), ("spin", 1), ("spin", 0)],
        Some(TraceEnd::Loop { step: 0 }),
    )
}

fn injected(source: &str, trace: Trace, engine: &str) -> Report {
    injected_with_named_invariant(source, trace, engine, false)
}

fn injected_with_named_invariant(
    source: &str,
    trace: Trace,
    engine: &str,
    named_invariant: bool,
) -> Report {
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    let (base_checked, base) = compile(LOOP);
    let mut report = crate::explore::check(&base.source, &base_checked, &base.artifacts.jobs);
    report.names = checked.names.clone();
    report.jobs.retain(|job| job.property == "p");
    assert_eq!(report.jobs.len(), 1);
    let job = &mut report.jobs[0];
    job.actual = Actual::Counterexample;
    job.trace = Some(trace);
    job.replay = None;
    job.error = None;
    job.engine = engine.into();
    assert_eq!(job.expected, "Counterexample");
    assert!(job.matched);
    let named = jobs
        .iter()
        .filter(|job| job.property == "p" && named_invariant)
        .map(|job| job.name.as_str())
        .collect();
    replay_traces_with_named_invariants(
        &compilation.source,
        &checked,
        jobs,
        &mut report,
        &|_| "test mode".into(),
        &named,
    );
    report
}

fn refused(source: &str, trace: Trace, fact: &str) {
    let report = injected(source, trace.clone(), "native");
    assert_refused(&report, &trace, fact, "test mode");
}

fn assert_refused(report: &Report, trace: &Trace, fact: &str, mode: &str) {
    let job = &report.jobs[0];
    assert_eq!(job.expected, "Counterexample");
    assert_eq!(job.actual, Actual::ToolError, "{job:#?}");
    assert!(!job.matched, "{job:#?}");
    assert_eq!(job.reason, None);
    assert_eq!(job.trace.as_ref(), Some(trace), "the trace stays");
    let mark = job.replay.as_ref().unwrap();
    assert!(!mark.checked);
    assert!(mark.fault.as_ref().unwrap().contains(fact), "{mark:?}");
    assert!(mark.not_checked.is_none());
    assert_eq!(mark.property, None);
    let error = job.error.as_ref().unwrap();
    assert!(
        error.starts_with("Talia fault: the trace of this Counterexample ")
            && error.contains(&format!("from engine {} ({mode})", job.engine))
            && error.contains(fact)
            && error.contains("Talia does not give this result")
            && error.contains("Please report this fault of Talia"),
        "{error}"
    );
    let text = report.human();
    assert!(text.contains("trace not replayed:"), "{text}");
    let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    assert_eq!(json["jobs"][0]["actual"], "ToolError");
    assert_eq!(json["jobs"][0]["matched"], false);
    assert!(json["jobs"][0]["replay"].get("property").is_none());
    assert!(!report.matched());
}

#[test]
fn temporal_replay_faults() {
    let good = injected(LOOP, cycle(), "native");
    assert!(good.jobs[0].replay.as_ref().unwrap().checked, "{good:#?}");
    refused(
        LOOP,
        trace(
            &[("init", 1), ("spin", 0), ("spin", 1)],
            Some(TraceEnd::Loop { step: 0 }),
        ),
        "state 0 is not an initial state",
    );
    let mut impossible = cycle();
    impossible.steps[1].changes[0].after = trace::Value::Int("3".into());
    impossible.steps[2].changes[0].before = Some(trace::Value::Int("3".into()));
    refused(LOOP, impossible, "step 1 (spin) is not a step of the model");
    let mut wrong_name = cycle();
    wrong_name.steps[1].action.name = "absent".into();
    refused(
        LOOP,
        wrong_name,
        "step 1 (absent) is not a step of the model",
    );
    let mut wrong_argument = cycle();
    wrong_argument.steps[1].action.arguments.push(Argument {
        name: "d".into(),
        value: trace::Value::Int("9".into()),
    });
    refused(
        LOOP,
        wrong_argument,
        "step 1 (spin(9)) is not a step of the model",
    );
    let mut wrong_branch = cycle();
    wrong_branch.steps[1].branch = Some("invented branch".into());
    refused(LOOP, wrong_branch, "with its arguments and branch");
    refused(
        LOOP,
        trace(
            &[("init", 0), ("spin", 1)],
            Some(TraceEnd::Loop { step: 0 }),
        ),
        "the loop does not close at step 0",
    );
    refused(
        LOOP,
        trace(
            &[("init", 0), ("stutter", 1)],
            Some(TraceEnd::Loop { step: 0 }),
        ),
        "step 1 stutters between unequal states",
    );
    refused(
        &LOOP.replace("n == 2", "n == 1"),
        cycle(),
        "the run does not break p",
    );
}

#[test]
fn temporal_replay_once_per_printed_trace() {
    let mut report = injected(LOOP, cycle(), "native");
    let text = report.human();
    assert!(
        text.contains("lasso replayed: state 0 is an initial state, the 2 steps are steps of the model, the loop closes at step 0, each fairness condition holds on the loop, and the run breaks p"),
        "{text}"
    );
    let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    assert_eq!(
        json["jobs"][0]["replay"],
        serde_json::json!({
            "checked": true, "steps": 2, "path": true,
            "property": true, "fairness": true
        })
    );
    let (checked, compilation) = compile(&LOOP.replace("n = 0", "n = 99"));
    let mark = report.jobs[0].replay.clone();
    replay_traces(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &mut report,
        &|_| "test".into(),
    );
    assert_eq!(report.jobs[0].actual, Actual::Counterexample);
    assert_eq!(report.jobs[0].replay, mark);
}

fn fair_source(strong: bool, intermittent: bool) -> String {
    let guard = if intermittent { "n == 1" } else { "n < 2" };
    let fair = if strong { "strong fair" } else { "fair" };
    format!(
        "state n: Int\ninit {{ n = 0 }}\naction spin {{ next {{ n' = 1 - n }} }}\naction escape {{ require {guard}\n next {{ n' = 2 }} }}\nstep {{ choose {{ spin\n escape }} }}\ntemporal p {{ eventually {{ n == 2 }} }}\nspec main {{ {fair} escape\n expect Holds for p }}\n"
    )
}

#[test]
fn temporal_replay_fairness_faults() {
    refused(
        &fair_source(false, false),
        cycle(),
        "breaks weak fairness of escape",
    );
    refused(
        &fair_source(true, true),
        cycle(),
        "breaks strong fairness of escape",
    );
    let source = fair_source(false, true);
    let report = injected(&source, cycle(), "native");
    assert!(
        report.jobs[0].replay.as_ref().unwrap().checked,
        "{report:#?}"
    );
    refused(
        LOOP,
        trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 })),
        "the stuttering end has an enabled fair instance",
    );
}

#[test]
fn temporal_replay_finite_end() {
    refused(
        &LOOP.replace("eventually { n == 2 }", "always { n == 0 }"),
        trace(&[("init", 0), ("spin", 1), ("spin", 0)], None),
        "the last state does not break an always body of p",
    );
}

#[test]
fn temporal_replay_wrapper_and_scope() {
    let wrapper = LOOP
        .replace("step { spin }", "step { spin }\naction wrapper { spin }")
        .replace("fair spin", "fair wrapper");
    refused(
        &wrapper,
        trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 })),
        "breaks weak fairness of wrapper",
    );
    let outside_step = LOOP
        .replace(
            "spec main {",
            "action absent { next { n' = 3 } }\nspec main {",
        )
        .replace("fair spin", "fair absent");
    let report = injected(
        &outside_step,
        trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 })),
        "native",
    );
    assert!(
        report.jobs[0].replay.as_ref().unwrap().checked,
        "{report:#?}"
    );
    let parameterized = "state n: Int\ninit { n = 0 }\naction set(d: Int) { next { n' = d } }\nstep { choose { set(0)\n set(1) } }\ntemporal p { eventually { n == 2 } }\nspec main { fair set(1) }\n";
    refused(
        parameterized,
        trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 })),
        "breaks weak fairness of set(1)",
    );
    let no_change = parameterized.replace("fair set(1)", "fair set(0)");
    let report = injected(
        &no_change,
        trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 })),
        "native",
    );
    assert!(
        report.jobs[0].replay.as_ref().unwrap().checked,
        "{report:#?}"
    );
    let frame = LOOP
        .replace("state n: Int", "state n: Int\nstate m: Bool")
        .replace("init { n = 0 }", "init { n = 0\n m = False }")
        .replace("n' = 1 - n", "n' = 1 - n\n m' = m")
        .replace("fair spin", "fair spin on (m)");
    let mut framed = trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 }));
    framed.steps[0].changes.push(Change {
        path: "m".into(),
        before: None,
        after: trace::Value::Bool(false),
        via: None,
    });
    let report = injected(&frame, framed, "native");
    assert!(
        report.jobs[0].replay.as_ref().unwrap().checked,
        "{report:#?}"
    );
    let mut wrong_argument = trace(
        &[("init", 0), ("set", 1)],
        Some(TraceEnd::Stuttering { step: 1 }),
    );
    wrong_argument.steps[1].action.arguments.push(Argument {
        name: "d".into(),
        value: trace::Value::Int("0".into()),
    });
    refused(
        parameterized,
        wrong_argument,
        "step 1 (set(0)) is not a step of the model",
    );
}

#[test]
fn temporal_replay_external_closure() {
    let implicit = trace(
        &[("init", 0), ("spin", 1)],
        Some(TraceEnd::Loop { step: 0 }),
    );
    let report = injected(LOOP, implicit, "tlc");
    assert!(
        report.jobs[0].replay.as_ref().unwrap().checked,
        "{report:#?}"
    );
    let source = LOOP
        .replace(
            "step { spin }",
            "action back { require n == 1\n next { n' = 0 } }\nstep { choose { spin\n back } }",
        )
        .replace("fair spin", "fair spin\n strong fair back");
    let report = injected(
        &source,
        trace(
            &[("init", 0), ("spin", 1)],
            Some(TraceEnd::Loop { step: 0 }),
        ),
        "tlc",
    );
    assert!(
        report.jobs[0].replay.as_ref().unwrap().checked,
        "{report:#?}"
    );
    let no_close = LOOP.replace("1 - n", "n + 1");
    let report = injected(
        &no_close,
        trace(
            &[("init", 0), ("spin", 1)],
            Some(TraceEnd::Loop { step: 0 }),
        ),
        "tlc",
    );
    assert_eq!(report.jobs[0].actual, Actual::ToolError);
    assert!(
        report.jobs[0]
            .error
            .as_ref()
            .unwrap()
            .contains("no model step closes")
    );
    for engine in ["native", "tlc", "symbolic"] {
        let source = LOOP.replace("  fair spin\n", "");
        let report = injected(
            &source,
            trace(
                &[("init", 0), ("stutter", 0)],
                Some(TraceEnd::Stuttering { step: 1 }),
            ),
            engine,
        );
        assert!(
            report.jobs[0].replay.as_ref().unwrap().checked,
            "{report:#?}"
        );
        let unequal = injected(
            &source,
            trace(
                &[("init", 0), ("stutter", 1)],
                Some(TraceEnd::Stuttering { step: 1 }),
            ),
            engine,
        );
        assert_eq!(unequal.jobs[0].actual, Actual::ToolError, "{engine}");
        assert!(
            unequal.jobs[0]
                .error
                .as_ref()
                .unwrap()
                .contains("stutters between unequal states")
        );
    }
}

#[test]
fn temporal_replay_constraints_and_assertions() {
    let state_constraint = LOOP
        .replace(
            "spec main {",
            "derived low = n == 0\nspec main {\n constraint low",
        )
        .replace("eventually { n == 2 }", "always { n == 1 }");
    refused(
        &state_constraint,
        trace(&[("init", 0), ("spin", 1), ("spin", 0)], None),
        "state 1 is excluded by constraint low",
    );
    let action_constraint = LOOP.replace("spec main {", "spec main {\n action constraint n' == 0");
    refused(
        &action_constraint,
        cycle(),
        "state 1 is reached by a step that an action constraint excludes",
    );
    let assertion = LOOP.replace("action spin {", "action spin {\n assert failed { False }\n");
    let ordinary = injected(&assertion, cycle(), "native");
    assert_eq!(ordinary.jobs[0].actual, Actual::Counterexample);
    assert!(ordinary.jobs[0].replay.as_ref().unwrap().checked);
    let assertion_end = injected(
        &assertion,
        trace(
            &[("init", 0), ("spin", 0)],
            Some(TraceEnd::Stuttering { step: 1 }),
        ),
        "tlc",
    );
    assert_eq!(assertion_end.jobs[0].actual, Actual::ToolError);
    assert!(
        assertion_end.jobs[0]
            .error
            .as_ref()
            .unwrap()
            .contains("step 1 (spin) is not a step")
    );
    let stopped = LOOP.replace("action spin {", "action spin { require False\n");
    refused(
        &stopped,
        trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 })),
        "the stuttering end has no step without allow Deadlock",
    );
    let allowed = stopped.replace("spec main {", "spec main { allow Deadlock");
    let report = injected(
        &allowed,
        trace(&[("init", 0)], Some(TraceEnd::Stuttering { step: 0 })),
        "native",
    );
    assert!(
        report.jobs[0].replay.as_ref().unwrap().checked,
        "{report:#?}"
    );
}

#[path = "temporal_replay_cases.rs"]
mod cases;

#[path = "temporal_replay_controls.rs"]
mod controls;

#[path = "temporal_replay_repairs.rs"]
mod repairs;

#[path = "temporal_replay_unchecked.rs"]
mod unchecked_tests;

#[path = "temporal_replay_refinement_tests.rs"]
mod refinement_fairness_tests;

#[path = "temporal_replay_folded.rs"]
mod folded;
