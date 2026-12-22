use crate::support;
use std::collections::BTreeMap;
use std::time::Duration;
use talia::{
    backend, check, explore, modules, symbolic,
    trace::{Actual, JobReport, Trace, TraceEnd},
};

mod captured_names;
mod fair_constructor_patterns;
mod fair_patterns;
mod indexed_names;
mod mapped_frame;
mod mapped_in_indexed;
mod mapped_step;
mod step_reads;
mod tool_tlc;

const REPROS: &str = "tests/self/refinement/repros";

fn load(folder: &str, files: &[&str], entry: &str) -> check::Checked {
    let root = std::path::Path::new(REPROS).join(folder);
    let sources = files
        .iter()
        .map(|file| {
            (
                (*file).to_string(),
                std::fs::read_to_string(root.join(file)).unwrap(),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let provider = modules::FileMapProvider::new(sources).unwrap();
    let loaded = modules::load(&provider, entry).unwrap();
    check::check_with_names(loaded.declarations, loaded.names).unwrap()
}

pub(super) type Cell<'a> = (&'a str, &'a str, Actual);

fn agree(folder: &str, test: &str, files: &[&str], model: &str, table: &[Cell<'_>], length: usize) {
    let checked = load(folder, files, model);
    let mut compilation = backend::compile(&checked, "Model").unwrap();
    compilation.artifacts.jobs.retain(|job| {
        table
            .iter()
            .any(|(_, key, _)| job.kind == *key || job.property == *key)
    });
    assert_eq!(
        compilation.artifacts.jobs.len(),
        table.len(),
        "{model}: {:#?}",
        compilation.artifacts.jobs
    );
    let verify = |engine: &str, reports: &[JobReport]| {
        assert_eq!(reports.len(), table.len(), "{model} {engine}: {reports:#?}");
        for (spec, key, verdict) in table {
            let found = reports
                .iter()
                .filter(|job| job.spec == *spec && (job.kind == *key || job.property == *key))
                .collect::<Vec<_>>();
            assert_eq!(
                found.len(),
                1,
                "{model} {engine} {spec} {key}: {reports:#?}"
            );
            let job = found[0];
            let mut want = verdict.clone();
            if engine == "z3" && want == Actual::Holds {
                want = Actual::BoundedHolds;
            }
            assert_eq!(job.actual, want, "{model} {engine} {spec} {key}: {job:#?}");
            if want == Actual::ToolError {
                let error = job.error.as_deref().unwrap_or_default();
                assert!(
                    error.contains("assumption"),
                    "{model} {engine} {spec} {key}: {job:#?}"
                );
            }
            if want == Actual::Counterexample {
                let trace = job.trace.as_ref().expect("a counterexample trace");
                let real = match job.kind.as_str() {
                    "refinement_fairness" => trace.end.is_some(),
                    _ => !trace.steps.is_empty(),
                };
                assert!(real, "{model} {engine} {spec} {key}: {trace:#?}");
                if matches!(job.kind.as_str(), "refinement" | "refinement_fairness") {
                    let replay = job
                        .replay
                        .as_ref()
                        .expect("a replay mark on refinement traces");
                    assert_eq!(replay.path, Some(true), "{job:#?}");
                    if job.kind == "refinement_fairness" {
                        assert_eq!(replay.fairness, Some(true), "{job:#?}");
                        assert_eq!(
                            replay.property.is_some(),
                            replay.not_checked.is_none(),
                            "{job:#?}"
                        );
                        if engine == "native" {
                            assert_eq!(replay.property, Some(true), "{job:#?}");
                        }
                    } else {
                        assert!(replay.checked, "{job:#?}");
                        assert_eq!(replay.property, Some(true), "{job:#?}");
                    }
                }
            }
        }
    };
    let jobs = &compilation.artifacts.jobs;
    verify(
        "native",
        &explore::check(&compilation.source, &checked, jobs).jobs,
    );
    if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        let report = talia::trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(120),
            false,
        )
        .unwrap();
        verify("tlc", &report.jobs);
    }
    if !support::skip_without("Z3", symbolic::solver::discover().is_ok(), test) {
        let report = symbolic::check(
            &compilation.source,
            &checked,
            jobs,
            length,
            Duration::from_secs(120),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        );
        verify("z3", &report.jobs);
    }
}

fn native_fairness(folder: &str, files: &[&str], entry: &str) -> JobReport {
    let checked = load(folder, files, entry);
    let compilation = backend::compile(&checked, "Model").unwrap();
    let jobs = talia::plan::jobs(&checked).unwrap();
    talia::explore::check(&compilation.source, &checked, &jobs)
        .jobs
        .into_iter()
        .find(|job| job.kind == "refinement_fairness")
        .expect("a refinement fairness job")
}

fn states(trace: &Trace) -> Vec<BTreeMap<String, String>> {
    let mut output: Vec<BTreeMap<String, String>> = Vec::new();
    for step in &trace.steps {
        let mut state = output.last().cloned().unwrap_or_default();
        for change in &step.changes {
            state.insert(change.path.clone(), change.after.human());
        }
        output.push(state);
    }
    output
}

fn run_loop(trace: &Trace) -> (Vec<String>, Vec<BTreeMap<String, String>>) {
    let states = states(trace);
    match trace.end.as_ref().expect("a lasso") {
        TraceEnd::Stuttering { step } => (vec![], vec![states[*step].clone()]),
        TraceEnd::Loop { step } => {
            let actions = trace.steps[step + 1..]
                .iter()
                .map(|step| step.action.name.clone())
                .collect::<Vec<_>>();
            assert!(!actions.is_empty(), "a loop takes a step: {trace:#?}");
            assert_eq!(
                states.last(),
                Some(&states[*step]),
                "the loop ends where it starts: {trace:#?}"
            );
            (actions, states[*step..].to_vec())
        }
    }
}

fn steps_of(trace: &Trace, actions: &[&str]) {
    for step in &trace.steps[1..] {
        assert!(
            step.action.name == "stutter"
                || actions
                    .iter()
                    .any(|action| step.action.name.ends_with(action)),
            "{} is not a step of the model: {trace:#?}",
            step.action.name
        );
    }
}

fn counterexample(report: &JobReport) -> &Trace {
    assert_eq!(report.actual, Actual::Counterexample, "{report:#?}");
    report.trace.as_ref().expect("a counterexample trace")
}

#[test]
fn a_weak_fairness_trace_takes_the_concrete_fair_action_on_its_loop() {
    let report = native_fairness("trace_stutter", &["abs.tal", "model.tal"], "model.tal");
    let trace = counterexample(&report);
    steps_of(trace, &["flip"]);
    let (actions, _) = run_loop(trace);
    assert!(
        actions.iter().any(|action| action.ends_with("flip")),
        "{trace:#?}"
    );
}

#[test]
fn a_strong_fairness_trace_takes_the_concrete_fair_action_and_meets_t() {
    let report = native_fairness(
        "wf_sf",
        &["abs_strong.tal", "model_strong.tal"],
        "model_strong.tal",
    );
    let trace = counterexample(&report);
    steps_of(trace, &["toggle"]);
    let (actions, states) = run_loop(trace);
    assert!(
        actions.iter().any(|action| action.ends_with("toggle")),
        "{trace:#?}"
    );
    assert!(
        states.iter().any(|state| state["cg"] == "True"),
        "{trace:#?}"
    );
}

#[test]
fn a_strong_fairness_trace_stops_where_t_is_enabled() {
    let report = native_fairness(
        "wf_sf",
        &["abs_strong_on.tal", "model_strong_on.tal"],
        "model_strong_on.tal",
    );
    let trace = counterexample(&report);
    steps_of(trace, &["toggle"]);
    let (_, states) = run_loop(trace);
    assert!(
        states.iter().any(|state| state["cg"] == "True"),
        "{trace:#?}"
    );
}

#[test]
fn strong_fairness_finds_the_component_that_is_not_first() {
    for model in ["model.tal", "model_swapped.tal"] {
        let report = native_fairness("sf_first_component", &["abs.tal", model], model);
        let trace = counterexample(&report);
        steps_of(trace, &["left", "right", "spin"]);
        let (_, states) = run_loop(trace);
        assert!(states.iter().all(|state| state["x"] == "2"), "{trace:#?}");
    }
}

#[test]
fn strong_fairness_on_the_symmetry_path_finds_the_component_that_is_not_nearest() {
    for model in ["model.tal", "model_plain.tal", "model_fair.tal"] {
        let report = native_fairness("symmetric", &["abs.tal", model], model);
        let trace = counterexample(&report);
        steps_of(trace, &["jump"]);
        let (_, states) = run_loop(trace);
        assert!(
            states.iter().all(|state| state["x"] == "2"),
            "{model}: {trace:#?}"
        );
    }
}

#[test]
fn a_trace_on_the_symmetry_path_takes_the_concrete_fair_action() {
    let report = native_fairness(
        "symmetric",
        &["abs_trace.tal", "model_trace.tal"],
        "model_trace.tal",
    );
    let trace = counterexample(&report);
    steps_of(trace, &["flip"]);
    let (actions, _) = run_loop(trace);
    assert!(
        actions.iter().any(|action| action.ends_with("flip")),
        "{trace:#?}"
    );
}

#[test]
fn a_fair_clause_of_a_module_with_a_nested_instance_is_checked() {
    let report = native_fairness(
        "fair_values_limits",
        &["abs_nested.tal", "cell_mod.tal", "model_nested.tal"],
        "model_nested.tal",
    );
    assert_eq!(report.actual, Actual::Holds, "{report:#?}");
}
