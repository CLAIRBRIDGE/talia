use super::*;
use crate::support;
use std::time::Duration;
use talia::trace;

fn step_mismatch() -> check::Checked {
    let root = std::path::Path::new("tests/fixtures/refinement/step_mismatch");
    let sources = ["abstract.tal", "concrete.tal"]
        .into_iter()
        .map(|file| {
            (
                file.to_string(),
                std::fs::read_to_string(root.join(file)).unwrap(),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let provider = modules::FileMapProvider::new(sources).unwrap();
    let loaded = modules::load(&provider, "concrete.tal").unwrap();
    check::check_with_names(loaded.declarations, loaded.names).unwrap()
}

#[test]
fn tlc_refinement_step_violation_is_a_counterexample_with_a_trace() {
    let checked = step_mismatch();
    let compilation = backend::compile(&checked, "RefinementStepMismatch").unwrap();
    let native = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let result = |report: &trace::Report, property: &str| {
        report
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap_or_else(|| panic!("job {property}: {report:#?}"))
            .clone()
    };
    assert_eq!(result(&native, "target").actual, Actual::Counterexample);
    assert_eq!(result(&native, "target.fairness").actual, Actual::Holds);
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "tlc_refinement_step_violation_is_a_counterexample_with_a_trace",
    ) {
        return;
    }
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(120),
        false,
    )
    .unwrap();
    let refinement = result(&report, "target");
    if support::skip_when_denied(
        refinement.actual == Actual::ToolError
            && refinement
                .error
                .as_deref()
                .is_some_and(|error| error.contains("java.rmi.server.ExportException")),
        "tlc_refinement_step_violation_is_a_counterexample_with_a_trace",
        "sandbox denied the TLC RMI socket",
    ) {
        return;
    }
    assert_eq!(refinement.actual, Actual::Counterexample, "{report:#?}");
    assert_eq!(refinement.error, None, "{report:#?}");
    let trace = refinement.trace.as_ref().expect("a TLC trace");
    let states = states(trace);
    assert_eq!(states.len(), 2, "{trace:#?}");
    assert_eq!(states[0]["concrete_value"], "0", "{trace:#?}");
    assert_eq!(states[1]["concrete_value"], "2", "{trace:#?}");
    assert!(trace.steps[1].action.name.ends_with("jump"), "{trace:#?}");
    let fairness = result(&report, "target.fairness");
    assert_eq!(fairness.actual, Actual::Holds, "{report:#?}");
}
