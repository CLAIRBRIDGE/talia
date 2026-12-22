use super::*;

const ABSTRACT: &str =
    include_str!("../../tests/self/refinement/repros/captured_names/abs_fair_value.tal");
const MODEL: &str =
    include_str!("../../tests/self/refinement/repros/captured_names/model_fair_value.tal");

fn fairness_job<'a>(report: &'a Report, spec: &str) -> &'a trace::JobReport {
    report
        .jobs
        .iter()
        .find(|job| job.kind == "refinement_fairness" && job.spec == spec)
        .unwrap()
}

#[test]
fn a_refinement_fairness_lasso_is_checked_and_a_lasso_that_keeps_the_abstract_fairness_is_refused()
{
    let provider = crate::modules::FileMapProvider::new(BTreeMap::from([
        ("abs_fair_value.tal".into(), ABSTRACT.into()),
        ("model_fair_value.tal".into(), MODEL.into()),
    ]))
    .unwrap();
    let loaded = crate::modules::load(&provider, "model_fair_value.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let jobs = &compilation.artifacts.jobs;
    let mut report = crate::explore::check(&compilation.source, &checked, jobs);

    let real = fairness_job(&report, "to_one");
    assert_eq!(real.actual, Actual::Counterexample, "{real:#?}");
    let mark = real.replay.as_ref().unwrap();
    assert!(mark.checked, "{mark:?}");
    assert_eq!(
        (mark.path, mark.fairness, mark.property),
        (Some(true), Some(true), Some(true)),
        "{mark:?}"
    );
    assert!(mark.not_checked.is_none(), "{mark:?}");

    let mut lasso = real.trace.clone().unwrap();
    let mut step = lasso.steps.last().unwrap().clone();
    step.index = lasso.steps.len();
    step.changes[0].before = Some(step.changes[0].after.clone());
    step.changes[0].after = trace::Value::Int("2".into());
    lasso.steps.push(step);
    lasso.end = Some(TraceEnd::Stuttering { step: 2 });
    report
        .jobs
        .retain(|job| job.kind == "refinement_fairness" && job.spec == "to_two");
    let job = &mut report.jobs[0];
    job.actual = Actual::Counterexample;
    job.expected = "Counterexample".into();
    job.matched = true;
    job.reason = None;
    job.replay = None;
    job.trace = Some(lasso.clone());
    replay_traces(&compilation.source, &checked, jobs, &mut report, &|_| {
        "test".into()
    });
    assert_refused(
        &report,
        &lasso,
        "the loop keeps every abstract fair condition",
        "test",
    );
}
