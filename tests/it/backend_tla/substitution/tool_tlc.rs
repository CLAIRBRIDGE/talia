use super::*;
use crate::support;
use std::time::Duration;

fn tlc(model: &str) -> Vec<JobReport> {
    let (checked, compilation) = compile(model);
    talia::trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(120),
        false,
    )
    .unwrap()
    .jobs
}

#[test]
fn tlc_verdicts_and_states_match_native_on_the_substitution_models() {
    let test = "tlc_verdicts_and_states_match_native_on_the_substitution_models";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    for (model, rows, states) in CASES {
        let reports = tlc(model);
        for (row, job) in rows.iter().zip(select(model, "tlc", &reports, rows)) {
            if row.2 == Actual::Holds {
                assert_eq!(job.states, Some(*states), "{model} {}: {job:#?}", row.1);
            }
        }
    }
    let reports = tlc("enum_value_names");
    let jobs = select("enum_value_names", "tlc", &reports, ENUMS);
    assert_eq!((jobs[0].states, jobs[2].states), (Some(2), Some(4)));
}

const CHANGED_CALLS: &[(&str, &str, usize)] = &[
    ("recursive_lambda", "walk", 15),
    ("recursive_lambda_scaled", "walk", 13),
    ("recursive_lambda_binder", "seen", 15),
    ("recursive_lambda_pattern", "walk", 15),
    ("recursive_lambda_nested", "walk", 17),
];

#[test]
fn tlc_refuses_a_recursive_call_that_changes_a_function_argument() {
    assert_eq!(CHANGED_CALLS.len(), RECURSIVE_LAMBDAS.len());
    for ((model, rows, states), (name, function, line)) in
        RECURSIVE_LAMBDAS.iter().zip(CHANGED_CALLS)
    {
        assert_eq!(model, name);
        let text = format!(
            "TLC cannot check this model: the recursive call of '{function}' at {model}.tal:{line} passes another function; TLA+ allows only data parameters for a RECURSIVE operator. Use --engine native."
        );
        let reports = tlc(model);
        assert!(reports.len() >= rows.len(), "{model}: {reports:#?}");
        for job in &reports {
            assert_eq!(
                (&job.actual, job.error.as_deref()),
                (&Actual::ToolError, Some(text.as_str())),
                "{model} {}: {job:#?}",
                job.property
            );
        }
        let reports = native(model);
        for (row, job) in rows.iter().zip(select(model, "native", &reports, rows)) {
            if row.2 == Actual::Holds {
                assert_eq!(job.states, Some(*states), "{model} {}: {job:#?}", row.1);
            }
        }
    }
    let test = "tlc_refuses_a_recursive_call_that_changes_a_function_argument";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    let (model, rows, states) = CASES
        .iter()
        .find(|(model, _, _)| *model == "recursive_callback_kept")
        .unwrap();
    let reports = tlc(model);
    for (row, job) in rows.iter().zip(select(model, "tlc", &reports, rows)) {
        if row.2 == Actual::Holds {
            assert_eq!(job.states, Some(*states), "{model} {}: {job:#?}", row.1);
        }
    }
}
