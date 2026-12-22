use super::*;
use crate::support;
use std::time::Duration;
use talia::symbolic;

fn z3(model: &str) -> Vec<JobReport> {
    let (checked, compilation) = compile(model);
    symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        4,
        Duration::from_secs(120),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    )
    .jobs
}

#[test]
fn z3_verdicts_of_the_substitution_models() {
    let test = "z3_verdicts_of_the_substitution_models";
    if support::skip_without("Z3", symbolic::solver::discover().is_ok(), test) {
        return;
    }
    for (model, rows, _) in CASES {
        if matches!(*model, "recursive_quantifier" | "lambda_in_lambda") {
            continue;
        }
        let reports = z3(model);
        select(model, "z3", &reports, rows);
    }
    let reports = z3("enum_value_names");
    select("enum_value_names", "z3", &reports, ENUMS);
}

#[test]
fn z3_unrolled_recursion_binds_a_new_name_per_call() {
    let test = "z3_unrolled_recursion_binds_a_new_name_per_call";
    if support::skip_without("Z3", symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let reports = z3("recursive_quantifier");
    select(
        "recursive_quantifier",
        "z3",
        &reports,
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
    );
}

#[test]
fn z3_refuses_a_recursive_call_that_changes_a_function_argument() {
    let test = "z3_refuses_a_recursive_call_that_changes_a_function_argument";
    if support::skip_without("Z3", symbolic::solver::discover().is_ok(), test) {
        return;
    }
    for model in ["recursive_lambda_scaled", "recursive_lambda_nested"] {
        let jobs = z3(model)
            .into_iter()
            .filter(|job| job.kind != "structural")
            .collect::<Vec<_>>();
        assert_eq!(jobs.len(), 2, "{model}: {jobs:#?}");
        for job in jobs {
            let error = job.error.clone().unwrap_or_default();
            assert!(
                job.actual == Actual::ToolError
                    && error.contains("this recursive call of 'walk' passes a function argument"),
                "{model} {}: {job:#?}",
                job.property
            );
        }
    }
}
