use super::*;

#[test]
fn z3_model_larger_than_a_small_budget_stops_cleanly() {
    let _guard = engine_lock();
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "z3_model_larger_than_a_small_budget_stops_cleanly",
    ) {
        return;
    }
    clean_report(&run("symbolic", "64", &["--length", "18"]), "symbolic");
}

#[test]
fn z3_one_megabyte_library_limit_remains_an_inconclusive_result() {
    let _guard = engine_lock();
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "z3_one_megabyte_library_limit_remains_an_inconclusive_result",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/symbolic/records-tuples-holds.tal");
    let declarations = talia::parser::parse("memory-z3.tal", source).unwrap();
    let checked = talia::check::check(declarations).unwrap();
    let compilation = talia::backend::compile(&checked, "Model").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        3,
        Duration::from_secs(10),
        1,
        None,
    );
    assert!(report.jobs.iter().all(|job| {
        job.actual == trace::Actual::Timeout
            && job.error.as_deref() == Some("Z3 exceeded its memory limit of 1 MB")
    }));
}
