use super::*;

#[test]
fn bounded_z3_agrees_on_assert_counterexamples_when_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "bounded_z3_agrees_on_assert_counterexamples_when_available",
    ) {
        return;
    }
    let declarations = support::parse_file("tests/fixtures/contracts/asserts.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        3,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    for name in ["first_message_is_m", "parent_is_neighbor"] {
        let job = report.jobs.iter().find(|job| job.property == name).unwrap();
        assert_eq!(job.actual, Actual::Counterexample, "{job:#?}");
        assert!(job.matched);
    }
}
