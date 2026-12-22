use super::*;

#[test]
fn bounded_z3_keeps_let_values_fixed_when_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "bounded_z3_keeps_let_values_fixed_when_available",
    ) {
        return;
    }
    let declarations = support::parse_file("tests/fixtures/contracts/let_fixed_primes.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "LetFixedPrimes").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        2,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    for (property, actual) in [
        ("fixed_call", Actual::BoundedHolds),
        ("fixed_index", Actual::BoundedHolds),
        ("reevaluated_index", Actual::Counterexample),
        ("explicit_next_let", Actual::BoundedHolds),
    ] {
        assert_eq!(
            report
                .jobs
                .iter()
                .find(|job| job.property == property)
                .unwrap()
                .actual,
            actual,
            "{property}: {report:#?}"
        );
    }
}
