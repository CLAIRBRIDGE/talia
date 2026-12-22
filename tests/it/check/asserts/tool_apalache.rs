use super::*;

#[test]
fn bounded_apalache_agrees_on_assert_counterexamples_when_available() {
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "bounded_apalache_agrees_on_assert_counterexamples_when_available",
    ) {
        return;
    }
    let declarations = support::parse_file("tests/fixtures/contracts/asserts.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    let report =
        trace::check_apalache(&compilation.artifacts, &checked, 3, Duration::from_secs(60))
            .unwrap();
    for name in ["first_message_is_m", "parent_is_neighbor"] {
        let job = report.jobs.iter().find(|job| job.property == name).unwrap();
        assert_eq!(job.actual, Actual::Counterexample, "{job:#?}");
        assert!(job.matched);
    }
}
