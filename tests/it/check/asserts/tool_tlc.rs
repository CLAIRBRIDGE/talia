use super::*;

#[test]
fn assertion_counterexamples_agree_between_native_and_tlc() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "assertion_counterexamples_agree_between_native_and_tlc",
    ) {
        return;
    }
    let declarations = support::parse_file("tests/fixtures/contracts/asserts.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let tlc = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    let assertions = tlc
        .jobs
        .iter()
        .filter(|job| job.kind == "assert")
        .collect::<Vec<_>>();
    assert_eq!(assertions.len(), 2);
    for job in assertions {
        let counterpart = native
            .jobs
            .iter()
            .find(|other| other.property == job.property)
            .unwrap();
        assert_eq!(job.actual, Actual::Counterexample, "{job:#?}");
        assert_eq!(job.actual, counterpart.actual);
        assert!(job.matched);
        assert!(job.error.is_none());
        assert!(job.trace.is_some());
    }
}
