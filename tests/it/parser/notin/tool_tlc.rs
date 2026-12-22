use super::*;

#[test]
fn notin_agrees_with_tlc_when_available() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "notin_agrees_with_tlc_when_available",
    ) {
        return;
    }
    let (checked, compilation) = checked_fixture();
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    assert_membership_jobs(&report, Actual::Holds);
}
