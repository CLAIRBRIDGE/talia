use super::*;

#[test]
fn notin_agrees_with_apalache_when_available() {
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "notin_agrees_with_apalache_when_available",
    ) {
        return;
    }
    let checked = check::check(support::parse_file(FIXTURE)).unwrap();
    let compilation = backend::compile_apalache(&checked, "NotIn", Some(1)).unwrap();
    let report =
        trace::check_apalache(&compilation.artifacts, &checked, 3, Duration::from_secs(60))
            .unwrap();
    assert_membership_jobs(&report, Actual::BoundedHolds);
}
