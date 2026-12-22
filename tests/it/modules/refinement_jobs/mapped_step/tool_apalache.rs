use super::*;

#[test]
fn a_mapped_step_invariant_holds_and_fails_on_apalache() {
    if support::skip_without(
        "Apalache",
        talia::trace::discover_apalache().is_ok(),
        "a_mapped_step_invariant_holds_and_fails_on_apalache",
    ) {
        return;
    }
    let length = ["--length", "6", "--memory-limit", "3072"];
    let report = check("holds.tal", "apalache", &length);
    assert_eq!(actual(&report, "a.by_one", "apalache"), "BoundedHolds");
    assert_jump_trace(&check("fails.tal", "apalache", &length), "apalache");
    assert_plain(
        &check("plain.tal", "apalache", &length),
        "apalache",
        "BoundedHolds",
    );
    let report = check("frame.tal", "apalache", &length);
    assert_eq!(
        actual(&report, "a.by_one", "apalache"),
        "BoundedHolds",
        "{report:#}"
    );
}
