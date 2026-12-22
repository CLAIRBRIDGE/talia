use super::*;

#[test]
fn a_mapped_step_invariant_holds_and_fails_on_z3() {
    if support::skip_without(
        "Z3",
        talia::symbolic::solver::discover().is_ok(),
        "a_mapped_step_invariant_holds_and_fails_on_z3",
    ) {
        return;
    }
    let length = ["--length", "6"];
    let report = check("holds.tal", "symbolic", &length);
    assert_eq!(actual(&report, "a.by_one", "symbolic"), "BoundedHolds");
    assert_jump_trace(&check("fails.tal", "symbolic", &length), "symbolic");
    assert_plain(
        &check("plain.tal", "symbolic", &length),
        "symbolic",
        "BoundedHolds",
    );
    let report = check("frame.tal", "symbolic", &length);
    assert_eq!(
        actual(&report, "a.by_one", "symbolic"),
        "BoundedHolds",
        "{report:#}"
    );
}
