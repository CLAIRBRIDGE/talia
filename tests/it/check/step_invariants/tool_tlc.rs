use super::*;
use talia::trace;

#[test]
fn tlc_skips_a_step_invariant_on_a_step_that_changes_no_state() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "tlc_skips_a_step_invariant_on_a_step_that_changes_no_state",
    ) {
        return;
    }
    let checked = checked(NO_CHANGE_STEP);
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    let bad = report
        .jobs
        .iter()
        .find(|job| job.property == "bad")
        .unwrap();
    assert_eq!(bad.actual, Actual::Holds, "{:?}", bad.error);
}

#[test]
fn tlc_reads_a_division_of_a_step_invariant_only_on_a_step_that_changes_a_state() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "tlc_reads_a_division_of_a_step_invariant_only_on_a_step_that_changes_a_state",
    ) {
        return;
    }
    for changing in [false, true] {
        let checked = checked(&division_step(changing));
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        assert_division_step("tlc", changing, &report);
    }
}
