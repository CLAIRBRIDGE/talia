use super::*;

#[test]
fn native_refinement_and_closure_regressions_agree_with_tlc() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "native_refinement_and_closure_regressions_agree_with_tlc",
    ) {
        return;
    }
    for (entry, expected) in [
        (
            "tests/fixtures/parity/native-refinement-concrete-fairness/main.tal",
            "a.fairness holds",
        ),
        (
            "tests/fixtures/parity/native-recursive-lambda-cache.tal",
            "with_twice holds",
        ),
        (
            "tests/fixtures/parity/native-refinement-nested-action-parameter/main.tal",
            "a.fairness holds",
        ),
    ] {
        let output = check(entry, "parity");
        let text = output_text(&output);
        assert!(output.status.success(), "{entry}: {text}");
        assert!(text.contains("(tlc and native agree)"), "{entry}: {text}");
        assert_eq!(text.matches(expected).count(), 1, "{entry}: {text}");
    }
}

#[test]
fn symmetry_keeps_stuttering_liveness_counterexamples() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "symmetry_keeps_stuttering_liveness_counterexamples",
    ) {
        return;
    }
    let entry = "tests/fixtures/parity/native-symmetry-stutter.tal";
    let output = check(entry, "parity");
    let text = output_text(&output);
    assert!(output.status.success(), "{text}");
    assert_eq!(text.matches("(tlc and native agree)").count(), 2, "{text}");
    assert_eq!(
        text.matches("progress has a counterexample").count(),
        2,
        "{text}"
    );
}
