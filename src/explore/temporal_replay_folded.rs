use super::*;

fn constant_eventually() -> String {
    LOOP.replace(
        "temporal p { eventually { n == 2 } }",
        "const off = 0\ntemporal p { always { eventually { off == 1 } } }",
    )
}

#[test]
fn tlc_folded_eventually_with_no_fair_stuttering_end_is_not_checked() {
    let prefix = trace(&[("init", 0)], None);
    let report = injected_with_named_invariant(&constant_eventually(), prefix.clone(), "tlc", true);
    let job = &report.jobs[0];
    assert_eq!(job.actual, Actual::NotChecked, "{job:#?}");
    assert!(job.trace.is_none());
    assert!(job.error.as_ref().unwrap().contains("TLC cannot check p"));
    let unnamed = injected(&constant_eventually(), prefix.clone(), "tlc");
    assert_refused(&unnamed, &prefix, "the run does not break p", "test mode");
}

#[test]
fn tlc_folded_eventually_does_not_hide_an_invalid_initial_state() {
    let trace = trace(&[("init", 1)], None);
    let report = injected_with_named_invariant(&constant_eventually(), trace.clone(), "tlc", true);
    assert_refused(
        &report,
        &trace,
        "state 0 is not an initial state",
        "test mode",
    );
}

#[test]
fn tlc_folded_eventually_does_not_hide_a_lost_lasso_suffix() {
    let source = LOOP.replace(
        "temporal p { eventually { n == 2 } }",
        "const on = 1\ntemporal p { eventually { on == 1 } && always { eventually { False } } }",
    );
    let complete = injected(&source, cycle(), "tlc");
    assert!(
        complete.jobs[0].replay.as_ref().unwrap().checked,
        "{complete:#?}"
    );
    let prefix = trace(&[("init", 0)], None);
    let report = injected(&source, prefix.clone(), "tlc");
    assert_refused(&report, &prefix, "the run does not break p", "test mode");
    let named = injected_with_named_invariant(&source, prefix.clone(), "tlc", true);
    assert_refused(&named, &prefix, "the run does not break p", "test mode");
}
