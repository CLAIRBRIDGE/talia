use super::*;

#[test]
fn native_and_tlc_clause_outcomes_and_distinct_states_agree() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "native_and_tlc_clause_outcomes_and_distinct_states_agree",
    ) {
        return;
    }
    for fixture in [
        "state",
        "several-start",
        "action",
        "action-holds",
        "view",
        "combined",
    ] {
        let (checked, compilation) = compile_fixture(fixture);
        let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let tlc = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        if support::skip_when_denied(
            tlc.jobs.iter().any(|job| {
                job.error.as_deref().is_some_and(|error| {
                    error.contains("Listen failed on port")
                        || error.contains("Operation not permitted")
                })
            }),
            "native_and_tlc_clause_outcomes_and_distinct_states_agree",
            "TLC cannot open its worker socket in this environment",
        ) {
            return;
        }
        for (native, tlc) in native.jobs.iter().zip(&tlc.jobs) {
            assert_eq!(
                native.actual, tlc.actual,
                "{fixture}: {}; TLC error: {:?}",
                native.property, tlc.error
            );
            if tlc.states.is_some() || !matches!(tlc.actual, talia::trace::Actual::Counterexample) {
                assert_eq!(native.states, tlc.states, "{fixture}: {}", native.property);
            }
        }
        if fixture == "state" {
            assert_eq!(
                tlc.clauses,
                vec![
                    "constraint counters_bounded: applied (TLC does not count the states it stops)"
                ]
            );
        }
    }

    let (checked, compilation) = compile_instance_clauses();
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let tlc = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    for (native, tlc) in native.jobs.iter().zip(&tlc.jobs) {
        assert_eq!(
            native.actual, tlc.actual,
            "instance-clauses: {}; TLC error: {:?}",
            native.property, tlc.error
        );
        assert_eq!(
            native.states, tlc.states,
            "instance-clauses: {}",
            native.property
        );
    }
}
