#[test]
fn classifies_captured_tlc_outcomes() {
    let (_, build) = simple();
    let job = build
        .jobs
        .iter()
        .find(|job| job.kind == "temporal")
        .unwrap();
    assert_eq!(
        classify(
            Some(13),
            false,
            include_str!("../../../tests/fixtures/traces/simple-temporal.log"),
            job
        )
        .0,
        Actual::Counterexample
    );
    assert_eq!(
        crate::hash::checksum(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn parses_distinct_state_count_from_captured_tlc_output() {
    let output = include_str!("../../../tests/fixtures/traces/distinct-states.log");
    assert_eq!(distinct_states(output), Some(4145));
}

#[test]
fn classifies_success_witness_deadlock_and_timeout_like_python_runner() {
    let (_, build) = simple();
    let mut job = build.jobs[0].clone();
    let success = "@!@!@STARTMSG 2193:0 @!@!@\nModel checking completed. No error has been found.\n@!@!@ENDMSG 2193 @!@!@\n@!@!@STARTMSG 2186:0 @!@!@\nFinished.\n@!@!@ENDMSG 2186 @!@!@";
    assert_eq!(classify(Some(0), false, success, &job).0, Actual::Holds);
    job.kind = "reach".into();
    assert_eq!(
        classify(Some(0), false, success, &job).0,
        Actual::Unreachable
    );
    let witness = format!(
        "@!@!@STARTMSG 2110:1 @!@!@\nInvariant {} is violated.\n@!@!@ENDMSG 2110 @!@!@",
        job.checked_operator
    );
    assert_eq!(classify(Some(12), false, &witness, &job).0, Actual::Witness);
    let constant_false = format!(
        "@!@!@STARTMSG 2106:1 @!@!@\nThe invariant of {} is equal to FALSE\n@!@!@ENDMSG 2106 @!@!@",
        job.checked_operator
    );
    assert_eq!(
        classify(Some(1), false, &constant_false, &job).0,
        Actual::Witness
    );
    job.kind = "invariant".into();
    assert_eq!(
        classify(Some(1), false, &constant_false, &job).0,
        Actual::Counterexample
    );
    job.kind = "temporal".into();
    let constant_false_property = format!(
        "@!@!@STARTMSG 2106:1 @!@!@\nThe property of {} is equal to FALSE\n@!@!@ENDMSG 2106 @!@!@",
        job.checked_operator
    );
    assert_eq!(
        classify(Some(1), false, &constant_false_property, &job).0,
        Actual::Counterexample
    );
    let other_property = constant_false_property.replace(&job.checked_operator, "other_def");
    assert_eq!(
        classify(Some(1), false, &other_property, &job).0,
        Actual::ToolError
    );
    job.kind = "invariant".into();
    assert_eq!(
        classify(Some(1), false, &constant_false_property, &job).0,
        Actual::ToolError
    );
    job.kind = "assert".into();
    job.step = true;
    assert_eq!(
        classify(Some(12), false, &witness, &job),
        (Actual::Counterexample, None)
    );
    assert_eq!(
        classify(Some(1), false, &constant_false, &job),
        (Actual::Counterexample, None)
    );
    job.checked_operator.push_str("_other");
    assert_eq!(
        classify(Some(12), false, &witness, &job).0,
        Actual::ToolError
    );
    job.checked_operator
        .truncate(job.checked_operator.len() - "_other".len());
    job.kind = "refinement".into();
    job.step = true;
    let refinement_init = "@!@!@STARTMSG 2109:1 @!@!@\nProperty Init is violated by the initial state:\nv_count = 1\n@!@!@ENDMSG 2109 @!@!@";
    assert_eq!(
        classify(Some(13), false, refinement_init, &job),
        (Actual::Counterexample, None)
    );
    let action = format!(
        "@!@!@STARTMSG 2112:1 @!@!@\nAction property {} is violated.\n@!@!@ENDMSG 2112 @!@!@",
        job.checked_operator
    );
    assert_eq!(
        classify(Some(13), false, &action, &job).0,
        Actual::Counterexample
    );
    let deadlock = "@!@!@STARTMSG 2114:1 @!@!@\nDeadlock reached.\n@!@!@ENDMSG 2114 @!@!@";
    assert_eq!(
        classify(Some(11), false, deadlock, &job).0,
        Actual::Deadlock
    );
    assert_eq!(classify(None, true, "", &job).0, Actual::Timeout);
}

#[test]
fn parses_tlc_distinct_state_count() {
    let output = "Finished computing initial states: 1 distinct state generated\n\
                      3 states generated, 2 distinct states found, 0 states left on queue.";
    assert_eq!(distinct_states(output), Some(2));
    assert_eq!(
        distinct_states("Finished computing initial states: 1 distinct state generated"),
        Some(1)
    );
    assert_eq!(
        distinct_states(
            "Finished computing initial states: 3 states generated, with 2 of them distinct"
        ),
        Some(2)
    );
}
