use super::*;

const HELPER: &str = "state n: Int
init { n = 0 }
action go(k: Int) {
  require n < 3
  next { n' = n + k }
}
action tick {
  require n < 3
  next { n' = n + 1 }
}
action step_all {
  choose {
    choose k in {1, 2} { go(k) }
    tick
    next {}
  }
}
step { step_all }
invariant low { n <= 1 }
spec main {}
";

#[test]
fn a_tlc_step_named_by_a_helper_replays_only_as_a_step_of_its_calls() {
    let tlc =
        |values: &[(&str, i64)]| replayed_on(Some("tlc"), HELPER, "low", "main", trace_of(values));
    let real = tlc(&[("init", 0), ("step_all", 1), ("step_all", 2)]);
    assert!(
        real.replay.as_ref().is_some_and(|mark| mark.checked),
        "{real:#?}"
    );
    let no_branch_reaches_the_state = tlc(&[("init", 0), ("step_all", 1), ("step_all", 4)]);
    assert_eq!(
        fault(&no_branch_reaches_the_state),
        Some("step 2 (step_all) is not a step of the model from state 1"),
        "{no_branch_reaches_the_state:#?}"
    );
    let wrong_call = tlc(&[("init", 0), ("tick", 2), ("step_all", 2)]);
    assert_eq!(
        fault(&wrong_call),
        Some("step 1 (tick) is not a step of the model from state 0"),
        "{wrong_call:#?}"
    );
}

fn fault(job: &JobReport) -> Option<&str> {
    job.replay.as_ref().and_then(|mark| mark.fault.as_deref())
}

fn with_argument(mut trace: Trace, index: usize, name: &str, value: i64) -> Trace {
    trace.steps[index].action.arguments = vec![trace::Argument {
        name: name.into(),
        value: trace::Value::Int(value.to_string()),
    }];
    trace
}

#[test]
fn a_tlc_step_with_a_wrong_printed_argument_is_refused() {
    let tlc = |trace| replayed_on(Some("tlc"), HELPER, "low", "main", trace);
    let real = tlc(with_argument(
        trace_of(&[("init", 0), ("go", 2)]),
        1,
        "k",
        2,
    ));
    assert!(
        real.replay.as_ref().is_some_and(|mark| mark.checked),
        "{real:#?}"
    );
    let wrong = tlc(with_argument(
        trace_of(&[("init", 0), ("go", 2)]),
        1,
        "k",
        1,
    ));
    assert_eq!(
        fault(&wrong),
        Some("step 1 (go(1)) is not a step of the model from state 0"),
        "{wrong:#?}"
    );
}

const DEEP_HELPER: &str = "state n: Int
init { n = 0 }
action go(k: Int) {
  require n < 3
  next { n' = n + k }
}
action mid(k: Int) {
  go(k)
}
action jump {
  require n == 0
  next { n' = 3 }
}
action step_all {
  choose {
    choose k in {1, 2} { mid(k) }
    next {}
  }
}
step {
  choose {
    step_all
    jump
  }
}
invariant low { n <= 1 }
spec main {}
";

#[test]
fn a_tlc_step_named_two_calls_up_replays_only_through_its_calls() {
    let tlc = |trace| replayed_on(Some("tlc"), DEEP_HELPER, "low", "main", trace);
    let through_two_calls = tlc(trace_of(&[("init", 0), ("step_all", 1), ("step_all", 2)]));
    assert!(
        through_two_calls
            .replay
            .as_ref()
            .is_some_and(|mark| mark.checked),
        "{through_two_calls:#?}"
    );
    let off_the_call_path = tlc(trace_of(&[("init", 0), ("step_all", 3)]));
    assert_eq!(
        fault(&off_the_call_path),
        Some("step 1 (step_all) is not a step of the model from state 0"),
        "{off_the_call_path:#?}"
    );
    let middle = tlc(with_argument(
        trace_of(&[("init", 0), ("mid", 2)]),
        1,
        "k",
        2,
    ));
    assert!(
        middle.replay.as_ref().is_some_and(|mark| mark.checked),
        "{middle:#?}"
    );
    let middle_wrong_argument = tlc(with_argument(
        trace_of(&[("init", 0), ("mid", 2)]),
        1,
        "k",
        1,
    ));
    assert_eq!(
        fault(&middle_wrong_argument),
        Some("step 1 (mid(1)) is not a step of the model from state 0"),
        "{middle_wrong_argument:#?}"
    );
}
