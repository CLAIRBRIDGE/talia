use super::*;

pub(super) fn require_tlc(test: &str) {
    talia::test_tools::require_tool("Java/TLC", talia::trace::discover(), test);
}

fn real(spec: &str, job: Option<&str>) -> Replay {
    let (tla, cfg) = (
        fixture(&format!("{spec}.tla")),
        fixture(&format!("{spec}.cfg")),
    );
    let parsed = talia::tla_input::read_cfg(&cfg).unwrap();
    match traces(&tla, &cfg, &parsed, job).into_iter().next() {
        Some(Err(replay)) => *replay,
        other => panic!("{spec} {job:?}: no replay: {other:?}"),
    }
}

fn check(replay: &Replay) -> (bool, Option<u64>) {
    let outcome = replay.run().unwrap();
    (module::accepted(&outcome), outcome.states)
}

#[test]
fn corrupted_invariant_traces_are_rejected_by_tlc() {
    require_tlc("corrupted_invariant_traces_are_rejected_by_tlc");
    let replay = real("Jugs", Some("NotSolved"));
    let expected: Vec<Vec<&str>> = [
        ["0", "0"],
        ["5", "0"],
        ["2", "3"],
        ["2", "0"],
        ["0", "2"],
        ["5", "2"],
        ["4", "3"],
    ]
    .iter()
    .map(|state| state.to_vec())
    .collect();
    assert_eq!(replay.variables, ["big", "small"]);
    assert_eq!(replay.states, expected, "{}", replay.module());
    assert_eq!(check(&replay), (true, None), "{}", replay.module());
    let mutant = |change: &dyn Fn(&mut Vec<Vec<String>>)| {
        let mut changed = replay.clone();
        change(&mut changed.states);
        changed
    };
    let cases: [(&str, Replay, u64); 5] = [
        (
            "a changed value in state 3",
            mutant(&|states| states[2][0] = "99".into()),
            2,
        ),
        (
            "a dropped step (state 3)",
            mutant(&|states| {
                states.remove(2);
            }),
            2,
        ),
        (
            "two swapped steps (states 3 and 4)",
            mutant(&|states| states.swap(2, 3)),
            2,
        ),
        (
            "a first state that is not initial (state 1 dropped)",
            mutant(&|states| {
                states.remove(0);
            }),
            0,
        ),
        (
            "a last state that satisfies NotSolved (state 7 dropped)",
            mutant(&|states| {
                states.pop();
            }),
            6,
        ),
    ];
    for (what, changed, reached) in cases {
        assert_eq!(
            check(&changed),
            (false, Some(reached)),
            "{what}:\n{}",
            changed.module()
        );
    }
}

#[test]
fn corrupted_deadlock_traces_are_rejected_by_tlc() {
    require_tlc("corrupted_deadlock_traces_are_rejected_by_tlc");
    let replay = real("PrimeArg", None);
    assert_eq!(replay.states.len(), 4, "{}", replay.module());
    assert_eq!(check(&replay), (true, None), "{}", replay.module());
    let mut early = replay.clone();
    early.states.pop();
    assert_eq!(check(&early), (false, Some(3)), "{}", early.module());
    let mut skip = replay.clone();
    skip.states.remove(2);
    assert_eq!(check(&skip), (false, Some(2)), "{}", skip.module());
}

fn changed(replay: &Replay, at: usize, variable: &str, from: &str, to: &str) -> Replay {
    let column = replay
        .variables
        .iter()
        .position(|name| name == variable)
        .unwrap_or_else(|| panic!("no variable {variable}: {}", replay.module()));
    let mut changed = replay.clone();
    let value = &mut changed.states[at][column];
    assert!(
        value.contains(from),
        "{from:?} not in {value}:\n{}",
        replay.module()
    );
    *value = value.replacen(from, to, 1);
    changed
}

#[test]
fn corrupted_values_of_each_kind_and_a_wrong_property_are_rejected_by_tlc() {
    require_tlc("corrupted_values_of_each_kind_and_a_wrong_property_are_rejected_by_tlc");
    let merge = real("Merge", Some("NoTwoWrites"));
    let option = real("OptVal", Some("Small"));
    let sum = real("SumTag", Some("NotOne"));
    for replay in [&merge, &option, &sum] {
        assert_eq!(check(replay), (true, None), "{}", replay.module());
    }
    let cases = [
        ("a model value", changed(&merge, 1, "log", "w1", "r1"), 2),
        (
            "an Option value",
            changed(&option, 2, "last", "1", "NoVal"),
            2,
        ),
        (
            "a record field",
            changed(&sum, 1, "msg", "val |-> 1", "val |-> 2"),
            1,
        ),
        (
            "a sum constructor",
            changed(&sum, 2, "msg", "\"1a\", bal |-> 1", "\"end\""),
            2,
        ),
    ];
    for (what, replay, reached) in cases {
        assert_eq!(
            check(&replay),
            (false, Some(reached)),
            "{what}:\n{}",
            replay.module()
        );
    }
    let mut other = real("Jugs", Some("NotSolved"));
    other.end = End::Invariant("TypeOK".into());
    assert_eq!(check(&other), (false, Some(7)), "{}", other.module());
}
