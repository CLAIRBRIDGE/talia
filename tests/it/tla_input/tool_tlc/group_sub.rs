use super::forms15::refused;
use super::*;

const TMP4: &str = "fairness on a formula that is not built from the actions of Next (census TMP4)";

#[test]
fn a_sub_disjunction_of_a_next_call_agrees_with_tlc() {
    if !tlc_available("a_sub_disjunction_of_a_next_call_agrees_with_tlc") {
        return;
    }
    let live = |verdict: &'static str, states: u64| {
        let found = (verdict == "holds").then_some(states);
        vec![
            ("Live", verdict, found),
            ("deadlock", "holds", Some(states)),
        ]
    };
    assert_equal(
        "groupsub/GroupSub",
        "groupsub/GroupSubFair.cfg",
        &live("holds", 6),
    );
    assert_equal(
        "groupsub/GroupSub",
        "groupsub/GroupSubDisj.cfg",
        &live("violated", 6),
    );
    assert_equal(
        "groupsub/GroupSub",
        "groupsub/GroupSubPlain.cfg",
        &live("violated", 6),
    );
    assert_equal(
        "groupsub/GroupSubEach",
        "groupsub/GroupSubEachGroup.cfg",
        &live("violated", 4),
    );
    assert_equal(
        "groupsub/GroupSubEach",
        "groupsub/GroupSubEachEach.cfg",
        &live("holds", 4),
    );
}

#[test]
fn bcast_folklore_at_three_processes_agrees_with_tlc() {
    if !tlc_available("bcast_folklore_at_three_processes_agrees_with_tlc") {
        return;
    }
    let props = [
        "TypeOK",
        "UnforgLtl",
        "CorrLtl",
        "RelayLtl",
        "ReliableChan",
        "deadlock",
    ];
    let fair: Vec<_> = props
        .iter()
        .map(|job| (*job, "holds", Some(3700)))
        .collect();
    assert_equal(
        "groupsub/BcastFolklore3",
        "groupsub/BcastFolklore3.cfg",
        &fair,
    );
    let plain: Vec<_> = props
        .iter()
        .map(|job| match *job {
            "CorrLtl" | "RelayLtl" | "ReliableChan" => (*job, "violated", None),
            _ => (*job, "holds", Some(3700)),
        })
        .collect();
    assert_equal(
        "groupsub/BcastFolklore3",
        "groupsub/BcastFolklore3NoFair.cfg",
        &plain,
    );
}

#[test]
fn conjunctions_that_do_not_match_part_by_part_are_refused() {
    let spec = "groupsub/GroupSubRefuse";
    refused(
        spec,
        "groupsub/GroupSubRefuseGuard.cfg",
        "GroupSubRefuse.tla:20:47",
        TMP4,
    );
    refused(
        spec,
        "groupsub/GroupSubRefuseOrder.cfg",
        "GroupSubRefuse.tla:21:63",
        TMP4,
    );
    refused(
        spec,
        "groupsub/GroupSubRefuseDrop.cfg",
        "GroupSubRefuse.tla:22:62",
        TMP4,
    );
    refused(
        spec,
        "groupsub/GroupSubRefuseForeign.cfg",
        "GroupSubRefuse.tla:23:65",
        TMP4,
    );
}
