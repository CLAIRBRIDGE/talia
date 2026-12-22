use super::*;

#[test]
fn fair_guard_fairness_on_a_whole_alternative_agrees_with_tlc() {
    if !tlc_available("fair_guard_fairness_on_a_whole_alternative_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "fairguard/FairGuard",
        "fairguard/FairGuardBare.cfg",
        &[("Two", "holds", Some(3)), ("deadlock", "holds", Some(3))],
    );
    assert_equal(
        "fairguard/FairGuard",
        "fairguard/FairGuardBareLive.cfg",
        &[("Live", "violated", None), ("deadlock", "holds", Some(3))],
    );
    assert_equal(
        "fairguard/FairRoutes",
        "fairguard/FairRoutesOr.cfg",
        &[("Live", "holds", Some(4)), ("deadlock", "holds", Some(4))],
    );
}

#[test]
fn fair_guard_fairness_behind_a_guard_as_a_premise_agrees_with_tlc() {
    if !tlc_available("fair_guard_fairness_behind_a_guard_as_a_premise_agrees_with_tlc") {
        return;
    }
    let holds = |states| {
        [
            ("Live", "holds", Some(states)),
            ("deadlock", "holds", Some(states)),
        ]
    };
    assert_equal(
        "fairguard/FairGuard",
        "fairguard/FairGuardUp.cfg",
        &holds(3),
    );
    assert_equal(
        "fairguard/FairGuardLet",
        "fairguard/FairGuardLet.cfg",
        &holds(3),
    );
    assert_equal(
        "fairguard/FairGuardArg",
        "fairguard/FairGuardArg.cfg",
        &holds(3),
    );
    assert_equal(
        "fairguard/FairGuardConst",
        "fairguard/FairGuardConst.cfg",
        &holds(2),
    );
    for cfg in ["If", "Case", "Def"] {
        assert_equal(
            "fairguard/FairRoutes",
            &format!("fairguard/FairRoutes{cfg}.cfg"),
            &holds(3),
        );
    }
    assert_equal("fairguard/FairPrem", "fairguard/PremSF.cfg", &holds(3));
    assert_equal("fairguard/FairFam", "fairguard/FairFam.cfg", &holds(2));
    assert_equal(
        "fairguard/FairChoice",
        "fairguard/FairChoice.cfg",
        &holds(3),
    );
    assert_equal("fairguard/FairTuple", "fairguard/FairTuple.cfg", &holds(3));
    assert_equal(
        "fairguard/FairGuard",
        "fairguard/FairGuard.cfg",
        &[("Live", "violated", None), ("deadlock", "holds", Some(3))],
    );
    assert_equal(
        "fairguard/FairFam",
        "fairguard/FairFamOne.cfg",
        &[("Live", "violated", None), ("deadlock", "holds", Some(2))],
    );
    assert_equal(
        "fairguard/FairKeep",
        "fairguard/FairKeep.cfg",
        &[("Live", "violated", None), ("deadlock", "holds", Some(3))],
    );
    assert_equal(
        "fairguard/FairStep",
        "fairguard/FairStep.cfg",
        &[("Stay", "violated", None), ("deadlock", "holds", Some(4))],
    );
    assert_equal(
        "fairguard/FairPremQ",
        "fairguard/FairPremQ.cfg",
        &[("PIn", "holds", Some(2)), ("deadlock", "holds", Some(2))],
    );
}

#[test]
fn fair_guard_the_premise_only_on_parts_under_fairness_agrees_with_tlc() {
    if !tlc_available("fair_guard_the_premise_only_on_parts_under_fairness_agrees_with_tlc") {
        return;
    }
    for (cfg, job, verdict) in [
        ("PremInit", "InitBad", "violated"),
        ("PremBox", "BoxBad", "violated"),
        ("PremAct", "ActBad", "violated"),
        ("PremMixed", "Mixed", "holds"),
        ("PremMixedAll", "MixedAll", "holds"),
        ("PremStopInv", "Inv", "holds"),
        ("PremStopBox", "BoxOk", "holds"),
    ] {
        let states = (verdict == "holds").then_some(3);
        assert_equal(
            "fairguard/FairPrem",
            &format!("fairguard/{cfg}.cfg"),
            &[(job, verdict, states), ("deadlock", "holds", Some(3))],
        );
    }
}

#[test]
fn fair_guard_an_overflow_inside_enabled_is_marked() {
    if !tlc_available("fair_guard_an_overflow_inside_enabled_is_marked") {
        return;
    }
    let report = judge("fairguard/FairOver", "fairguard/FairOver.cfg");
    assert_eq!(report["judged"], false, "{report:#}");
    let live = report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["job"] == "Live")
        .unwrap();
    assert_eq!(live["tlc"]["verdict"], "error", "{report:#}");
    let detail = live["native"]["detail"].as_str().unwrap_or_default();
    assert!(
        detail.contains("values exceed TLC's 32-bit range; TLC cannot cross-check this model"),
        "{report:#}"
    );
}

#[test]
fn fair_guard_a_stutter_and_a_bounded_box_agree_with_tlc() {
    if !tlc_available("fair_guard_a_stutter_and_a_bounded_box_agree_with_tlc") {
        return;
    }
    assert_equal(
        "fairguard/FairStutter",
        "fairguard/FairStutter.cfg",
        &[("Live", "holds", Some(3)), ("deadlock", "holds", Some(3))],
    );
    assert_equal(
        "fairguard/FairStutterY",
        "fairguard/FairStutterY.cfg",
        &[("Live", "holds", Some(4)), ("deadlock", "holds", Some(4))],
    );
    assert_equal(
        "fairguard/FairPrem",
        "fairguard/PremBoxAll.cfg",
        &[("BoxAll", "holds", Some(3)), ("deadlock", "holds", Some(3))],
    );
}

#[test]
fn fair_guard_a_route_the_proof_does_not_count_as_a_premise_agrees_with_tlc() {
    if !tlc_available("fair_guard_a_route_the_proof_does_not_count_as_a_premise_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "fairguard/FairProof",
        "fairguard/FairProofTwiceLive.cfg",
        &[("Live", "holds", Some(6))],
    );
}
