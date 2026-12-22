use super::*;

#[test]
fn forms_that_stop_early_in_the_same_order_agree_with_tlc() {
    if !tlc_available("forms_that_stop_early_in_the_same_order_agree_with_tlc") {
        return;
    }
    assert_equal(
        "ShortCircuit",
        "ShortCircuit.cfg",
        &[
            ("IntAll", "violated", None),
            ("IntAny", "holds", Some(2)),
            ("ModAll", "violated", None),
            ("ProdAll", "violated", None),
            ("TagAny", "holds", Some(2)),
            ("TagAll", "holds", Some(2)),
            ("TagImp", "holds", Some(2)),
            ("TagLet", "holds", Some(2)),
            ("OrL", "holds", Some(2)),
            ("ImpL", "holds", Some(2)),
            ("IfL", "holds", Some(2)),
            ("deadlock", "holds", Some(2)),
        ],
    );
}

#[test]
fn forms_that_stop_in_another_order_are_refused() {
    for (spec, place, construct) in [
        (
            "RefuseQuantOrder",
            "8:18",
            "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops",
        ),
        (
            "RefuseQuantMany",
            "8:18",
            "\\A or \\E with two or more bound names and a body that can reach a place where TLC stops",
        ),
        (
            "RefuseChooseStop",
            "8:19",
            "CHOOSE with a condition that can reach a place where TLC stops",
        ),
        (
            "RefuseGuardStop",
            "8:12",
            "a \\/ or \\E in a condition of an action that TLC reads before every primed variable has a value, where a part after the first can reach a place where TLC stops",
        ),
        (
            "RefuseWriteStop",
            "8:18",
            "a value written to a primed variable before a later condition of the same action, where the value can reach a place where TLC stops",
        ),
    ] {
        assert_refused(
            spec,
            &format!("{}:{place}", fixture(&format!("{spec}.tla")).display()),
            construct,
        );
    }
}

#[test]
fn a_test_after_a_write_that_can_stop_is_refused() {
    for (spec, place, construct) in [
        (
            "RefuseWriteTwice",
            "9:15",
            "a value written to a primed variable before a later condition of the same action, where the value can reach a place where TLC stops",
        ),
        (
            "RefuseWriteKeep",
            "9:15",
            "a value written to a primed variable before a later condition of the same action, where the value can reach a place where TLC stops",
        ),
        (
            "RefuseInitWrite",
            "8:14",
            "a value written to a variable in Init before a later condition of Init, where the value can reach a place where TLC stops",
        ),
    ] {
        assert_refused(
            spec,
            &format!("{}:{place}", fixture(&format!("{spec}.tla")).display()),
            construct,
        );
    }
}

#[test]
fn init_reads_its_conjuncts_as_tlc_does() {
    if !tlc_available("init_reads_its_conjuncts_as_tlc_does") {
        return;
    }
    assert_equal(
        "InitValue",
        "InitValue.cfg",
        &[("Small", "holds", Some(1)), ("deadlock", "holds", Some(1))],
    );
    assert_both_stop("InitValue", "InitValueStop.cfg", &["Small", "deadlock"]);
}

#[test]
fn tlc_errors_of_its_own_follow_the_same_rules() {
    for (spec, place, construct) in [
        (
            "RefuseErrQuant",
            "8:19",
            "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops",
        ),
        (
            "RefuseErrGuard",
            "7:12",
            "a \\/ or \\E in a condition of an action that TLC reads before every primed variable has a value, where a part after the first can reach a place where TLC stops",
        ),
    ] {
        assert_refused(
            spec,
            &format!("{}:{place}", fixture(&format!("{spec}.tla")).display()),
            construct,
        );
    }
    if !tlc_available("tlc_errors_of_its_own_follow_the_same_rules") {
        return;
    }
    assert_equal(
        "ErrOrder",
        "ErrOrder.cfg",
        &[
            ("IdxRange", "holds", Some(2)),
            ("IntDiv", "holds", Some(2)),
            ("Floor", "holds", Some(2)),
            ("Neg", "violated", None),
            ("deadlock", "holds", Some(2)),
        ],
    );
}

#[test]
fn reads_and_choose_follow_the_domain_proof() {
    for (spec, place, construct) in [
        (
            "RefuseFnDom",
            "9:8",
            "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops",
        ),
        (
            "RefuseChooseNone",
            "8:9",
            "CHOOSE with a condition that can reach a place where TLC stops",
        ),
    ] {
        assert_refused(
            spec,
            &format!("{}:{place}", fixture(&format!("{spec}.tla")).display()),
            construct,
        );
    }
    if !tlc_available("reads_and_choose_follow_the_domain_proof") {
        return;
    }
    assert_equal(
        "DomProof",
        "DomProof.cfg",
        &[
            ("Two", "holds", Some(10)),
            ("Str", "holds", Some(10)),
            ("Pick", "holds", Some(10)),
            ("Votes", "holds", Some(10)),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn a_prefix_minus_right_of_div_is_a_syntax_error() {
    let tla = fixture("RefuseDivNeg.tla");
    let out = new_folder("RefuseDivNeg");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    let expected = format!(
        "{}:6:27: TLA+ syntax: \\div and - need parentheses (their precedences overlap)",
        tla.display()
    );
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
}
