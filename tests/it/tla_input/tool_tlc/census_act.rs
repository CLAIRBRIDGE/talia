use super::*;

#[test]
fn a_pluscal_translation_agrees_with_tlc() {
    if !tlc_available("a_pluscal_translation_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "PCalCount",
        "PCalCount.cfg",
        &[
            ("Inv", "holds", Some(13)),
            ("Termination", "holds", Some(13)),
            ("AllDone", "holds", Some(13)),
            ("deadlock", "holds", Some(13)),
        ],
    );
}

#[test]
fn action_forms_agree_with_tlc() {
    if !tlc_available("action_forms_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        (
            "CenAct1",
            vec![("Inv", "holds", Some(6)), ("deadlock", "holds", Some(6))],
        ),
        (
            "CenAct4",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
        (
            "CenAct7",
            vec![("Inv", "holds", Some(6)), ("deadlock", "holds", Some(6))],
        ),
        (
            "CenWriteSame",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
    ];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}

#[test]
fn primes_and_action_arguments_agree_with_tlc() {
    if !tlc_available("primes_and_action_arguments_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        (
            "CenPrimeExpr",
            vec![("Inv", "holds", Some(3)), ("deadlock", "deadlock", None)],
        ),
        (
            "CenPrimeAll",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
        (
            "CenActionArg",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
    ];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}
