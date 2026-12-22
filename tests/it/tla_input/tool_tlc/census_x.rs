use super::*;

#[test]
fn one_operator_on_records_of_two_field_sets_agrees_with_tlc() {
    if !tlc_available("one_operator_on_records_of_two_field_sets_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "RecPoly",
        "RecPoly.cfg",
        &[("Inv", "holds", Some(6)), ("deadlock", "holds", Some(6))],
    );
    assert_both_stop("RecPoly", "RecPolyStop.cfg", &["InvStop"]);
}

#[test]
fn x_rows_that_design_066_did_not_mention_agree_with_tlc() {
    if !tlc_available("x_rows_that_design_066_did_not_mention_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        (
            "CenEquiv",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
        (
            "CenLabel",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
        (
            "CenFunDef",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
        (
            "CenInitReads",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
        (
            "CenAssumeRef",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
        (
            "CenLemmaInst",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
    ];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}
