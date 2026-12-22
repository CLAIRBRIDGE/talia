use super::*;

#[test]
fn set_forms_agree_with_tlc() {
    if !tlc_available("set_forms_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        (
            "CenSet1",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
        (
            "CenSet3",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
        (
            "CenSet4",
            vec![("Inv", "holds", Some(4)), ("deadlock", "holds", Some(4))],
        ),
        (
            "CenSet6",
            vec![("Inv", "holds", Some(4)), ("deadlock", "holds", Some(4))],
        ),
    ];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}

#[test]
fn membership_tests_and_is_finite_set_agree_with_tlc() {
    if !tlc_available("membership_tests_and_is_finite_set_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        (
            "CenSet10",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
        (
            "CenIsFinite",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
    ];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}
