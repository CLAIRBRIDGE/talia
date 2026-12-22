use super::*;

#[test]
fn if_and_case_agree_with_tlc() {
    if !tlc_available("if_and_case_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![(
        "CenCtl1",
        vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
    )];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}
