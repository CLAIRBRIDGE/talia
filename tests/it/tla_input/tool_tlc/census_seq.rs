use super::*;

#[test]
fn tuples_and_strings_agree_with_tlc() {
    if !tlc_available("tuples_and_strings_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> =
        vec![("CenSeq4", vec![("Inv", "holds", Some(4))])];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}
