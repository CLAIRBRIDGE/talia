use super::*;

#[test]
fn choose_over_integers_and_booleans_agrees_with_tlc() {
    if !tlc_available("choose_over_integers_and_booleans_agrees_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![(
        "CenCh1",
        vec![("Inv", "holds", Some(6)), ("deadlock", "holds", Some(6))],
    )];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}

#[test]
fn the_no_value_idiom_agrees_with_tlc() {
    if !tlc_available("the_no_value_idiom_agrees_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![(
        "CenChooseNone",
        vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
    )];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}
