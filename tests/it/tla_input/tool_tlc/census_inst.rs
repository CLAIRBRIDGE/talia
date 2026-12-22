use super::*;

#[test]
fn assumes_reached_through_an_instance_are_not_checked_as_tlc_does() {
    if !tlc_available("assumes_reached_through_an_instance_are_not_checked_as_tlc_does") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        (
            "CenAsmExt",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
        (
            "CenAsmNest",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
        (
            "CenAsmLocal",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
    ];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}

#[test]
fn instance_positions_agree_with_tlc() {
    if !tlc_available("instance_positions_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        (
            "CenInstPlain",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
        (
            "CenLocalRoot",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
        (
            "CenInstExpr",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
        (
            "CenInstExt",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
        (
            "CenLocalInst",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
        (
            "CenScopeAsm",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
    ];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}
