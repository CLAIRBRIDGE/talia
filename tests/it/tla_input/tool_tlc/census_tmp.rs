use super::*;

#[test]
fn specification_property_and_proofs_agree_with_tlc() {
    if !tlc_available("specification_property_and_proofs_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        (
            "CenTmp5",
            vec![
                ("Inv", "holds", Some(3)),
                ("AlwaysSmall", "holds", Some(3)),
                ("deadlock", "holds", Some(3)),
            ],
        ),
        (
            "CenTmp18",
            vec![("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
    ];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}

#[test]
fn temporal_rows_agree_with_tlc() {
    if !tlc_available("temporal_rows_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        (
            "CenTmp8",
            vec![
                ("Often", "holds", Some(2)),
                ("Later", "holds", Some(2)),
                ("deadlock", "holds", Some(2)),
            ],
        ),
        (
            "CenTmp9",
            vec![
                ("RefSpec", "holds", Some(2)),
                ("deadlock", "holds", Some(2)),
            ],
        ),
        (
            "CenTmp15",
            vec![("Visits", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        ),
    ];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}
