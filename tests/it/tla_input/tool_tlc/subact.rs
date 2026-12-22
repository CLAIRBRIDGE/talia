use super::*;

macro_rules! agree {
    ($test:ident, $root:literal, $cfg:literal, [$(($job:literal, $verdict:literal, $states:expr)),+]) => {
        #[test]
        fn $test() {
            if !tlc_available(stringify!($test)) {
                return;
            }
            assert_equal(
                concat!("subact/", $root),
                concat!("subact/", $cfg, ".cfg"),
                &[$(($job, $verdict, $states)),+],
            );
        }
    };
}

agree!(
    subact_a_bracket_as_a_conjunct_agrees_with_tlc,
    "SubAct",
    "SubActInv",
    [("Inv", "holds", Some(8)), ("deadlock", "holds", Some(8))]
);
agree!(
    subact_a_violated_invariant_agrees_with_tlc,
    "SubAct",
    "SubActLow",
    [("Low", "violated", None), ("deadlock", "holds", Some(8))]
);
agree!(
    subact_an_angle_form_agrees_with_tlc,
    "Angle",
    "Angle",
    [("Inv", "holds", Some(3)), ("deadlock", "deadlock", None)]
);

#[test]
fn subact_census_angle_stops_both_where_tlc_stops() {
    if !tlc_available("subact_census_angle_stops_both_where_tlc_stops") {
        return;
    }
    let report = judge("CenAngle", "CenAngle.cfg");
    assert_eq!(report["judged"], false, "{report:#}");
    for row in report["rows"].as_array().unwrap() {
        assert_eq!(row["tlc"]["verdict"], "error", "{report:#}");
        assert_eq!(row["native"]["verdict"], "error", "{report:#}");
        let detail = row["native"]["detail"].as_str().unwrap_or_default();
        assert!(
            detail.contains("reached unreachable")
                && detail.contains("CenAngle.tla:6:1: an action path that does not set x'"),
            "{report:#}"
        );
    }
}
