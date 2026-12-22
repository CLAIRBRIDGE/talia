use super::*;

macro_rules! agree {
    ($test:ident, $cfg:literal, [$(($job:literal, $verdict:literal, $states:expr)),+]) => {
        #[test]
        fn $test() {
            if !tlc_available(stringify!($test)) {
                return;
            }
            assert_equal(
                "unsetpath/Unset",
                concat!("unsetpath/", $cfg, ".cfg"),
                &[$(($job, $verdict, $states)),+],
            );
        }
    };
}

agree!(
    unset_path_a_false_test_before_the_end_agrees_with_tlc,
    "UnsetMiss",
    [("Inv", "holds", Some(6))]
);
agree!(
    unset_path_a_violated_invariant_agrees_with_tlc,
    "UnsetMissLow",
    [("Low", "violated", None)]
);
agree!(
    unset_path_a_false_test_after_the_branch_agrees_with_tlc,
    "UnsetLate",
    [("Inv", "holds", Some(6))]
);

fn both_stop(spec: &str, cfg: &str, jobs: &[&str], place: &str) {
    let report = judge(spec, cfg);
    assert_eq!(report["judged"], false, "{report:#}");
    for row in report["rows"].as_array().unwrap() {
        if !jobs.iter().any(|job| row["job"] == *job) {
            assert_eq!(row["equal"], true, "{spec} with {cfg}: {report:#}");
            continue;
        }
        assert_eq!(row["tlc"]["verdict"], "error", "{report:#}");
        assert_eq!(row["native"]["verdict"], "error", "{report:#}");
        let detail = row["native"]["detail"].as_str().unwrap_or_default();
        assert!(
            detail.contains("reached unreachable")
                && detail.contains(&format!("{place}: an action path that does not set y'")),
            "{spec} with {cfg}: {report:#}"
        );
    }
}

#[test]
fn unset_path_a_path_taken_to_its_end_stops_both() {
    if !tlc_available("unset_path_a_path_taken_to_its_end_stops_both") {
        return;
    }
    both_stop(
        "unsetpath/Unset",
        "unsetpath/UnsetHit.cfg",
        &["Inv"],
        "Unset.tla:10:1",
    );
    both_stop(
        "RefuseHalf",
        "RefuseHalf.cfg",
        &["deadlock"],
        "RefuseHalf.tla:4:1",
    );
}
