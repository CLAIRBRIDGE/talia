use super::closure::{accepts, refuses};
use super::*;

fn place(stem: &str, source: &str) -> String {
    if source == "Comment" {
        format!("{stem}{source}.tla:6:22:")
    } else {
        format!("{stem}{source}.types:1:14:")
    }
}

#[test]
fn measure_without_parameter_is_refused() {
    for source in ["Comment", "File"] {
        refuses(
            &format!("MeasureNoParam{source}"),
            &[
                &place("MeasureNoParam", source),
                "the measure Fixed of F reads no parameter of F, so it has the same value at each self-call",
            ],
        );
    }
}

#[test]
fn measure_unchanged_parameters_are_refused() {
    for source in ["Comment", "File"] {
        refuses(
            &format!("MeasureUnchanged{source}"),
            &[
                &place("MeasureUnchanged", source),
                "the measure n of F reads only n, and each self-call passes n on unchanged",
            ],
        );
    }
}

#[test]
fn measure_one_token_controls_agree() {
    for stem in ["MeasureNoParamControl", "MeasureUnchangedControl"] {
        for source in ["Comment", "File"] {
            let spec = format!("{stem}{source}");
            accepts(&spec, "decreases n");
            if tlc_available("measure_one_token_controls_agree") {
                assert_equal(&spec, &format!("{spec}.cfg"), &[("Inv", "holds", Some(1))]);
            }
        }
    }
}

fn runtime_error(spec: &str) {
    accepts(spec, "decreases n");
    if !tlc_available("measure_runtime_error") {
        return;
    }
    let report = judge(spec, &format!("{spec}.cfg"));
    let row = report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["job"] == "Inv")
        .unwrap();
    assert_eq!(row["tlc"]["verdict"], "holds", "{report:#}");
    assert_eq!(row["native"]["verdict"], "error", "{report:#}");
    assert!(
        row["native"]["detail"]
            .as_str()
            .unwrap_or_default()
            .contains("does not decrease"),
        "{report:#}"
    );
    assert_eq!(report["equal"], false, "{report:#}");
}

#[test]
fn measure_other_wrong_still_stops_at_runtime() {
    for spec in ["MeasureOtherWrongComment", "MeasureOtherWrongFile"] {
        runtime_error(spec);
    }
}

#[test]
fn measure_mutual_unchanged_is_refused() {
    refuses(
        "MeasureMutualFile",
        &[
            "MeasureMutualFile.types:1:14:",
            "the measure n of F reads only n, and each self-call passes n on unchanged",
        ],
    );
}

#[test]
fn measure_every_call_must_be_proved() {
    for spec in ["MeasureChangedBranchFile", "MeasureUnfollowedFile"] {
        runtime_error(spec);
    }
}

#[test]
fn enabled_instance_unused_agrees() {
    accepts("EnabledInstUnused", "enabled abs_a");
    if tlc_available("enabled_instance_unused_agrees") {
        assert_equal(
            "EnabledInstUnused",
            "EnabledInstUnused.cfg",
            &[("Inv", "holds", Some(2))],
        );
    }
}
