use super::closure::{accepts, accepts_all, refuses, refuses_cast};
use super::*;

#[test]
fn cast_sum_direction() {
    refuses(
        "CastSumBack",
        &[
            "CastSumBack.tla:8:26:",
            "a value of a declared sum or Option meets a slot of one of its kinds",
            "the import does not narrow a value there",
        ],
    );
    accepts("CastSumRight", "Floor(0)");
    if tlc_available("cast_sum_direction") {
        assert_equal(
            "CastSumRight",
            "CastSumRight.cfg",
            &[("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        );
    }
}

#[test]
fn cast_assignment_targets() {
    for (spec, place) in [
        ("CastLhs", "7:20"),
        ("CastLhsIn", "7:20"),
        ("CastLhsInit", "6:20"),
        ("CastLhsInitIn", "6:20"),
    ] {
        refuses(
            spec,
            &[
                &format!("{spec}.tla:{place}:"),
                "cast cannot convert the assignment target x",
                "annotate the VARIABLE declaration",
            ],
        );
    }
    accepts("CastRhs", "Some(0)");
    accepts("CastRhs", "Some(1)");
    if tlc_available("cast_assignment_targets") {
        assert_equal(
            "CastRhs",
            "CastRhs.cfg",
            &[("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        );
    }
}

#[test]
fn cast_input_kind_is_independent_of_use_order() {
    for (spec, first, second) in [
        ("CastOrderEarly", "Some(0) == Some(0)", "0 == 0"),
        ("CastOrderLate", "0 == 0", "Some(0) == Some(0)"),
    ] {
        let init = format!(
            "init {{\n  choose init_state in (if {first} {{ (if {second} {{ {{0}} }} else {{ set.empty() }}) }} else {{ set.empty() }}) {{\n    x = init_state\n  }}\n}}"
        );
        accepts_all(
            spec,
            &[
                "state x: Int",
                &init,
                "x' = 1",
                "invariant inv {\n  x >= 0\n}",
            ],
        );
        if tlc_available("cast_input_kind_is_independent_of_use_order") {
            assert_equal(
                spec,
                &format!("{spec}.cfg"),
                &[("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
            );
        }
    }
    refuses(
        "CastNameUnknown",
        &[
            "CastNameUnknown.tla:5:25:",
            "does not fit the cast Int",
            "type is not known independently of its cast",
        ],
    );
}

#[test]
fn cast_expanded_let_inputs_keep_their_independent_kinds() {
    for (spec, value) in [
        ("CastExpandedArithmeticControl", "1 + 1 == 2"),
        ("CastExpandedSiblingControl", "1 == 1"),
        ("CastExpandedDiscardControl", "True"),
    ] {
        accepts_all(
            spec,
            &["state x: Bool", &format!("invariant inv {{\n  {value}\n}}")],
        );
        if tlc_available("cast_expanded_let_inputs_keep_their_independent_kinds") {
            assert_equal(
                spec,
                &format!("{spec}.cfg"),
                &[("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
            );
        }
    }
    refuses_cast(
        "CastExpandedMulti",
        "6:31",
        "6:55",
        "Int",
        &["one value has two kinds"],
    );
    refuses(
        "CastUnusedName",
        &[
            "CastUnusedName.tla:6:31:",
            "does not fit the cast Int",
            "type is not known independently of its cast",
        ],
    );
}

#[test]
fn cast_unreached_operator() {
    refuses(
        "CastDead",
        &["CastDead.tla:5:20:", "does not fit the cast Bool"],
    );
}

#[test]
fn cast_junction_boundary() {
    refuses(
        "CastJunction",
        &["CastJunction.tla:5:19:", "does not fit the cast Int"],
    );
}

#[test]
fn cast_expanded_call() {
    refuses(
        "CastCallLet",
        &["CastCallLet.tla:6:36:", "does not fit the cast Bool"],
    );
}

#[test]
fn cast_expansion_let_collapse() {
    refuses(
        "CastAroundLet",
        &["CastAroundLet.tla:6:19:", "does not fit the cast Bool"],
    );
}

#[test]
fn cast_instance_let_collapse() {
    refuses(
        "CastLetInst",
        &["CastLetInst.tla:6:19:", "does not fit the cast Bool"],
    );
}

#[test]
fn cast_recursive_let_collapse() {
    refuses(
        "CastLetRec",
        &["CastLetRec.tla:6:19:", "does not fit the cast Bool"],
    );
}

#[test]
fn cast_lambda_substitution() {
    refuses_cast(
        "CastLambda",
        "7:36",
        "7:8",
        "Bool",
        &["one value has two kinds"],
    );
}

#[test]
fn cast_lambda_applied_parameter() {
    refuses_cast(
        "CastLambdaApplied",
        "7:36",
        "7:8",
        "Bool",
        &["one value has two kinds"],
    );
    for spec in ["CastLambdaAppliedInt", "CastLambdaAppliedControl"] {
        accepts(spec, "invariant inv {\n  1 == 1\n}");
    }
}

#[test]
fn measure_requires_int() {
    for (spec, place) in [
        ("FileMeasureNonInt", "FileMeasureNonInt.types:1:18:"),
        (
            "FileMeasureNonIntComment",
            "FileMeasureNonIntComment.tla:5:22:",
        ),
    ] {
        refuses(
            spec,
            &[place, "decreases measure of Count must be an integer"],
        );
    }
}

#[test]
fn measure_duplicates_are_errors() {
    for (spec, first, second) in [
        ("FileMeasureTwinFile", "types:1:1:", "types:2:1"),
        ("FileMeasureTwinComment", "tla:5:3:", "tla:6:3"),
    ] {
        refuses(
            spec,
            &[
                &format!("{spec}.{first}"),
                "two decreases measures",
                &format!("{spec}.{second}"),
            ],
        );
    }
}

#[test]
fn cast_instances_follow_the_annotation_rule() {
    refuses(
        "CastInst",
        &[
            "CastInstBase.tla:6:32:",
            "a @talia annotation in a module instanced with a name",
            "not supported for this INSTANCE",
        ],
    );
}

#[test]
fn signature_measure_comments_and_multiline_headers() {
    for spec in ["SigMeasure", "SigMeasureReverse"] {
        accepts(spec, "decreases hi - lo");
    }
    accepts("BlockSig", "a + b");
    if !tlc_available("signature_measure_comments_and_multiline_headers") {
        return;
    }
    for spec in ["SigMeasure", "SigMeasureReverse", "BlockSig"] {
        assert_equal(spec, &format!("{spec}.cfg"), &[("Inv", "holds", Some(4))]);
    }
}

#[test]
fn cast_placement_messages() {
    refuses(
        "CastCallBare",
        &[
            "CastCallBare.tla:7:8:",
            "a cast belongs to the next single value",
        ],
    );
    refuses(
        "InlineLineCast",
        &[
            "InlineLineCast.tla:7:8:",
            "a cast is written (* @talia: T *)",
        ],
    );
}
