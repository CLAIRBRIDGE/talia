use super::closure::{accepts, refuses};
use super::*;

#[test]
fn direct_local_omitted_substitution_is_refused() {
    for (spec, owner, name, place) in [
        ("Round3Loc", "Round3LocMid", "a", "4:1"),
        ("Round3LocNamed", "Round3LocNamedMid", "a", "4:1"),
        ("Round3LocOperator", "Round3LocOperatorMid", "Op", "5:1"),
        ("Round6LocalFunction", "Round6LocalFunctionMid", "a", "4:1"),
        ("Round6LocalConstant", "Round6LocalConstantMid", "a", "3:1"),
    ] {
        refuses(
            spec,
            &[
                &format!("{owner}.tla:{place}:"),
                &format!(
                    "the omitted substitution for {name} means the LOCAL definition {name} of {owner}; the importer does not resolve a LOCAL name for an INSTANCE yet"
                ),
            ],
        );
    }
}

#[test]
fn direct_local_explicit_and_unused_instances_agree() {
    for spec in ["Round6LocalExplicit", "Round6LocalUnused"] {
        accepts(spec, "invariant inv");
        if tlc_available(spec) {
            assert_equal(spec, &format!("{spec}.cfg"), &[("Inv", "holds", Some(1))]);
        }
    }
}

#[test]
fn local_instance_named_target_is_refused() {
    refuses(
        "Round6LocalNamedInstance",
        &[
            "Round6LocalNamedInstanceMid.tla:4:1:",
            "the omitted substitution for a can mean the name a that the LOCAL INSTANCE Round3LocExport brings into Round6LocalNamedInstanceMid; the importer does not resolve a LOCAL name for an INSTANCE yet",
        ],
    );
}

#[test]
fn local_instance_nonexporting_and_explicit_substitution_agree() {
    for spec in ["Round7LocalUnrelated", "Round7LocalExplicit"] {
        accepts(spec, "invariant inv");
        if tlc_available(spec) {
            assert_equal(spec, &format!("{spec}.cfg"), &[("Inv", "holds", Some(1))]);
        }
    }
}

#[test]
fn select_seq_lambda_cast_is_refused() {
    refuses(
        "CastSelectLambda",
        &[
            "CastSelectLambda.tla:6:36:",
            "a cast on an operator argument of SelectSeq cannot describe a value; cast the predicate result instead",
        ],
    );
    refuses(
        "CastSelectLambdaUnknown",
        &["CastSelectLambdaUnknown.tla:6:36:", "unknown type Missing"],
    );
}

#[test]
fn select_seq_lambda_result_cast_agrees() {
    for spec in ["CastSelectLambdaControl", "CastSelectLambdaResult"] {
        accepts(spec, "invariant inv");
        if tlc_available(spec) {
            assert_equal(spec, &format!("{spec}.cfg"), &[("Inv", "holds", Some(1))]);
        }
    }
}

#[test]
fn reached_measure_names_and_integer_type_are_checked() {
    for (spec, payload) in [
        ("Round6MeasureUnusedBool", "one value has two kinds"),
        ("Round6MeasureUnusedName", "Missing"),
    ] {
        let source = spec.strip_prefix("Round6").unwrap();
        refuses(
            spec,
            &[
                &format!("{source}.types:1:14:"),
                "the decreases measure of F must be an integer",
                payload,
            ],
        );
    }
}
