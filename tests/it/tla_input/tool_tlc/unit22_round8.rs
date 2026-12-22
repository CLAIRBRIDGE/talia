use super::closure::{accepts, refuses};
use super::*;

fn agrees(spec: &str) {
    accepts(spec, "invariant inv");
    if tlc_available(spec) {
        assert_equal(spec, &format!("{spec}.cfg"), &[("Inv", "holds", Some(1))]);
    }
}

#[test]
fn local_instance_parameters_are_not_exports_agree() {
    agrees("Round8G1");
}

#[test]
fn local_instance_statement_orders_agree() {
    for spec in ["Round8G2After", "Round8G2Before"] {
        agrees(spec);
    }
}

#[test]
fn public_instance_exports_are_refused() {
    refuses(
        "Round8G3",
        &[
            "Round8G3Mid.tla:3:1:",
            "the omitted substitution for a can mean the name a that the LOCAL INSTANCE Round8G3X brings into Round8G3Mid; the importer does not resolve a LOCAL name for an INSTANCE yet",
        ],
    );
}

#[test]
fn inherited_enabled_uses_written_frame_agrees() {
    for spec in ["Round8G4", "Round8G4Diamond"] {
        agrees(spec);
    }
}

#[test]
fn expanded_select_seq_lambda_cast_is_refused() {
    refuses(
        "Round8G5Expanded",
        &[
            "Round8G5Expanded.tla:5:40:",
            "a cast on an operator argument of SelectSeq cannot describe a value; cast the predicate result instead",
        ],
    );
}

#[test]
fn measure_select_seq_lambda_cast_is_refused() {
    refuses(
        "Round8G5Measure",
        &["Round8G5Measure.types:1:54:", "unknown type Missing"],
    );
    refuses(
        "Round8G5MeasureKind",
        &[
            "Round8G5MeasureKind.types:1:54:",
            "a cast on an operator argument of SelectSeq cannot describe a value; cast the predicate result instead",
        ],
    );
}

#[test]
fn target_function_local_omission_is_refused() {
    refuses(
        "Round8G6Function",
        &[
            "Round8G6FunctionMid.tla:4:1:",
            "the omitted substitution for a means the LOCAL definition a of Round8G6FunctionMid; the importer does not resolve a LOCAL name for an INSTANCE yet",
        ],
    );
}

#[test]
fn lifted_let_local_omission_is_refused() {
    refuses(
        "Round8G6Let",
        &[
            "Round8G6Let.tla:4:10:",
            "the omitted substitution for a means the LOCAL definition a of Round8G6Let; the importer does not resolve a LOCAL name for an INSTANCE yet",
        ],
    );
}
