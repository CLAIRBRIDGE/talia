use super::closure::{accepts, refuses};
use super::*;

fn agrees(spec: &str) {
    accepts(spec, "invariant inv");
    if tlc_available(spec) {
        assert_equal(spec, &format!("{spec}.cfg"), &[("Inv", "holds", Some(1))]);
    }
}

#[test]
fn inherited_instance_with_enabled_agrees() {
    agrees("Round10With");
}

#[test]
fn inherited_named_instance_with_enabled_agrees() {
    agrees("Round10Named");
}

#[test]
fn lifted_instance_with_enabled_keeps_the_main_line_refusal() {
    refuses(
        "Round10Let",
        &[
            "Round10LetE.tla:3:1:",
            "an action path that does not set a'",
        ],
    );
}

#[test]
fn local_instance_with_enabled_agrees() {
    agrees("Round10Local");
}

#[test]
fn inherited_with_substituted_source_variable_is_refused() {
    refuses(
        "Round10WithRenamed",
        &[
            "Round10WithE.tla:4:33:",
            "ENABLED inside the instanced module Round10WithE, whose variables x are substituted",
        ],
    );
}

#[test]
fn user_select_seq_value_cast_agrees() {
    for spec in [
        "Round10Select",
        "Round10SelectName",
        "Round10SelectLocal",
        "Round10SelectCfg",
    ] {
        agrees(spec);
    }
}

#[test]
fn unused_measure_respects_known_global_types() {
    for spec in [
        "Round10BoolAnnotated",
        "Round10BoolInferred",
        "Round10BoolConst",
        "Round10BoolDef",
        "Round10BoolHelper",
        "Round10BoolDeclaredHelper",
        "Round10EnumGlobal",
    ] {
        refuses(
            spec,
            &[
                &format!("{spec}.types:1:14:"),
                "the decreases measure of F must be an integer",
            ],
        );
    }
}

#[test]
fn unused_measure_known_integer_global_agrees() {
    agrees("Round10IntGlobal");
}

#[test]
fn unused_constant_model_measure_respects_known_global_types() {
    refuses(
        "Round10BoolConstantOnly",
        &[
            "Round10BoolConstantOnly.types:1:14:",
            "the decreases measure of F must be an integer",
        ],
    );
}

#[test]
fn resolved_measure_builtin_names_keep_user_meaning() {
    for name in ["Len", "Cardinality", "Head", "Tail", "Append", "SubSeq"] {
        agrees(&format!("Round10User{name}"));
    }
}

#[test]
fn named_assume_local_omission_is_refused() {
    refuses(
        "Round10Assume",
        &[
            "Round10AssumeMid.tla:3:1:",
            "the omitted substitution for a means the LOCAL definition a of Round10AssumeMid; the importer does not resolve a LOCAL name for an INSTANCE yet",
        ],
    );
}

#[test]
fn unused_self_measure_does_not_infer_body() {
    agrees("Round10SelfMeasure");
}
