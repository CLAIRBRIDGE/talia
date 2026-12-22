use super::*;
use crate::support;

const TLC_MODELS: &[&str] = &[
    "tests/fixtures/instances/indexed_module_types.tal",
    "tests/fixtures/emitter-facts/strict-args/derived_name.tal",
    "tests/fixtures/emitter-facts/range-force/absent_key_argument.tal",
    "tests/fixtures/repeated-work/type-ok.tal",
    "tests/fixtures/repeated-work/quantifier-let.tal",
    "tests/self/substitution/enabled_in_argument.tal",
    "tests/self/substitution/enabled_twice_in_argument.tal",
    "tests/fixtures/contracts/false_assumption_jobs.tal",
    "tests/fixtures/modules/instance_assume/maps/fails.tal",
    "tests/fixtures/modules/instance_assume/indexed/fails.tal",
    "tests/fixtures/tlc-text/invariant_division.tal",
    "tests/fixtures/tlc-text/back`tick/invariant_division.tal",
    "tests/fixtures/modules/instance_assume/indexed_enum/fails.tal",
];

#[test]
fn an_emitter_switch_changes_no_result_on_tlc() {
    let test = "an_emitter_switch_changes_no_result_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    let arguments = [
        "--engine",
        "tlc",
        "--workers",
        "1",
        "--memory-limit",
        "4000",
    ];
    let wrong = differences(TLC_MODELS, EMITTER, &arguments, true);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
