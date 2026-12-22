use super::closure::{accepts, refuses};
use super::*;

fn equal(spec: &str, verdict: &str) {
    accepts(spec, "invariant inv");
    if tlc_available(spec) {
        let states = (verdict == "holds").then_some(1);
        assert_equal(spec, &format!("{spec}.cfg"), &[("Inv", verdict, states)]);
    }
}

#[test]
fn omitted_duplicate_binding_is_refused() {
    super::closure::refuses(
        "Round4N1",
        &[
            "Round4N1Mid.tla:4:1:",
            "the omitted substitution for a can mean the name a that the LOCAL INSTANCE Round4B brings into Round4N1Mid; the importer does not resolve a LOCAL name for an INSTANCE yet",
        ],
    );
}

#[test]
fn duplicate_binding_reverse_is_refused() {
    super::closure::refuses(
        "Round4N1Reverse",
        &[
            "Round4N1ReverseMid.tla:4:1:",
            "the omitted substitution for a can mean the name a that the LOCAL INSTANCE Round4E brings into Round4N1ReverseMid; the importer does not resolve a LOCAL name for an INSTANCE yet",
        ],
    );
}

#[test]
fn direct_local_variable_substitution_is_refused() {
    super::closure::refuses(
        "Round4N3Control",
        &[
            "Round4N3Control.tla:4:1:",
            "the omitted substitution for a means the LOCAL definition a of Round4N3Control; the importer does not resolve a LOCAL name for an INSTANCE yet",
        ],
    );
}

#[test]
fn unused_measure_dead_operator_branch_agrees() {
    for spec in [
        "Round4UnusedMeasure",
        "Round4UnusedMeasureFile",
        "Round4UnusedMeasureFalse",
    ] {
        equal(spec, "holds");
    }
}

#[test]
fn inherited_private_level_witness_agrees() {
    equal("Round4PrivateLevel", "holds");
}

#[test]
fn unrelated_enclosing_variable_agrees() {
    equal("Round4Frame", "holds");
}

#[test]
fn instance_argument_level_is_refused_with_the_error_of_tlc() {
    let place = format!("{}:4:1", fixture("Round4N2.tla").display());
    refuses(
        "Round4N2",
        &[&format!(
            "{place}: not valid TLA+ (a check of TLC's parser SANY rejects it): Level error in instantiating module 'Round4N2Lib':\n\
             The level of the expression or operator substituted for 'C' \n\
             must be at most 0."
        )],
    );
}

#[test]
fn missing_immediate_substitution_is_refused_with_the_error_of_tlc() {
    let place = format!("{}:2:1", fixture("Round4N3Mid.tla").display());
    refuses(
        "Round4N3",
        &[&format!(
            "{place}: not valid TLA+ (a check of TLC's parser SANY rejects it): Substitution missing for symbol a declared at \
             line 2, col 10 to line 2, col 10 of module Round4L \n\
             and instantiated in module Round4N3Mid."
        )],
    );
}

#[test]
fn unreached_nested_module_known_gap() {
    accepts("Round5Unreached", "invariant inv");
}

#[test]
fn unreached_instanced_nested_module_known_gap() {
    accepts("Round5UnreachedInstance", "invariant inv");
}

#[test]
fn unloaded_instances_keep_their_existing_boundary() {
    accepts("ModNest", "invariant inv");
    super::forms15::refused(
        "Round5Unreached",
        "Round5UnreachedReached.cfg",
        &super::forms15::place("Round5Unreached", "7:18"),
        "INSTANCE Hidden: a module inside a module",
    );
}
