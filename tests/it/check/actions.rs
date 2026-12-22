use crate::support;
use support::*;

fn shared_value(source: &str, value: &str) -> String {
    source
        .split_once(&format!(" == {value}"))
        .and_then(|(prefix, _)| prefix.split_whitespace().last())
        .filter(|name| name.starts_with("local_generated_"))
        .unwrap_or(value)
        .to_string()
}

#[test]
fn omitted_variables_are_preserved_and_swap_reads_incoming_values() {
    let source = build_fixture("valid/partial-update").source;
    assert!(source.contains("UNCHANGED v_observed"));
    assert!(source.contains("v_published' = TRUE"));
    assert!(
        build_fixture("valid/swap")
            .source
            .contains("(v_x' = v_y) /\\ (v_y' = v_x)")
    );
}

#[test]
fn actions_need_one_transition_per_path() {
    for (name, message) in [
        ("missing-next", "needs a transition"),
        ("sequential-next", "multiple transitions"),
        ("unguarded-choice", "needs action { ... }"),
    ] {
        reject_fixture(name, message);
    }
}

#[test]
fn nested_guards_constrain_choices_without_a_program_counter() {
    let source = build_fixture("valid/guarded-choice")
        .source
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    assert!(source.contains("IF (v_count < 2) THEN"));
    assert!(source.contains("IF (v_count > 0) THEN"));
    assert!(source.contains(" \\/ "));
    assert!(!source.contains("pc"));
}

#[test]
fn update_fragments_expand_with_guards_choices_and_incoming_reads() {
    let source = compile(parse_file("tests/fixtures/contracts/fragment_updates.tal"))
        .unwrap()
        .source
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    assert!(source.contains("action_pair == ((v_x' = (~v_x)) /\\ (v_y' = v_x) /\\ (v_z' = v_y))"));
    assert!(source.contains("\\E local_generated_"));
    assert!(source.contains("IF v_x THEN"));
    let negated = shared_value(&source, "(~v_x)");
    assert!(source.contains(&format!("IF {negated} THEN")));
    assert!(!source.contains("update_set_pair"));
    assert!(!source.contains("update_nested"));
}

#[test]
fn update_fragment_diagnostics_cover_every_forbidden_position() {
    for (name, message) in [
        ("fragment-unknown", "unknown update"),
        ("fragment-wrong-arity", "wrong argument count"),
        ("fragment-in-step", "cannot be used in step"),
        (
            "fragment-in-branch",
            "cannot be used as an action reference",
        ),
        (
            "fragment-action-reference",
            "cannot be used as an action reference",
        ),
        ("fragment-outside-next", "may be called only inside next"),
        ("fragment-in-fair", "cannot be used in a fair clause"),
        ("fragment-recursion", "recursive updates"),
        ("fragment-overlap", "overlapping updates"),
        ("fragment-overlap-two", "overlapping updates"),
    ] {
        reject_fixture(name, message);
    }
}

#[test]
fn honest_action_syntax_lowers_to_existing_shapes() {
    let source = build_fixture("valid/honest-actions")
        .source
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    assert!(
        source.contains(
            "IF (v_count < 2) THEN (v_count + 1) ELSE (IF (v_count > 0) THEN (v_count - 1) ELSE 0)"
        ),
        "{source}"
    );
    let decremented = shared_value(&source, "(v_count - 1)");
    let below = shared_value(&source, "(v_count < 1)");
    let above = shared_value(&source, "(v_count > 1)");
    let not_below = shared_value(&source, &format!("(~{below})"));
    let not_above = shared_value(&source, &format!("(~{above})"));
    let incremented = shared_value(&source, "(v_count + 1)");
    assert!(
        source.contains(&format!("IF ({decremented} = 0) THEN TRUE ELSE v_phase")),
        "{source}"
    );
    assert!(
        source.contains(&format!("IF ({not_below} /\\ {above}) THEN")),
        "{source}"
    );
    assert!(
        source.contains(&format!("IF ({not_below} /\\ {not_above}) THEN")),
        "{source}"
    );
    assert!(
        source.contains(&format!("v_phase' = ({incremented} = 1)")),
        "{source}"
    );
}

#[test]
fn primed_read_cycles_and_nested_next_have_targeted_errors() {
    reject_fixture("primed-cycle", "primed state values form a cycle");
    for (name, message) in [
        (
            "nested-next",
            "next cannot contain another next; write the updates directly",
        ),
        (
            "update-needs-next",
            "next is required when an update has require or when",
        ),
    ] {
        let path = format!("tests/compiler/fixtures/invalid/{name}.tal");
        let source = std::fs::read_to_string(&path).unwrap();
        let error = talia::parser::parse(&path, &source).expect_err(name);
        assert!(error.message.contains(message), "{name}: {error}");
    }
}
