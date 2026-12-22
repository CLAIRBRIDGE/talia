use super::*;

const WRAPPED: &str = include_str!("../../../tests/fixtures/formatter/wrapped-positions.before");
const INSTANCE: &str =
    include_str!("../../../tests/fixtures/formatter/instance-comprehension.before");

fn lowered(source: &str) -> String {
    lowered_meaning("wrapped.tal", source, &mut Parses::default()).unwrap()
}

fn instance_keys(source: &str) -> Vec<String> {
    instance_expression_meaning("instance.tal", source, &mut Parses::default()).unwrap()
}

#[test]
fn a_wrapped_line_that_moves_later_definitions_keeps_the_lowered_meaning() {
    let formatted = format_checked("wrapped.tal", WRAPPED).unwrap();
    assert!(formatted.contains("(a && b) || c"), "{formatted}");
    assert_eq!(formatted.lines().count(), WRAPPED.lines().count() + 1);
    assert_eq!(lowered(&formatted), lowered(WRAPPED));
    assert_eq!(
        format_checked("wrapped.tal", &formatted).unwrap(),
        formatted
    );
}

#[test]
fn the_lowered_meaning_still_sees_each_change_of_meaning_next_to_a_moved_position() {
    let formatted = format_checked("wrapped.tal", WRAPPED).unwrap();
    for (from, to) in [
        ("second in 0..3", "second in 0..4"),
        ("first != second", "first == second"),
        ("(a && b) || c", "a && (b || c)"),
        ("count >= 0", "count >= 1"),
    ] {
        assert!(formatted.contains(from), "{from}");
        let changed = formatted.replacen(from, to, 1);
        assert_ne!(lowered(&changed), lowered(WRAPPED), "{from} -> {to}");
    }
}

#[test]
fn only_a_whole_source_position_is_removed_from_the_lowered_text() {
    let text = "\\* m.tal:3:1\nA == \"Talia m.tal:12:5: x\"\nB == \"first write at m.tal:4:7\"\nC == \"m.tal:x m.tal:9 m.tal:9:\"\n";
    assert_eq!(
        without_positions(text, "m.tal"),
        "\\* <source>\nA == \"Talia <source>: x\"\nB == \"first write at <source>\"\nC == \"m.tal:x m.tal:9 m.tal:9:\"\n"
    );
}

#[test]
fn an_instance_comprehension_in_another_layout_keeps_its_key() {
    let formatted = format_checked("instance.tal", INSTANCE).unwrap();
    assert!(formatted.contains("\n  votes = {ballot for"), "{formatted}");
    assert!(formatted.contains("True) || False}"), "{formatted}");
    assert_eq!(instance_keys(&formatted), instance_keys(INSTANCE));
    assert_eq!(
        format_checked("instance.tal", &formatted).unwrap(),
        formatted
    );
    let grouped = INSTANCE.replace("m == m && True || False", "((m == m) && True) || (False)");
    assert_eq!(instance_keys(&grouped), instance_keys(INSTANCE));
}

#[test]
fn an_instance_key_still_sees_each_change_of_meaning() {
    for (from, to) in [
        ("sender == 1", "sender == 2"),
        (
            "acceptor: sender, ballot: ballot",
            "acceptor: ballot, ballot: sender",
        ),
        ("{ballot for", "{sender for"),
        ("in messages |", "in other |"),
        ("m == m && True || False", "m == m && (True || False)"),
    ] {
        assert!(INSTANCE.contains(from), "{from}");
        let changed = INSTANCE.replacen(from, to, 1).replace("\n      ", "\n  ");
        assert_ne!(
            instance_keys(&changed),
            instance_keys(INSTANCE),
            "{from} -> {to}"
        );
    }
}
