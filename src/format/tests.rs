use super::{LINE_WIDTH, expanded_width, format_source};

#[test]
fn aligns_and_is_idempotent() {
    let before = "init {\n  published|->False\n  phase |-> Publish\n}\nnext {\n  published[id]=True\n  phase[id] = Observe\n}\n";
    let expected = "init {\n  published |-> False\n  phase     |-> Publish\n}\nnext {\n  published[id] = True\n  phase[id]     = Observe\n}\n";
    let formatted = format_source(before).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), formatted);
}

#[test]
fn preserves_new_syntax() {
    let source = "env action deliver { next {} }\n@allow Deadlock\n@expect Holds for progress\nspec fair_main { fair(deliver) && strong_fair(deliver) }\nconst selected = set.filter(items, fn(item) { item == wanted })\n";
    assert_eq!(format_source(source).unwrap(), source);
}

#[test]
fn formats_records_lists_and_init_choice_idempotently() {
    let before = "type Reply {\n  Reply(process: Int, code: Code)\n}\nconst replies = list.of(Reply(process: 1, code: Ok))\ninit {\n  choose item in items {\n    selected=item\n  }\n  seen=set.empty()\n}\n";
    let once = format_source(before).unwrap();
    assert!(once.contains("selected = item"));
    assert!(once.contains("seen = set.empty()"));
    assert_eq!(format_source(&once).unwrap(), once);
}

#[test]
fn preserves_constructor_punning() {
    let source = "const one = Accepted(acceptor, ballot, value)\nconst two = Accepted(value, acceptor: acceptor, ballot)\nconst three = Snapshot(..old, ballot)\n";
    let expected = "const one   = Accepted(acceptor, ballot, value)\nconst two   = Accepted(value, acceptor: acceptor, ballot)\nconst three = Snapshot(..old, ballot)\n";
    let formatted = format_source(source).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), formatted);
}

#[test]
fn formats_quantifier_blocks_like_case_arm_blocks_idempotently() {
    let before = "const quantified = all item in items {\n  let one=1\n  let longer =2\n  item + one == longer\n}\nconst selected = case enabled {\n  True -> {\n    let one=1\n    let longer =2\n    one == longer\n  }\n  False -> False\n}\n";
    let expected = "const quantified = all item in items {\n  let one    = 1\n  let longer = 2\n  item + one == longer\n}\nconst selected = case enabled {\n  True -> {\n    let one    = 1\n    let longer = 2\n    one == longer\n  }\n  False -> False\n}\n";
    let formatted = format_source(before).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), formatted);
}

#[test]
fn wraps_long_binder_lists_one_binder_per_aligned_line() {
    let source = "const result = all Accepted(ballot: left_ballot, value: left_value, ..), Accepted(ballot: right_ballot, value: right_value, ..) in messages { left_ballot == right_ballot }\n";
    let expected = "const result = all Accepted(ballot: left_ballot, value: left_value, ..),\n                   Accepted(ballot: right_ballot, value: right_value, ..) in messages { left_ballot == right_ballot }\n";
    let formatted = format_source(source).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), formatted);
}

#[test]
fn keeps_short_tuples_inline_and_wraps_long_tuples_one_element_per_line() {
    let source = "const short = (1, True)\nconst long = (first_really_long_tuple_element_name, second_really_long_tuple_element_name, third_really_long_tuple_element_name)\n";
    let expected = "const short = (1, True)\nconst long  = (\n                first_really_long_tuple_element_name,\n                second_really_long_tuple_element_name,\n                third_really_long_tuple_element_name\n              )\n";
    let formatted = format_source(source).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), formatted);
}

#[test]
fn keeps_long_single_line_blocks_inline() {
    let source = "const selected = set.filter(really_long_collection_name_that_keeps_this_line_over_the_width_limit, fn(item) { item == really_long_expected_value_name })\n";
    assert!(expanded_width(source.trim_end()) > LINE_WIDTH);
    assert_eq!(format_source(source).unwrap(), source);
}
