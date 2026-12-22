use super::*;
use crate::support;
use talia::{check, parser};

const FIXTURES: [(&str, &[(&str, bool)]); 4] = [
    (
        "cap_enabled",
        &[
            ("never1", true),
            ("not_enabled", true),
            ("twin_never1", false),
            ("twin_not_enabled", false),
        ],
    ),
    (
        "cap_choose",
        &[
            ("step_idle", true),
            ("action_idle", true),
            ("init_idle", true),
            ("twin_action_busy", false),
            ("twin_init_busy", false),
        ],
    ),
    (
        "cap_tuple",
        &[
            ("step_tuple", true),
            ("init_tuple", true),
            ("any_tuple", true),
            ("all_tuple", true),
            ("deep_tuple", true),
            ("filter_tuple", true),
            ("bool_tuple", true),
            ("off_disabled", true),
            ("case_one", true),
            ("twin_step", false),
            ("twin_all", false),
        ],
    ),
    ("cap_case", &[("is_busy", true), ("twin_is_idle", false)]),
];

const COMPREHENSIONS: [(&str, bool); 12] = [
    ("any_none", true),
    ("all_none", true),
    ("set_filter", true),
    ("list_filter", true),
    ("list_image", true),
    ("set_image", true),
    ("map_keys", true),
    ("constants", true),
    ("twin_any", false),
    ("twin_set_filter", false),
    ("twin_list_filter", false),
    ("twin_list_image", false),
];

const HELP: &str = "help: a capitalized name in a pattern matches a constructor; a binder name starts with a lower-case letter: write n";

fn assert_capitalized(arguments: &[&str], holds: &str) {
    for (file, expected) in FIXTURES {
        assert_results(file, arguments, holds, expected);
    }
    assert_results("cap_comprehension", arguments, holds, &COMPREHENSIONS);
    let output = check("cap_case_tuple", arguments);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        error.contains("non-exhaustive case; missing Busy"),
        "{error}"
    );
    let output = check("cap_unknown", arguments);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        error.contains("unknown constructor N in an `all` binder") && error.contains(HELP),
        "{error}"
    );
}

#[test]
fn native_reads_a_capitalized_binder_as_a_constructor_match() {
    assert_capitalized(&["--engine", "native", "--workers", "2"], "Holds");
}

#[test]
fn z3_reads_a_capitalized_binder_as_a_constructor_match() {
    let test = "z3_reads_a_capitalized_binder_as_a_constructor_match";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_capitalized(&["--engine", "symbolic", "--length", "2"], "BoundedHolds");
}

fn checked(source: &str) -> Result<(), String> {
    check::check(parser::parse("model.tal", source).unwrap())
        .map(|_| ())
        .map_err(|error| error.to_string())
}

fn model(body: &str, binder: &str) -> String {
    let body = body.replace('@', binder);
    let init = if body.contains("init {") {
        ""
    } else {
        "init { x = 0 }\n"
    };
    let step = if body.contains("step {") {
        ""
    } else {
        "step { next {} }\n"
    };
    format!("type Mode {{\n  Idle\n  Busy\n}}\nstate x: Int\n{init}{step}{body}\nspec main {{}}\n")
}

#[test]
fn a_capitalized_binder_that_is_not_a_constructor_is_rejected_in_every_place() {
    let places = [
        (
            "step { choose @ in {1, 2} { next { x' = @ } } }",
            "a `choose` binder",
        ),
        (
            "action a { choose @ in {1, 2} { next { x' = @ } } }\nstep { choose {\n a\n next {}\n } }",
            "a `choose` binder",
        ),
        ("init { choose @ in {1, 2} { x = @ } }", "a `choose` binder"),
        (
            "invariant p { all @ in {1, 2} { @ > 0 } }",
            "an `all` binder",
        ),
        (
            "invariant p { any @ in {1, 2} { @ > 0 } }",
            "an `any` binder",
        ),
        (
            "invariant p { {@ in {1, 2} | @ > 0} == {1, 2} }",
            "a set filter",
        ),
        (
            "invariant p { {@ + 1 for @ in {1, 2}} == {2, 3} }",
            "a set image",
        ),
        (
            "invariant p { [@ in [1, 2] | @ > 0] == [1, 2] }",
            "a list filter",
        ),
        (
            "invariant p { [@ + 1 for @ in [1, 2]] == [2, 3] }",
            "a list image",
        ),
        (
            "invariant p { {@ in {1, 2} |-> @} == {1: 1, 2: 2} }",
            "a map comprehension",
        ),
        (
            "invariant p { all (@, j) in {(1, 2)} { @ < j } }",
            "an `all` binder",
        ),
        (
            "step { choose (j, (@, k)) in {(1, (2, 3))} { next { x' = @ } } }",
            "a `choose` binder",
        ),
        (
            "invariant p { case (1, 2) { (@, j) -> @ < j } }",
            "a case arm",
        ),
        ("const c = all @ in {1} { @ > 0 }", "an `all` binder"),
    ];
    let mut wrong = Vec::new();
    for (body, place) in places {
        let expected = format!("unknown constructor N in {place}\n{HELP}");
        match checked(&model(body, "N")) {
            Err(error) if error.contains(&expected) => {}
            other => wrong.push(format!("{body}: {other:?}")),
        }
        if let Err(error) = checked(&model(body, "n")) {
            wrong.push(format!("twin {body}: {error}"));
        }
    }
    let case = "invariant p { case Idle { Idle -> True\n @ -> False } }";
    match checked(&model(case, "N")) {
        Err(error) if error.contains(&format!("unknown case constructor N\n{HELP}")) => {}
        other => wrong.push(format!("{case}: {other:?}")),
    }
    if let Err(error) = checked(&model(case, "Busy")) {
        wrong.push(format!("twin {case}: {error}"));
    }
    let fields =
        "type Slot {\n  Used(k: Int)\n  Spare\n}\ninvariant p { all @ in {Spare} { True } }";
    match checked(&model(fields, "Used")) {
        Err(error)
            if error.contains(
                "constructor Used has fields; list every field or end the pattern with `..`",
            ) => {}
        other => wrong.push(format!("{fields}: {other:?}")),
    }
    if let Err(error) = checked(&model(fields, "Spare")) {
        wrong.push(format!("twin {fields}: {error}"));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

mod tool_tlc {
    use super::*;

    #[test]
    fn tlc_reads_a_capitalized_binder_as_a_constructor_match() {
        let test = "tlc_reads_a_capitalized_binder_as_a_constructor_match";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        assert_capitalized(&["--engine", "tlc", "--workers", "2"], "Holds");
    }
}
