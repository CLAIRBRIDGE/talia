use super::closure::{accepts, accepts_all, refuses, refuses_cast};
use super::*;

fn import_cfg(spec: &str, cfg: &str, refusal: Option<&str>) -> String {
    let out = new_folder(&format!("{spec}-{cfg}"));
    let output = talia(&[
        "import",
        fixture(&format!("{spec}.tla")).to_str().unwrap(),
        "--cfg",
        fixture(cfg).to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    if let Some(reason) = refusal {
        assert_eq!(output.status.code(), Some(2), "{stderr}");
        assert!(stderr.contains(reason), "{stderr}");
        assert!(!stderr.contains("internal error"), "{stderr}");
        assert!(!out.exists(), "{}", out.display());
        return stderr.into_owned();
    }
    assert!(output.status.success(), "{stderr}");
    let text = std::fs::read_to_string(out.join(format!("{spec}.tal"))).unwrap();
    std::fs::remove_dir_all(out).unwrap();
    text
}

fn holds(spec: &str, states: u64) {
    if tlc_available(spec) {
        assert_equal(
            spec,
            &format!("{spec}.cfg"),
            &[
                ("Inv", "holds", Some(states)),
                ("deadlock", "holds", Some(states)),
            ],
        );
    }
}

#[test]
fn imports_without_casts_keep_their_text() {
    let text = import_cfg("CastNoCastText", "CastNoCastText.cfg", None);
    assert!(
        text.lines()
            .any(|line| line == "  (x == 0 || x == 1) || x == 2"),
        "{text}"
    );
    holds("CastNoCastText", 1);
}

#[test]
fn cast_multiline_block_signature() {
    accepts("CastBlockAfter", "a + b");
    for spec in ["CastBlockFunctionAfter", "CastBlockFunctionAfterControl"] {
        accepts(spec, "state x: Bool");
        holds(spec, 2);
    }
    if tlc_available("cast_multiline_block_signature") {
        assert_equal(
            "CastBlockAfter",
            "CastBlockAfter.cfg",
            &[("Inv", "holds", Some(4))],
        );
    }
}

#[test]
fn cast_inputs_require_complete_independent_types() {
    let reason = "the value's type is not known independently of its cast";
    refuses("CastEmptyInput", &["CastEmptyInput.tla:5:19:", reason]);
    for cfg in ["CastEmptyOrder.cfg", "CastEmptyOrderReverse.cfg"] {
        let error = import_cfg("CastEmptyOrder", cfg, Some(reason));
        assert!(
            error.contains("CastEmptyOrder.tla:5:20:")
                || error.contains("CastEmptyOrder.tla:6:20:"),
            "{error}"
        );
    }
    accepts_all("CastEmptyDeclared", &["state s: Set(Int)", "s == {}"]);
    accepts("CastEmptyOrderDeclared", "state s: Set(Int)");
    let reversed = import_cfg(
        "CastEmptyOrderDeclared",
        "CastEmptyOrderDeclaredReverse.cfg",
        None,
    );
    assert!(reversed.contains("state s: Set(Int)"), "{reversed}");
    holds("CastEmptyDeclared", 1);
    if tlc_available("cast_inputs_require_complete_independent_types") {
        for (cfg, first, second) in [
            ("CastEmptyOrderDeclared.cfg", "InvA", "InvB"),
            ("CastEmptyOrderDeclaredReverse.cfg", "InvB", "InvA"),
        ] {
            assert_equal(
                "CastEmptyOrderDeclared",
                cfg,
                &[
                    (first, "holds", Some(1)),
                    (second, "holds", Some(1)),
                    ("deadlock", "holds", Some(1)),
                ],
            );
        }
    }
}

#[test]
fn cast_ignored_targets_are_refused() {
    for (spec, place) in [("CastUnchanged", "7:30"), ("CastSubscript", "4:29")] {
        refuses(
            spec,
            &[&format!("{spec}.tla:{place}:"), "a cast has no effect here"],
        );
    }
    for spec in ["CastUnchangedControl", "CastSubscriptControl"] {
        accepts(spec, "state x: Int");
        holds(spec, 1);
    }
}

#[test]
fn cast_targets_follow_parameters_aliases_and_fairness() {
    for (spec, place, states) in [
        ("CastParameterTarget", "3:22", 1),
        ("CastParameterActionTarget", "3:22", 1),
        ("CastAliasTarget", "5:20", 2),
        ("CastFairTarget", "4:24", 2),
        ("CastStrongFairTarget", "4:24", 2),
    ] {
        refuses(
            spec,
            &[
                &format!("{spec}.tla:{place}:"),
                "a cast cannot convert the assignment target",
                "annotate the VARIABLE declaration",
            ],
        );
        let control = format!("{spec}Control");
        accepts(&control, "state x: Int");
        holds(&control, states);
    }
}

#[test]
fn cast_action_reads_and_later_init_reads() {
    accepts_all(
        "CastActionRead",
        &["state x: Int", "require x == 0", "x' = 1"],
    );
    if tlc_available("cast_action_reads_and_later_init_reads") {
        assert_equal(
            "CastActionRead",
            "CastActionRead.cfg",
            &[("Inv", "holds", Some(2))],
        );
    }
    refuses(
        "CastInitLetTarget",
        &[
            "CastInitLetTarget.tla:3:34:",
            "a cast in an Init LET requires assignment-target analysis",
        ],
    );
    for (spec, states) in [
        ("CastInitRead", 1),
        ("CastInitBranchRead", 2),
        ("CastInitLetTargetControl", 1),
    ] {
        accepts(spec, "state x: Int");
        holds(spec, states);
    }
}

#[test]
fn cast_higher_order_templates_check_expansions() {
    accepts("CastHigherOrder", "state x: Int");
    refuses(
        "CastHigherUnused",
        &[
            "CastHigherUnused.tla:4:29:",
            "a cast in an operator with an operator parameter is checked where the operator is used; this operator is not used",
        ],
    );
    refuses_cast(
        "CastHigherWrong",
        "4:29",
        "5:13",
        "Bool",
        &["one value has two kinds"],
    );
    holds("CastHigherOrder", 1);
}

#[test]
fn cast_discarded_lambda_names_its_unknown_input() {
    refuses(
        "CastDiscardLambda",
        &[
            "CastDiscardLambda.tla:7:37:",
            "the value's type is not known independently of its cast",
        ],
    );
    accepts("CastDiscardLambdaControl", "invariant inv {\n  1 == 1\n}");
    holds("CastDiscardLambdaControl", 1);
}

#[test]
fn cast_declarations_describe_input_values() {
    for spec in ["CastDeclaredInput", "CastUndeclaredInput"] {
        accepts_all(spec, &["const one: Int = 1", "Some(one)"]);
        holds(spec, 2);
    }
}

#[test]
fn cast_nested_instance_substitutions_are_refused() {
    refuses(
        "CastNestedInstance",
        &[
            "CastNestedMiddle.tla:3:51:",
            "a @talia annotation in a module instanced with a name",
            "not supported for this INSTANCE",
        ],
    );
    accepts("CastNestedInstanceControl", "state x: Bool");
    holds("CastNestedInstanceControl", 1);
}

#[test]
fn cast_discarded_arguments_are_only_type_checked() {
    for spec in ["CastDiscardStop", "CastDiscardStopControl"] {
        accepts(spec, "state x: Bool");
        holds(spec, 2);
    }
}

#[test]
fn cast_unused_sibling_templates_keep_their_cast_check() {
    refuses_cast(
        "CastUnusedSibling",
        "5:31",
        "6:20",
        "Bool",
        &["one value has two kinds"],
    );
    accepts("CastUnusedSiblingControl", "state x: Int");
    holds("CastUnusedSiblingControl", 1);
}
