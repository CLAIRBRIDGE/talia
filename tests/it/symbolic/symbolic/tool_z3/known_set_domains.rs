use super::*;

#[test]
fn known_set_domains_preserve_verdicts_and_errors() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "known_set_domains_preserve_verdicts_and_errors",
    ) {
        return;
    }
    let fixture = "tests/fixtures/symbolic/known-set-domains.tal";
    let (report, questions) = check_with_smt(fixture, "known-sets");
    let jobs = report["jobs"].as_array().unwrap();
    let job = |property: &str| {
        jobs.iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("missing {property}: {report}"))
    };

    let holds = [
        "folded_holds",
        "folded_empty",
        "to_set_holds",
        "rotations_hold",
        "permutations_hold",
        "keys_hold",
        "bounded_holds",
        "unknown_holds",
        "thirty_two_members",
        "thirty_three_members",
    ];
    for property in holds {
        assert_eq!(job(property)["actual"], "BoundedHolds", "{report}");
    }
    for property in [
        "folded_fails",
        "to_set_fails",
        "rotations_fail",
        "permutations_fail",
        "keys_fail",
        "bounded_fails",
    ] {
        let job = job(property);
        assert_eq!(job["actual"], "Counterexample", "{job}");
        assert_eq!(job["replay"]["checked"], true, "{job}");
        assert_eq!(job["replay"]["steps"], 1, "{job}");
    }
    for (property, location, detail) in [
        ("folded_error", "32:54", "folded member"),
        ("to_set_error", "41:43", "list member"),
        ("rotations_error", "48:48", "rotation member"),
        ("permutations_error", "57:65", "permutation member"),
        ("keys_error", "63:54", "map key"),
        ("bounded_error", "69:32", "bounded member"),
    ] {
        let job = job(property);
        assert_eq!(job["actual"], "ToolError", "{job}");
        let error = job["error"].as_str().unwrap();
        assert!(
            error.ends_with(&format!(
                "{fixture}:{location}: reached unreachable: {detail}"
            )),
            "{property}: {error}"
        );
    }
    for job in jobs {
        let property = job["property"].as_str().unwrap();
        if property == "<structural>" {
            continue;
        }
        let text = &questions[&format!("pair__{property}.smt2")];
        let quantified = text.contains("(forall ((quant_") || text.contains("(exists ((quant_");
        assert_eq!(quantified, property == "unknown_holds", "{property}");
    }
}

#[test]
fn quantifier_budget_counts_the_whole_nest() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "quantifier_budget_counts_the_whole_nest",
    ) {
        return;
    }
    let fixture = "tests/fixtures/symbolic/quantifier-budget.tal";
    let (report, questions) = check_with_smt(fixture, "quantifier-budget");
    for job in report["jobs"].as_array().unwrap() {
        let property = job["property"].as_str().unwrap();
        if matches!(property, "<structural>" | "member_error") {
            assert_eq!(job["actual"], "ToolError", "{job}");
            assert!(
                job["error"].as_str().unwrap().ends_with(&format!(
                    "{fixture}:18:31: reached unreachable: budget member"
                )),
                "{job}"
            );
        } else {
            assert_eq!(job["actual"], "BoundedHolds", "{job}");
        }
        if property == "<structural>" {
            continue;
        }
        let text = &questions[&format!("main__{property}.smt2")];
        let universals = text.matches("(forall ((quant_").count();
        let existentials = text.matches("(exists ((quant_").count();
        match property {
            "members_10001" => assert_eq!(universals, 2),
            "nested_over_budget" => assert_eq!(universals, 4),
            "small_outer_over_budget" => assert_eq!(universals, 40),
            _ => assert_eq!(universals + existentials, 0, "{property}"),
        }
    }
}

#[test]
fn expanded_quantifier_errors_require_activity_and_membership() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "expanded_quantifier_errors_require_activity_and_membership",
    ) {
        return;
    }
    let fixture = "tests/fixtures/symbolic/member-error-activity.tal";
    let (report, questions) = check_with_smt(fixture, "member-error-activity");
    for (scenario, expected) in [
        ("inactive", "BoundedHolds"),
        ("absent", "BoundedHolds"),
        ("present", "ToolError"),
    ] {
        let job = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["scenario"] == scenario && job["property"] == "guarded_members")
            .unwrap_or_else(|| panic!("missing {scenario}: {report}"));
        assert_eq!(job["actual"], expected, "{job}");
        if scenario == "present" {
            assert!(
                job["error"]
                    .as_str()
                    .unwrap()
                    .ends_with(&format!("{fixture}:14:45: reached unreachable: member two")),
                "{job}"
            );
        }
        let text = &questions[&format!("{scenario}__guarded_members.smt2")];
        assert!(!text.contains("((quant_"), "{scenario}");
    }
}

#[test]
fn expanded_permutations_use_distinct_member_values() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "expanded_permutations_use_distinct_member_values",
    ) {
        return;
    }
    let (report, questions) = check_with_smt(
        "tests/fixtures/symbolic/permutation-member-alias.tal",
        "permutation-member-alias",
    );
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "distinct_members")
        .unwrap_or_else(|| panic!("missing distinct_members: {report}"));
    assert_eq!(job["actual"], "BoundedHolds", "{job}");
    assert!(!questions["main__distinct_members.smt2"].contains("((quant_"));
}

#[test]
fn guarded_domain_under_a_quantified_binder_keeps_the_refusal() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "guarded_domain_under_a_quantified_binder_keeps_the_refusal",
    ) {
        return;
    }
    let fixture = "tests/fixtures/symbolic/guarded-domain-under-binder.tal";
    let (report, _) = check_with_smt(fixture, "guarded-domain-under-binder");
    let job = |property: &str| {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("missing {property}: {report}"))
            .clone()
    };
    let under = job("image_under_binder");
    assert_eq!(under["actual"], "ToolError", "{under}");
    assert!(
        under["error"].as_str().unwrap().ends_with(&format!(
            "{fixture}:12:19: not supported on --engine symbolic yet: set image over a non-enumerable domain"
        )),
        "{under}"
    );
    assert_eq!(job("image_at_top")["actual"], "BoundedHolds", "{report}");
}

#[test]
fn choice_guard_over_a_guarded_list_set_keeps_the_old_refusal() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "choice_guard_over_a_guarded_list_set_keeps_the_old_refusal",
    ) {
        return;
    }
    let fixture = "tests/fixtures/symbolic/choice-guard-list.tal";
    let (report, _) = check_with_smt(fixture, "choice-guard-list");
    let job = |property: &str| {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("missing {property}: {report}"))
            .clone()
    };
    for (property, location) in [("none_enabled", "13:15"), ("some_enabled", "19:15")] {
        let job = job(property);
        assert_eq!(job["actual"], "ToolError", "{job}");
        assert!(
            job["error"].as_str().unwrap().ends_with(&format!(
                "{fixture}:{location}: not supported on --engine symbolic yet: a set whose element type is not finite"
            )),
            "{job}"
        );
    }
    assert_eq!(job("state_enabled")["actual"], "BoundedHolds", "{report}");
}

fn expect_jobs(fixture: &str, name: &str, args: &[&str], expected: &[(&str, &str, Option<&str>)]) {
    let (report, _) = check_with_smt_args(fixture, name, args);
    for (property, actual, error) in expected {
        let job = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == *property)
            .unwrap_or_else(|| panic!("missing {property}: {report}"));
        assert_eq!(job["actual"], *actual, "{job}");
        if let Some(error) = error {
            assert!(
                job["error"]
                    .as_str()
                    .unwrap()
                    .ends_with(&format!("{fixture}:{error}")),
                "{job}"
            );
        }
        if *actual == "Counterexample" {
            assert_eq!(job["replay"]["checked"], true, "{job}");
        }
    }
}

#[test]
fn set_folds_keep_the_refusal_of_bm_main() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "set_folds_keep_the_refusal_of_bm_main",
    ) {
        return;
    }
    let refused = "not supported on --engine symbolic yet: a set whose element type is not finite";
    let at = |place: &str| format!("{place}: {refused}");
    let shapes: Vec<(&str, String)> = vec![
        ("list_sum", at("35:22")),
        ("keys_sum", at("38:20")),
        ("marks_sum", at("41:22")),
        ("rotation_count", at("44:20")),
        ("permutation_count", at("47:20")),
        ("list_sum_fails", at("50:22")),
    ];
    let expected = shapes
        .iter()
        .map(|(property, error)| (*property, "ToolError", Some(error.as_str())))
        .collect::<Vec<_>>();
    expect_jobs(
        "tests/fixtures/folds/set-shapes.tal",
        "fold-set-shapes",
        &["--length", "2"],
        &expected,
    );
    let orders: Vec<(&str, String)> = vec![
        ("list_order", at("16:22")),
        ("list_order_reverse", at("19:22")),
        ("keys_order", at("22:22")),
        ("refined_order", at("25:22")),
    ];
    let mut expected = orders
        .iter()
        .map(|(property, error)| (*property, "ToolError", Some(error.as_str())))
        .collect::<Vec<_>>();
    expected.push(("literal_order", "BoundedHolds", None));
    expect_jobs(
        "tests/fixtures/folds/order-list-set.tal",
        "fold-order-list-set",
        &["--length", "1"],
        &expected,
    );
    let shapes: Vec<(&str, String)> = vec![
        ("list_pick", at("19:42")),
        ("list_order", at("20:43")),
        ("rotation_pick", at("21:46")),
        ("rotation_other", at("22:47")),
        ("keys_pick", at("23:42")),
        ("keys_other", at("24:43")),
        ("refined_pick", at("25:45")),
        ("refined_other", at("26:46")),
    ];
    let expected = shapes
        .iter()
        .map(|(property, error)| (*property, "ToolError", Some(error.as_str())))
        .collect::<Vec<_>>();
    expect_jobs(
        "tests/fixtures/folds/order-shapes.tal",
        "fold-order-shapes",
        &["--length", "1"],
        &expected,
    );
}

#[test]
fn list_sets_encoded_twice_denote_the_same_members() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "list_sets_encoded_twice_denote_the_same_members",
    ) {
        return;
    }
    expect_jobs(
        "tests/fixtures/symbolic/list-set-encoded-twice.tal",
        "list-set-encoded-twice",
        &["--length", "2"],
        &[
            ("helper_even", "BoundedHolds", None),
            ("nested_odd", "BoundedHolds", None),
            ("helper_fails", "Counterexample", None),
            ("nested_size", "BoundedHolds", None),
        ],
    );
}

#[test]
fn map_key_folds_stay_refused_because_known_keys_are_not_in_pick_order() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "map_key_folds_stay_refused_because_known_keys_are_not_in_pick_order",
    ) {
        return;
    }
    let refused = "not supported on --engine symbolic yet: a set whose element type is not finite";
    let at = |place: &str| format!("{place}: {refused}");
    let (ids, wide, text) = (at("31:41"), at("34:42"), at("37:47"));
    expect_jobs(
        "tests/fixtures/folds/keys-order-fixed-map.tal",
        "keys-order-fixed-map",
        &["--length", "1"],
        &[
            ("ids_pick", "ToolError", Some(&ids)),
            ("color_pick_decl", "BoundedHolds", None),
            ("color_pick_name", "Counterexample", None),
            ("wide_pick", "ToolError", Some(&wide)),
            ("ids_text_order", "ToolError", Some(&text)),
        ],
    );
}

#[test]
fn a_list_set_and_its_domain_mean_the_same_members() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "a_list_set_and_its_domain_mean_the_same_members",
    ) {
        return;
    }
    expect_jobs(
        "tests/fixtures/symbolic/list-set-one-meaning.tal",
        "list-set-one-meaning",
        &["--length", "2"],
        &[
            ("helper_members", "BoundedHolds", None),
            ("nested_members", "BoundedHolds", None),
            ("helper_sizes", "BoundedHolds", None),
            ("nested_any", "BoundedHolds", None),
        ],
    );
}

#[test]
fn literal_set_members_are_counted_once() {
    if support::skip_without("Z3", z3_available(), "literal_set_members_are_counted_once") {
        return;
    }
    expect_jobs(
        "tests/fixtures/symbolic/literal-set-sizes.tal",
        "literal-set-sizes",
        &["--length", "2"],
        &[
            ("negative_one", "BoundedHolds", None),
            ("list_literals", "BoundedHolds", None),
            ("neg_zero_filter", "BoundedHolds", None),
            ("neg_one_filter", "BoundedHolds", None),
        ],
    );
}

#[test]
fn inductive_frame_uses_only_the_declared_range_of_state_zero() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "inductive_frame_uses_only_the_declared_range_of_state_zero",
    ) {
        return;
    }
    let fixture = "tests/fixtures/symbolic/inductive-declared-range.tal";
    expect_jobs(
        fixture,
        "inductive-within-type",
        &["--inductive", "within_type"],
        &[("within_type", "InductiveHolds", None)],
    );
    expect_jobs(
        fixture,
        "inductive-below-two",
        &["--inductive", "below_two"],
        &[("below_two", "NotInductive", None)],
    );
}

#[test]
fn a_type_universe_in_a_value_keeps_the_old_limit() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "a_type_universe_in_a_value_keeps_the_old_limit",
    ) {
        return;
    }
    let refused = "42:15: not supported on --engine symbolic yet: set.size requires a small finite element domain or an enumerable set expression";
    expect_jobs(
        "tests/fixtures/symbolic/universe-size.tal",
        "universe-size",
        &["--length", "1"],
        &[("small", "ToolError", Some(refused))],
    );
    let (report, questions) = check_with_smt_args(
        "tests/fixtures/symbolic/refined-set-quantifier.tal",
        "refined-set-quantifier",
        &["--length", "1"],
    );
    let job = |property: &str| {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("missing {property}: {report}"))
            .clone()
    };
    assert_eq!(job("marks_in_range")["actual"], "BoundedHolds", "{report}");
    let small = job("marks_small");
    assert_eq!(small["actual"], "Counterexample", "{small}");
    assert_eq!(small["replay"]["checked"], true, "{small}");
    assert!(!questions["main__marks_in_range.smt2"].contains("((quant_"));
}

#[test]
fn old_form_places_keep_the_domains_of_bm_main_for_constant_sets() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "old_form_places_keep_the_domains_of_bm_main_for_constant_sets",
    ) {
        return;
    }
    let refused = "not supported on --engine symbolic yet: a set whose element type is not finite";
    let at = |place: &str| format!("{place}: {refused}");
    let (sorted, smallest, largest) = (at("11:37"), at("12:30"), at("13:35"));
    expect_jobs(
        "tests/fixtures/symbolic/old-form-constant-sets.tal",
        "old-form-constant-sets",
        &["--length", "2"],
        &[
            ("sorted_list", "ToolError", Some(&sorted)),
            ("smallest", "ToolError", Some(&smallest)),
            ("largest_wrong", "ToolError", Some(&largest)),
            ("under_binder", "BoundedHolds", None),
        ],
    );
    expect_jobs(
        "tests/fixtures/symbolic/permutations-of-parameters.tal",
        "permutations-of-parameters",
        &["--length", "1"],
        &[(
            "ordered",
            "ToolError",
            Some(
                "20:16: not supported on --engine symbolic yet: list.permutations exceeds the computed symbolic capacity of 3",
            ),
        )],
    );
}

#[test]
fn temporal_formula_keeps_the_existing_domain_refusal() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "temporal_formula_keeps_the_existing_domain_refusal",
    ) {
        return;
    }
    let fixture = "tests/fixtures/symbolic/temporal-domain-member.tal";
    let (report, _) = check_with_smt(fixture, "temporal-domain-member");
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "each_member")
        .unwrap_or_else(|| panic!("missing each_member: {report}"));
    assert_eq!(job["actual"], "ToolError", "{job}");
    assert!(
        job["error"].as_str().unwrap().ends_with(&format!(
            "{fixture}:12:12: not supported on --engine symbolic yet: a set whose element type is not finite"
        )),
        "{job}"
    );
}

fn check_with_smt(
    fixture: &str,
    name: &str,
) -> (
    serde_json::Value,
    std::collections::BTreeMap<String, String>,
) {
    check_with_smt_args(fixture, name, &["--length", "1"])
}

fn check_with_smt_args(
    fixture: &str,
    name: &str,
    args: &[&str],
) -> (
    serde_json::Value,
    std::collections::BTreeMap<String, String>,
) {
    let smt = std::env::temp_dir().join(format!("talia-{name}-{}", std::process::id()));
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", fixture, "--engine", "symbolic"])
        .args(args)
        .args(["--timeout", "10", "--json", "--save-smt"])
        .arg(&smt)
        .output()
        .unwrap();
    let report = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)));
    let questions = std::fs::read_dir(&smt)
        .unwrap()
        .map(|entry| {
            let file = entry.unwrap();
            let name = file.file_name().into_string().unwrap();
            (name, std::fs::read_to_string(file.path()).unwrap())
        })
        .collect();
    std::fs::remove_dir_all(smt).unwrap();
    (report, questions)
}
