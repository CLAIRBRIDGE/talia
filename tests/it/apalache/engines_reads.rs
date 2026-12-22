use super::engines::{ENGINES, actual, check, job, tools_available};

const DIVISION: &str = "division requires a positive divisor";

fn error_and_twin(models: &[(&str, &str)], engines: &[&str]) {
    for (model, place) in models {
        let path = format!("tests/fixtures/contracts/{model}.tal");
        let place = format!("{model}.tal:{place}: {DIVISION}");
        for engine in engines {
            let report = check(&path, engine);
            assert_eq!(actual(&report, "ok"), "ToolError", "{engine}: {report:#}");
            let error = job(&report, "ok")["error"].as_str().unwrap_or_default();
            assert!(error.contains(&place), "{engine}: {place}: {report:#}");
        }
        let path = format!("tests/fixtures/contracts/{model}_holds.tal");
        for engine in engines {
            let report = check(&path, engine);
            assert_eq!(actual(&report, "ok"), holds(engine), "{engine}: {report:#}");
        }
    }
}

fn holds(engine: &str) -> &'static str {
    if matches!(engine, "native" | "tlc") {
        "Holds"
    } else {
        "BoundedHolds"
    }
}

mod tool_apalache {
    use super::*;

    #[test]
    fn each_unrolled_copy_binds_its_own_name_on_apalache() {
        let test = "each_unrolled_copy_binds_its_own_name_on_apalache";
        talia::test_tools::require_tool("Java/TLC", talia::trace::discover(), test);
        talia::test_tools::require_tool("Apalache", talia::trace::discover_apalache(), test);
        talia::test_tools::require_tool("Z3", talia::symbolic::solver::discover(), test);
        let path = "tests/fixtures/contracts/recursive_quantifier_binders.tal";
        for engine in ["native", "tlc", "symbolic", "apalache"] {
            let report = check(path, engine);
            assert_eq!(actual(&report, "ok"), holds(engine), "{engine}: {report:#}");
            assert_eq!(
                actual(&report, "bad"),
                "Counterexample",
                "{engine}: {report:#}"
            );
        }
    }

    #[test]
    fn action_constraint_checks_only_authored_steps() {
        if !tools_available("action_constraint_checks_only_authored_steps") {
            return;
        }
        let keep = "tests/fixtures/contracts/action_constraint_stutter_keep.tal";
        let breach = "tests/fixtures/contracts/action_constraint_stutter_breach.tal";
        let place = "action_constraint_stutter_breach.tal:11:21: list index is out of range";
        for engine in ENGINES {
            let pass = check(keep, engine);
            let fail = check(breach, engine);
            for property in ["<structural>", "p"] {
                assert_eq!(actual(&pass, property), holds(engine), "{engine}: {pass:#}");
                assert_eq!(actual(&fail, property), "ToolError", "{engine}: {fail:#}");
                let error = job(&fail, property)["error"].as_str().unwrap_or_default();
                assert!(error.contains(place), "{engine}: {place}: {fail:#}");
            }
        }
    }

    #[test]
    fn a_check_in_a_dependent_map_is_read_on_every_engine() {
        if tools_available("a_check_in_a_dependent_map_is_read_on_every_engine") {
            let models = [
                ("dependent_map_division", "5:51"),
                ("dependent_domain_division", "5:37"),
            ];
            error_and_twin(&models, &ENGINES);
        }
    }

    #[test]
    fn a_constant_eventually_under_fairness_is_not_checked_on_tlc_with_the_reason() {
        let test = "a_constant_eventually_under_fairness_is_not_checked_on_tlc_with_the_reason";
        if !tools_available(test) {
            return;
        }
        let path = "tests/fixtures/contracts/temporal_fair_constant_eventually.tal";
        let report = check(path, "native");
        assert_eq!(actual(&report, "t"), "Counterexample", "{report:#}");
        let text = "TLC cannot check t: it contains eventually { P } with a constant P that is not True or False. TLC 2.19 misjudges eventually over a constant, so Talia gives TLC P in its place; under the fairness of this spec TLC then shows no behavior that Talia can check. Check t with --engine native, or write P as True or False.";
        let report = check(path, "tlc");
        assert_eq!(actual(&report, "t"), "NotChecked", "{report:#}");
        assert_eq!(job(&report, "t")["error"], text, "{report:#}");
        let report = check(path, "parity");
        let tlc = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|j| j["property"] == "t" && j["engine"] == "tlc")
            .unwrap();
        assert_eq!(tlc["actual"], "NotChecked", "{report:#}");
        assert_eq!(tlc["error"], text, "{report:#}");
    }

    #[test]
    fn a_check_in_a_list_map_value_is_read_on_every_engine() {
        if tools_available("a_check_in_a_list_map_value_is_read_on_every_engine") {
            error_and_twin(&[("list_map_value_division", "5:48")], &ENGINES);
        }
    }

    #[test]
    fn a_folded_property_with_fairness_has_a_replayed_counterexample_on_tlc() {
        let test = "a_folded_property_with_fairness_has_a_replayed_counterexample_on_tlc";
        if !tools_available(test) {
            return;
        }
        for (model, expected) in [
            ("temporal_fair_folded", "Counterexample"),
            ("temporal_later_folded_fair", "Counterexample"),
            ("temporal_fair_not_folded", "Holds"),
            ("temporal_fair_negated_name_3", "Holds"),
            ("temporal_fair_negated_name_4", "Holds"),
            ("temporal_fair_quantifier_negated", "Holds"),
            ("temporal_fair_iff_negated", "Holds"),
        ] {
            let path = format!("tests/fixtures/contracts/{model}.tal");
            for engine in ["native", "tlc", "parity"] {
                let report = check(&path, engine);
                assert_eq!(
                    actual(&report, "t"),
                    expected,
                    "{model} {engine}: {report:#}"
                );
            }
        }
    }

    #[test]
    fn a_check_in_a_function_argument_is_read_on_every_engine() {
        if tools_available("a_check_in_a_function_argument_is_read_on_every_engine") {
            let models = [
                ("callback_lambda_division", "6:30"),
                ("callback_named_division", "6:27"),
                ("callback_fold_division", "7:37"),
            ];
            error_and_twin(&models, &ENGINES);
        }
    }

    #[test]
    fn a_check_in_a_view_is_read_by_the_inductive_symbolic_job() {
        let test = "a_check_in_a_view_is_read_by_the_inductive_symbolic_job";
        if !tools_available(test) {
            return;
        }
        let run = |model: &str, engine: &str, extra: &[&str]| {
            let output = std::process::Command::new(env!("CARGO_BIN_EXE_talia"))
                .args(["check", &format!("tests/fixtures/contracts/{model}.tal")])
                .args(["--engine", engine, "--json", "--length", "6"])
                .args(extra)
                .output()
                .unwrap();
            serde_json::from_slice::<serde_json::Value>(&output.stdout).unwrap()
        };
        let place = "view_division_step.tal:7:16: division requires a positive divisor";
        let report = run("view_division_step", "native", &[]);
        let error = job(&report, "ok")["error"].as_str().unwrap_or_default();
        assert!(error.contains(place), "{report:#}");
        let report = run("view_division_step", "symbolic", &["--inductive", "ok"]);
        assert_eq!(actual(&report, "ok"), "ToolError", "{report:#}");
        let error = job(&report, "ok")["error"].as_str().unwrap_or_default();
        assert!(error.contains(place), "{report:#}");
        let report = run(
            "view_division_step_holds",
            "symbolic",
            &["--inductive", "ok"],
        );
        assert_eq!(actual(&report, "ok"), "InductiveHolds", "{report:#}");
    }

    #[test]
    fn a_check_in_a_list_filter_predicate_is_read_on_every_engine() {
        if tools_available("a_check_in_a_list_filter_predicate_is_read_on_every_engine") {
            error_and_twin(&[("list_filter_division", "5:51")], &ENGINES);
        }
    }

    #[test]
    fn a_property_that_folds_to_a_state_predicate_has_a_replayed_counterexample_on_tlc() {
        let test =
            "a_property_that_folds_to_a_state_predicate_has_a_replayed_counterexample_on_tlc";
        if !tools_available(test) {
            return;
        }
        for (model, property) in [
            ("temporal_eventually_false", "t"),
            ("temporal_enum_map_index_false", "live23"),
        ] {
            let path = format!("tests/fixtures/contracts/{model}.tal");
            for engine in ["native", "tlc", "parity"] {
                let report = check(&path, engine);
                assert_eq!(
                    actual(&report, property),
                    "Counterexample",
                    "{model} {engine}: {report:#}"
                );
            }
        }
    }

    #[test]
    fn a_check_in_a_constant_is_read_on_every_engine() {
        if tools_available("a_check_in_a_constant_is_read_on_every_engine") {
            error_and_twin(&[("const_value_division", "4:15")], &ENGINES);
        }
    }

    #[test]
    fn a_check_in_a_spec_clause_is_read_on_every_engine() {
        if tools_available("a_check_in_a_spec_clause_is_read_on_every_engine") {
            let models = [
                ("constraint_division", "5:19"),
                ("action_constraint_division", "7:21"),
            ];
            error_and_twin(&models, &ENGINES);
            error_and_twin(&[("view_division", "5:16")], &ENGINES);
            for engine in ENGINES {
                let report = check("tests/fixtures/contracts/view_division_holds.tal", engine);
                let ok = job(&report, "ok");
                let applied = matches!(engine, "native" | "tlc");
                assert_eq!(ok["view"]["state"], "unknown", "{engine}: {report:#}");
                assert_eq!(ok["view"]["applied"], applied, "{engine}: {report:#}");
                assert_eq!(ok["view"]["conditional"].is_string(), applied, "{engine}");
                if applied {
                    assert_eq!(ok["matched"], false, "{engine}: {report:#}");
                }
            }
        }
    }

    #[test]
    fn a_check_in_a_derived_value_is_read_on_every_engine() {
        if tools_available("a_check_in_a_derived_value_is_read_on_every_engine") {
            error_and_twin(&[("derived_value_division", "5:17")], &ENGINES);
        }
    }
}
