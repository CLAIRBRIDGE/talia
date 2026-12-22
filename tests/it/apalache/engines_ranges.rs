use super::engines::{ENGINES, actual, check, job, tools_available};
use serde_json::Value;

fn holds(engine: &str) -> &'static str {
    if matches!(engine, "native" | "tlc") {
        "Holds"
    } else {
        "BoundedHolds"
    }
}

fn located(report: &Value, property: &str, place: &str, engine: &str) {
    assert_eq!(
        actual(report, property),
        "ToolError",
        "{engine}: {report:#}"
    );
    let error = job(report, property)["error"].as_str().unwrap_or_default();
    assert!(error.contains(place), "{engine}: {place}: {report:#}");
}

fn contract(name: &str) -> String {
    format!("tests/fixtures/contracts/{name}.tal")
}

fn symbolic_check(path: &str, arguments: &[&str]) -> Value {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", path, "--engine", "symbolic", "--json"])
        .args(arguments)
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{path}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

const SIMULTANEOUS_ERRORS: [(&str, [&str; 2]); 2] = [
    (
        "shared_check_order",
        [
            "15:10: division requires a positive divisor",
            "4:23: division requires a positive divisor",
        ],
    ),
    (
        "range_write_order",
        [
            "3:14: count is outside its declared range",
            "11:14: division requires a positive divisor",
        ],
    ),
];

#[test]
fn symbolic_reports_one_of_the_reachable_errors_of_a_step() {
    let test = "symbolic_reports_one_of_the_reachable_errors_of_a_step";
    if crate::support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    for (fixture, places) in SIMULTANEOUS_ERRORS {
        let report = check(&contract(fixture), "symbolic");
        let structural = job(&report, "<structural>");
        assert_eq!(structural["actual"], "ToolError", "{report:#}");
        let error = structural["error"].as_str().unwrap_or_default();
        assert!(
            places
                .iter()
                .any(|place| error.contains(&format!("{fixture}.tal:{place}"))),
            "{report:#}"
        );
    }
}

#[test]
fn selected_refinement_runtime_errors_replace_successful_symbolic_verdicts() {
    let test = "selected_refinement_runtime_errors_replace_successful_symbolic_verdicts";
    if crate::support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let root = "tests/fixtures/refinement/map_reads";
    for fixture in ["init_error", "step_error"] {
        let path = format!("{root}/{fixture}.tal");
        let place = format!("{fixture}.tal:4:40: v is outside its declared range");
        for engine in ["native", "symbolic"] {
            let report = check(&path, engine);
            for property in ["<structural>", "a", "concrete_range"] {
                located(&report, property, &place, engine);
            }
        }
        let selected = symbolic_check(
            &path,
            &[
                "--length",
                "3",
                "--property",
                "a",
                "--property",
                "concrete_range",
            ],
        );
        located(&selected, "concrete_range", &place, "symbolic");
        assert_eq!(
            actual(&selected, "<structural>"),
            "NotChecked",
            "{selected:#}"
        );
        let excluded = symbolic_check(&path, &["--length", "3", "--property", "concrete_range"]);
        assert_eq!(
            actual(&excluded, "concrete_range"),
            "BoundedHolds",
            "{excluded:#}"
        );
        assert_eq!(actual(&excluded, "a"), "NotChecked", "{excluded:#}");
    }
    for engine in ["native", "symbolic"] {
        let report = check(&format!("{root}/control.tal"), engine);
        for property in ["<structural>", "a", "concrete_range"] {
            assert_eq!(actual(&report, property), holds(engine), "{report:#}");
        }
    }
}

#[test]
fn selected_refinement_error_preserves_a_symbolic_tautology() {
    let test = "selected_refinement_error_preserves_a_symbolic_tautology";
    if crate::support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let path = "tests/fixtures/refinement/map_reads/tautology_error.tal";
    let place = "tautology_error.tal:4:40: v is outside its declared range";
    for engine in ["native", "symbolic"] {
        let report = check(path, engine);
        for property in ["<structural>", "a"] {
            located(&report, property, place, engine);
        }
        assert_eq!(actual(&report, "trivial"), "Holds", "{report:#}");
        assert_eq!(
            job(&report, "trivial")["reason"],
            talia::trace::TAUTOLOGY_REASON,
            "{report:#}"
        );
        assert!(job(&report, "trivial")["error"].is_null(), "{report:#}");
    }
}

#[test]
fn selected_refinement_error_replaces_an_unwitnessed_symbolic_reach() {
    let test = "selected_refinement_error_replaces_an_unwitnessed_symbolic_reach";
    if crate::support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let path = "tests/fixtures/refinement/map_reads/unwitnessed_error.tal";
    let place = "unwitnessed_error.tal:4:40: v is outside its declared range";
    for engine in ["native", "symbolic"] {
        let report = check(path, engine);
        for property in ["<structural>", "a", "missing"] {
            located(&report, property, place, engine);
        }
    }
    let excluded = symbolic_check(path, &["--length", "3", "--property", "missing"]);
    assert_eq!(
        actual(&excluded, "missing"),
        "BoundedUnreachable",
        "{excluded:#}"
    );
    assert_eq!(actual(&excluded, "a"), "NotChecked", "{excluded:#}");
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_function_result_range_read_through_a_derived_value_is_an_error_on_every_engine() {
        let test =
            "a_function_result_range_read_through_a_derived_value_is_an_error_on_every_engine";
        if !tools_available(test) {
            return;
        }
        let place = "range_derived_result.tal:1:6: r return value is outside its declared range";
        for engine in ENGINES.into_iter().chain(["parity"]) {
            let report = check(&contract("range_derived_result"), engine);
            located(&report, "small", place, engine);
        }
    }

    #[test]
    fn range_and_key_errors_are_one_located_error_on_every_engine() {
        if !tools_available("range_and_key_errors_are_one_located_error_on_every_engine") {
            return;
        }
        for (fixture, place) in [
            (
                "range_violation",
                "3:14: count is outside its declared range",
            ),
            (
                "range_init_violation",
                "1:14: count is outside its declared range",
            ),
            (
                "missing_initial_key",
                "2:8: flags does not have its declared fixed key set",
            ),
            (
                "range_function_argument_violation",
                "4:29: ballot is outside its declared range",
            ),
        ] {
            let place = format!("{fixture}.tal:{place}");
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                if engine == "symbolic" && fixture == "missing_initial_key" {
                    assert_eq!(actual(&report, "<structural>"), "ToolError", "{report:#}");
                    continue;
                }
                located(&report, "<structural>", &place, engine);
            }
        }
    }

    #[test]
    fn structural_covers_mapped_ranges_even_after_an_initial_refinement_counterexample() {
        if !tools_available(
            "structural_covers_mapped_ranges_even_after_an_initial_refinement_counterexample",
        ) {
            return;
        }
        let path = "tests/fixtures/refinement/mapping_error/range.tal";
        for (scenario, verdict) in [
            ("initial_error", "ToolError"),
            ("step_error_after_init_counterexample", "Counterexample"),
        ] {
            let report = symbolic_check(path, &["--length", "2", "--scenario", scenario]);
            assert_eq!(actual(&report, "a"), verdict, "{report:#}");
            located(&report, "<structural>", "range.tal:6:", "symbolic");
            assert!(
                job(&report, "<structural>")["error"]
                    .as_str()
                    .unwrap()
                    .ends_with("v is outside its declared range"),
                "{report:#}"
            );
        }
        let clean = symbolic_check(path, &["--length", "2", "--scenario", "clean"]);
        assert_eq!(actual(&clean, "<structural>"), "BoundedHolds", "{clean:#}");
        assert_eq!(actual(&clean, "a"), "BoundedHolds", "{clean:#}");
    }

    #[test]
    fn a_constant_record_field_range_is_an_error_on_every_engine() {
        let test = "a_constant_record_field_range_is_an_error_on_every_engine";
        if !tools_available(test) {
            return;
        }
        let place =
            "range_constant_record_field_violation.tal:6:24: id is outside its declared range";
        for engine in ENGINES {
            let report = check(&contract("range_constant_record_field_violation"), engine);
            located(&report, "p", place, engine);
        }
    }

    #[test]
    fn action_argument_range_twins_hold_on_every_engine() {
        if !tools_available("action_argument_range_twins_hold_on_every_engine") {
            return;
        }
        for engine in ENGINES {
            let report = check(&contract("range_action_argument_holds"), engine);
            assert_eq!(actual(&report, "p"), holds(engine), "{report:#}");
        }
    }

    #[test]
    fn lambda_and_const_ranges_are_one_located_error_on_every_engine() {
        let test = "lambda_and_const_ranges_are_one_located_error_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for (fixture, place) in [
            (
                "range_lambda_parameter",
                "6:21: v is outside its declared range",
            ),
            (
                "range_lambda_result",
                "6:42: lambda return value is outside its declared range",
            ),
            (
                "range_lambda_callback",
                "5:30: v is outside its declared range",
            ),
            (
                "range_lambda_called",
                "5:16: v is outside its declared range",
            ),
            ("range_lambda_fold", "6:35: v is outside its declared range"),
            (
                "range_const_violation",
                "2:14: limit is outside its declared range",
            ),
        ] {
            let place = format!("{fixture}.tal:{place}");
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                located(&report, "p", &place, engine);
            }
        }
    }

    #[test]
    fn composite_ranges_are_one_located_error_on_every_engine() {
        if !tools_available("composite_ranges_are_one_located_error_on_every_engine") {
            return;
        }
        for (fixture, place) in [
            (
                "range_set_param_violation",
                "2:16: ids is outside its declared range",
            ),
            (
                "range_set_const_violation",
                "2:16: ids is outside its declared range",
            ),
            (
                "range_set_violation",
                "2:17: values is outside its declared range",
            ),
            (
                "range_set_state_violation",
                "12:12: ids is outside its declared range",
            ),
            (
                "range_list_param_violation",
                "2:17: ids is outside its declared range",
            ),
            (
                "range_record_param_violation",
                "2:22: slot is outside its declared range",
            ),
            (
                "range_option_const_violation",
                "2:21: limit is outside its declared range",
            ),
            (
                "range_map_state_violation",
                "12:10: m is outside its declared range",
            ),
            (
                "range_message_field_violation",
                "7:54: ballot is outside its declared range",
            ),
        ] {
            let place = format!("{fixture}.tal:{place}");
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                located(&report, "<structural>", &place, engine);
            }
        }
    }

    #[test]
    fn a_function_result_range_is_checked_when_an_argument_is_temporal_on_every_engine() {
        let test =
            "a_function_result_range_is_checked_when_an_argument_is_temporal_on_every_engine";
        if !tools_available(test) {
            return;
        }
        let place = "range_temporal_result.tal:7:27: f return value is outside its declared range";
        for engine in ["native", "tlc", "symbolic", "parity"] {
            let report = check(&contract("range_temporal_result"), engine);
            located(&report, "small", place, engine);
        }
        for engine in ["native", "tlc", "symbolic"] {
            let report = check(&contract("range_temporal_result_holds"), engine);
            assert_eq!(actual(&report, "small"), holds(engine), "{report:#}");
        }
    }

    #[test]
    fn structural_does_not_read_an_unselected_symbolic_safety_job() {
        let test = "structural_does_not_read_an_unselected_symbolic_safety_job";
        if !tools_available(test) {
            return;
        }
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_talia"))
            .args([
                "check",
                &contract("structural_invariant_modulo"),
                "--engine",
                "symbolic",
                "--length",
                "1",
                "--property",
                "<structural>",
                "--property",
                "clean",
                "--json",
            ])
            .output()
            .unwrap();
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(
            actual(&report, "<structural>"),
            "BoundedHolds",
            "{report:#}"
        );
        assert_eq!(actual(&report, "clean"), "BoundedHolds", "{report:#}");
        assert_eq!(actual(&report, "p"), "NotChecked", "{report:#}");
        assert_eq!(job(&report, "p")["reason"], "not selected", "{report:#}");
    }

    #[test]
    fn a_derived_value_keeps_the_call_of_a_function_with_decreases_on_every_engine() {
        let test = "a_derived_value_keeps_the_call_of_a_function_with_decreases_on_every_engine";
        if !tools_available(test) {
            return;
        }
        let place = "range_derived_decreases.tal:4:26: recursive call to 'gsame' does not decrease";
        for engine in ENGINES.into_iter().chain(["parity"]) {
            let report = check(&contract("range_derived_decreases"), engine);
            located(&report, "p", place, engine);
        }
        for engine in ENGINES {
            let report = check(&contract("range_derived_decreases_holds"), engine);
            assert_eq!(actual(&report, "p"), holds(engine), "{report:#}");
        }
    }

    #[test]
    fn a_range_left_comes_before_an_invariant_of_the_new_state() {
        if !tools_available("a_range_left_comes_before_an_invariant_of_the_new_state") {
            return;
        }
        let place = "range_invariant_bad_state.tal:2:10: x is outside its declared range";
        for engine in ENGINES {
            let report = check(&contract("range_invariant_bad_state"), engine);
            located(&report, "<structural>", place, engine);
            located(&report, "small", place, engine);
        }
    }

    #[test]
    fn a_non_boolean_result_keeps_an_unread_range_check_when_an_argument_is_temporal() {
        let test = "a_non_boolean_result_keeps_an_unread_range_check_when_an_argument_is_temporal";
        if !tools_available(test) {
            return;
        }
        let not_checked = |report: &Value| {
            assert_eq!(actual(report, "small"), "NotChecked", "{report:#}");
            assert_eq!(
                job(report, "small")["error"],
                "temporal properties are not checked by the Apalache engine",
                "{report:#}"
            );
        };
        let place = "range_temporal_unread_nonbool.tal:7:27: b is outside its declared range";
        for engine in ENGINES.into_iter().chain(["parity"]) {
            let report = check(&contract("range_temporal_unread_nonbool"), engine);
            if engine == "apalache" {
                not_checked(&report);
            } else {
                located(&report, "small", place, engine);
            }
        }
        for engine in ENGINES {
            let report = check(&contract("range_temporal_unread_nonbool_holds"), engine);
            if engine == "apalache" {
                not_checked(&report);
            } else {
                assert_eq!(actual(&report, "small"), holds(engine), "{report:#}");
            }
        }
        let direct = check(
            &contract("range_temporal_unread_nonbool_direct"),
            "apalache",
        );
        located(
            &direct,
            "small",
            "range_temporal_unread_nonbool_direct.tal:7:27: b is outside its declared range",
            "apalache",
        );
    }

    #[test]
    fn a_function_argument_range_read_through_a_derived_value_is_an_error_on_every_engine() {
        let test =
            "a_function_argument_range_read_through_a_derived_value_is_an_error_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for fixture in [
            "range_derived_property",
            "range_derived_guard",
            "range_derived_temporal",
        ] {
            let place = format!("{fixture}.tal:4:17: a is outside its declared range");
            for engine in ENGINES.into_iter().chain(["parity"]) {
                if engine == "apalache" && fixture == "range_derived_temporal" {
                    continue;
                }
                let report = check(&contract(fixture), engine);
                located(&report, "small", &place, engine);
            }
        }
    }

    #[test]
    fn structural_checks_later_depths_after_an_early_symbolic_verdict() {
        if !tools_available("structural_checks_later_depths_after_an_early_symbolic_verdict") {
            return;
        }
        for (property, verdict, place) in [
            ("early_reach", "Witness", "4:21:"),
            ("early_counterexample", "Counterexample", "5:34:"),
        ] {
            let report = symbolic_check(
                &contract("structural_late_modulo"),
                &[
                    "--length",
                    "2",
                    "--property",
                    "<structural>",
                    "--property",
                    property,
                ],
            );
            assert_eq!(actual(&report, property), verdict, "{report:#}");
            located(
                &report,
                "<structural>",
                &format!("structural_late_modulo.tal:{place} modulo requires a positive divisor"),
                "symbolic",
            );
        }
    }

    #[test]
    fn a_check_in_a_refinement_mapping_is_an_error_of_every_job() {
        if !tools_available("a_check_in_a_refinement_mapping_is_an_error_of_every_job") {
            return;
        }
        let path = "tests/fixtures/refinement/mapping_error/division.tal";
        let place = "division.tal:5:32: division requires a positive divisor";
        for engine in ENGINES {
            let report = check(path, engine);
            located(&report, "a", place, engine);
            located(&report, "<structural>", place, engine);
        }
        let path = "tests/fixtures/refinement/mapping_error/division_holds.tal";
        for engine in ENGINES {
            let report = check(path, engine);
            assert_eq!(actual(&report, "<structural>"), holds(engine), "{report:#}");
            assert_eq!(actual(&report, "a"), holds(engine), "{report:#}");
        }
        let report = check(
            "tests/fixtures/refinement/mapping_error/division_step.tal",
            "symbolic",
        );
        let place = "division_step.tal:4:32: division requires a positive divisor";
        located(&report, "<structural>", place, "symbolic");
        located(&report, "a", place, "symbolic");
        let clean = check(
            "tests/fixtures/refinement/mapping_error/division_step_holds.tal",
            "symbolic",
        );
        assert_eq!(actual(&clean, "<structural>"), "BoundedHolds", "{clean:#}");
        assert_eq!(actual(&clean, "a"), "BoundedHolds", "{clean:#}");
    }

    #[test]
    fn a_range_bound_is_an_error_only_where_a_state_reaches_it() {
        let test = "a_range_bound_is_an_error_only_where_a_state_reaches_it";
        if !tools_available(test) {
            return;
        }
        let place = "range_bound_violation.tal:11:35: call to 'half' violates requires";
        for engine in ENGINES {
            let report = check(&contract("range_bound_violation"), engine);
            located(&report, "p", place, engine);
            let report = check(&contract("range_bound_unreached_holds"), engine);
            for property in [
                "<structural>",
                "range_bound",
                "exponent",
                "filter",
                "zero_power",
                "failed_requires",
                "decided",
                "valid_requires",
            ] {
                assert_eq!(actual(&report, property), holds(engine), "{report:#}");
            }
        }
    }

    #[test]
    fn the_first_failure_of_a_step_is_the_one_native_reports() {
        if !tools_available("the_first_failure_of_a_step_is_the_one_native_reports") {
            return;
        }
        for (fixture, [place, _]) in SIMULTANEOUS_ERRORS {
            let place = format!("{fixture}.tal:{place}");
            for engine in ["native", "tlc", "apalache"] {
                let report = check(&contract(fixture), engine);
                located(&report, "<structural>", &place, engine);
            }
        }
    }

    #[test]
    fn a_record_copy_field_range_is_an_error_on_every_engine() {
        let test = "a_record_copy_field_range_is_an_error_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for (fixture, property, place) in [
            ("range_record_copy_constant_violation", "p", "6:45"),
            ("range_record_copy_state_violation", "<structural>", "7:34"),
        ] {
            let place = format!("{fixture}.tal:{place}: id is outside its declared range");
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                located(&report, property, &place, engine);
            }
        }
        for engine in ENGINES {
            let report = check(&contract("range_record_copy_holds"), engine);
            for property in ["<structural>", "p", "q"] {
                assert_eq!(actual(&report, property), holds(engine), "{report:#}");
            }
        }
    }

    #[test]
    fn lambda_and_const_range_twins_hold_on_every_engine() {
        if !tools_available("lambda_and_const_range_twins_hold_on_every_engine") {
            return;
        }
        for engine in ENGINES {
            let report = check(&contract("range_lambda_const_holds"), engine);
            for property in ["p", "q", "r"] {
                assert_eq!(actual(&report, property), holds(engine), "{report:#}");
            }
        }
    }

    #[test]
    fn a_range_error_before_an_invariant_stops_every_job() {
        if !tools_available("a_range_error_before_an_invariant_stops_every_job") {
            return;
        }
        let place = "range_invariant_later.tal:2:10: x is outside its declared range";
        for engine in ENGINES {
            let report = check(&contract("range_invariant_later"), engine);
            located(&report, "<structural>", place, engine);
            located(&report, "small", place, engine);
        }
    }

    #[test]
    fn an_unread_ranged_parameter_is_checked_when_another_argument_is_temporal() {
        let test = "an_unread_ranged_parameter_is_checked_when_another_argument_is_temporal";
        if !tools_available(test) {
            return;
        }
        let place = "range_temporal_unread.tal:7:27: b is outside its declared range";
        for engine in ["native", "tlc", "symbolic", "parity"] {
            let report = check(&contract("range_temporal_unread"), engine);
            located(&report, "small", place, engine);
        }
        for engine in ["native", "tlc", "symbolic"] {
            let report = check(&contract("range_temporal_unread_holds"), engine);
            assert_eq!(actual(&report, "small"), holds(engine), "{report:#}");
        }
    }

    #[test]
    fn structural_keeps_its_own_checks_and_reads_step_invariants() {
        if !tools_available("structural_keeps_its_own_checks_and_reads_step_invariants") {
            return;
        }
        for (kind, place, property) in [
            (
                "assert",
                "5:17: division requires a positive divisor",
                "safe",
            ),
            ("step", "8:19: map lookup key is absent", "grows"),
            ("view", "5:16: division requires a positive divisor", "ok"),
            (
                "constraint",
                "5:19: division requires a positive divisor",
                "ok",
            ),
            (
                "action_constraint",
                "7:21: division requires a positive divisor",
                "ok",
            ),
        ] {
            let fixture = format!("structural_{kind}");
            let path = contract(&fixture);
            let breach = symbolic_check(
                &path,
                &["--length", "2", "--scenario", "breach", "--unverified-view"],
            );
            let place = format!("{fixture}.tal:{place}");
            located(&breach, "<structural>", &place, "symbolic");
            located(&breach, property, &place, "symbolic");
            let clean = symbolic_check(
                &path,
                &["--length", "2", "--scenario", "clean", "--unverified-view"],
            );
            assert_eq!(actual(&clean, "<structural>"), "BoundedHolds", "{clean:#}");
            assert_eq!(actual(&clean, property), "BoundedHolds", "{clean:#}");
        }
    }

    #[test]
    fn a_function_argument_range_read_by_an_invariant_is_an_error_on_every_engine() {
        let test = "a_function_argument_range_read_by_an_invariant_is_an_error_on_every_engine";
        if !tools_available(test) {
            return;
        }
        let place = "range_function_argument_property.tal:6:17: v is outside its declared range";
        for engine in ENGINES {
            let report = check(&contract("range_function_argument_property"), engine);
            located(&report, "p", place, engine);
        }
    }

    #[test]
    fn range_twins_hold_on_every_engine() {
        if !tools_available("range_twins_hold_on_every_engine") {
            return;
        }
        for engine in ENGINES {
            let report = check(&contract("range_function_argument_holds"), engine);
            assert_eq!(actual(&report, "<structural>"), holds(engine), "{report:#}");
            let report = check(&contract("range_holds"), engine);
            assert_eq!(actual(&report, "<structural>"), holds(engine), "{report:#}");
            assert_eq!(actual(&report, "bounded"), holds(engine), "{report:#}");
            assert_eq!(actual(&report, "at_limit"), "Witness", "{report:#}");
        }
    }

    #[test]
    fn structural_ignores_symbolic_induction_errors() {
        if !tools_available("structural_ignores_symbolic_induction_errors") {
            return;
        }
        let report = symbolic_check(
            &contract("structural_invariant_modulo"),
            &["--inductive", "p"],
        );
        located(
            &report,
            "p",
            "structural_invariant_modulo.tal:4:15:",
            "symbolic",
        );
        assert_eq!(actual(&report, "<structural>"), "NotChecked", "{report:#}");
    }

    #[test]
    fn composite_range_twins_hold_on_every_engine() {
        if !tools_available("composite_range_twins_hold_on_every_engine") {
            return;
        }
        for engine in ENGINES {
            let report = check(&contract("range_composite_holds"), engine);
            assert_eq!(actual(&report, "<structural>"), holds(engine), "{report:#}");
            assert_eq!(actual(&report, "p"), holds(engine), "{report:#}");
        }
    }

    #[test]
    fn a_temporal_argument_with_another_argument_in_range_holds_on_every_engine() {
        if !tools_available(
            "a_temporal_argument_with_another_argument_in_range_holds_on_every_engine",
        ) {
            return;
        }
        for engine in ["native", "tlc", "symbolic"] {
            let report = check(&contract("range_temporal_argument_holds"), engine);
            assert_eq!(actual(&report, "small"), holds(engine), "{report:#}");
        }
    }

    #[test]
    fn a_function_argument_range_is_checked_when_another_argument_is_temporal_on_every_engine() {
        let test = "a_function_argument_range_is_checked_when_another_argument_is_temporal_on_every_engine";
        if !tools_available(test) {
            return;
        }
        let place = "range_temporal_argument.tal:7:27: b is outside its declared range";
        for engine in ["native", "tlc", "symbolic", "parity"] {
            let report = check(&contract("range_temporal_argument"), engine);
            located(&report, "small", place, engine);
        }
    }

    #[test]
    fn an_invariant_that_fails_before_a_range_error() {
        if !tools_available("an_invariant_that_fails_before_a_range_error") {
            return;
        }
        let place = "range_invariant_same_state.tal:2:10: x is outside its declared range";
        for engine in ENGINES {
            let report = check(&contract("range_invariant_same_state"), engine);
            located(&report, "<structural>", place, engine);
            assert_eq!(
                actual(&report, "small"),
                "Counterexample",
                "{engine}: {report:#}"
            );
        }
    }

    #[test]
    fn structural_reads_the_checks_of_symbolic_safety_jobs() {
        let test = "structural_reads_the_checks_of_symbolic_safety_jobs";
        if !tools_available(test) {
            return;
        }
        for (kind, column, named_keep) in
            [("invariant", 15, "BoundedHolds"), ("reach", 11, "Witness")]
        {
            let fixture = format!("structural_{kind}_modulo");
            let breach = contract(&fixture);
            let place = format!("{fixture}.tal:4:{column}: modulo requires a positive divisor");
            for engine in ["native", "tlc", "symbolic"] {
                let report = check(&breach, engine);
                located(&report, "<structural>", &place, engine);
                located(&report, "p", &place, engine);
            }
            let keep = check(&contract(&format!("{fixture}_holds")), "symbolic");
            assert_eq!(actual(&keep, "<structural>"), "BoundedHolds", "{keep:#}");
            assert_eq!(actual(&keep, "p"), named_keep, "{keep:#}");
        }
    }

    #[test]
    fn a_derived_value_with_an_argument_in_range_holds_on_every_engine() {
        if !tools_available("a_derived_value_with_an_argument_in_range_holds_on_every_engine") {
            return;
        }
        for engine in ENGINES {
            let report = check(&contract("range_derived_holds"), engine);
            assert_eq!(actual(&report, "<structural>"), holds(engine), "{report:#}");
            assert_eq!(actual(&report, "small"), holds(engine), "{report:#}");
        }
    }

    #[test]
    fn action_argument_ranges_are_one_located_error_on_every_engine() {
        let test = "action_argument_ranges_are_one_located_error_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for (fixture, place) in [
            (
                "range_action_argument_violation",
                "7:8: x is outside its declared range",
            ),
            (
                "range_env_action_argument_violation",
                "7:8: x is outside its declared range",
            ),
            (
                "range_choose_action_argument_violation",
                "7:10: x is outside its declared range",
            ),
            (
                "range_process_member_argument_violation",
                "11:6: self is outside its declared range",
            ),
        ] {
            let place = format!("{fixture}.tal:{place}");
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                located(&report, "p", &place, engine);
            }
        }
    }
}
