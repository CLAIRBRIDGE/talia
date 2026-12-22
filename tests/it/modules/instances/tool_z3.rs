use super::*;

#[test]
fn z3_sees_instance_access_flattening_when_available() {
    if support::skip_without(
        "Z3",
        talia::symbolic::solver::discover().is_ok(),
        "z3_sees_instance_access_flattening_when_available",
    ) {
        return;
    }
    for (fixture, _) in INSTANCE_ACCESS_FIXTURES {
        let output = check(fixture, "symbolic", &["--length", "4"]);
        let text = output_text(&output);
        assert!(output.status.success(), "{fixture}: {text}");
        assert!(text.contains("\"actual\":\"BoundedHolds\""), "{text}");
        assert!(!text.contains("ToolError"), "{text}");
    }
}

#[test]
fn z3_sees_ordinary_and_indexed_flattened_models_when_available() {
    if support::skip_without(
        "Z3",
        talia::symbolic::solver::discover().is_ok(),
        "z3_sees_ordinary_and_indexed_flattened_models_when_available",
    ) {
        return;
    }
    for fixture in [
        "tests/fixtures/instances/two_cells.tal",
        "tests/fixtures/instances/indexed_cells_range.tal",
        "tests/fixtures/instances/module_types.tal",
        "tests/fixtures/instances/indexed_module_types.tal",
        "tests/fixtures/instances/generic_equal.tal",
        "tests/fixtures/instances/same_name_coexists.tal",
    ] {
        let output = check(fixture, "symbolic", &["--length", "3"]);
        let text = output_text(&output);
        assert!(output.status.success(), "{text}");
        assert!(text.contains("\"actual\":\"BoundedHolds\""), "{text}");
        assert!(!text.contains("ToolError"), "{text}");
    }
}
