use super::*;

#[test]
fn apalache_sees_instance_access_flattening_when_available() {
    if support::skip_without(
        "Apalache",
        talia::trace::discover_apalache().is_ok(),
        "apalache_sees_instance_access_flattening_when_available",
    ) {
        return;
    }
    for (fixture, _) in INSTANCE_ACCESS_FIXTURES {
        let output = check(fixture, "apalache", &["--length", "4", "--timeout", "60"]);
        let text = output_text(&output);
        assert!(output.status.success(), "{fixture}: {text}");
        assert!(text.contains("\"actual\":\"BoundedHolds\""), "{text}");
        assert!(!text.contains("ToolError"), "{text}");
    }
}

#[test]
fn apalache_sees_ordinary_and_indexed_flattened_models_when_available() {
    if support::skip_without(
        "Apalache",
        talia::trace::discover_apalache().is_ok(),
        "apalache_sees_ordinary_and_indexed_flattened_models_when_available",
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
        let output = check(fixture, "apalache", &["--length", "3", "--timeout", "60"]);
        let text = output_text(&output);
        assert!(output.status.success(), "{text}");
        assert!(text.contains("\"actual\":\"BoundedHolds\""), "{text}");
        assert!(!text.contains("ToolError"), "{text}");
    }
}
