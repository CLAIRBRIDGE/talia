use super::*;

#[test]
fn arithmetic_and_nested_writes_hold_on_apalache_when_available() {
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "arithmetic_and_nested_writes_hold_on_apalache_when_available",
    ) {
        return;
    }
    let checked = check::check(parser::parse("arithmetic.tal", MODEL).unwrap()).unwrap();
    let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    let report = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        3,
        Duration::from_secs(120),
    )
    .unwrap();
    assert!(
        report.jobs.iter().all(|job| matches!(
            job.actual,
            trace::Actual::BoundedHolds | trace::Actual::Holds
        )),
        "{report:#?}"
    );
}

#[test]
fn zero_power_zero_is_located_on_apalache_when_available() {
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "zero_power_zero_is_located_on_apalache_when_available",
    ) {
        return;
    }
    let checked =
        check::check(parser::parse("arithmetic.tal", zero_power_source()).unwrap()).unwrap();
    let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    let report = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        1,
        Duration::from_secs(120),
    )
    .unwrap();
    assert_eq!(
        report.jobs[0].actual,
        trace::Actual::ToolError,
        "{report:#?}"
    );
    let error = report.jobs[0].error.as_deref().unwrap();
    assert!(error.contains("arithmetic.tal:2:16"), "{error}");
    assert!(error.contains("0 ^ 0 is undefined"), "{error}");
}

#[test]
fn state_dependent_runtime_errors_are_located_on_apalache_when_available() {
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "state_dependent_runtime_errors_are_located_on_apalache_when_available",
    ) {
        return;
    }
    for (name, expression, expected) in [
        ("power", "value ^ 0", "0 ^ 0 is undefined"),
        ("modulo", "1 % value", "modulo requires a positive divisor"),
        (
            "division",
            "1 // value",
            "division requires a positive divisor",
        ),
    ] {
        let source = format!(
            "state value: 0..1\ninit {{ value = 0 }}\nstep {{ next {{}} }}\ninvariant {name} {{ {expression} == 1 }}\nspec main {{}}\n"
        );
        let checked =
            check::check(parser::parse("state-runtime-error.tal", &source).unwrap()).unwrap();
        let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
        let report = trace::check_apalache(
            &compilation.artifacts,
            &checked,
            1,
            Duration::from_secs(120),
        )
        .unwrap();
        let job = report.jobs.iter().find(|job| job.property == name).unwrap();
        assert_eq!(job.actual, trace::Actual::ToolError, "{name}: {report:#?}");
        let error = job.error.as_deref().unwrap();
        assert!(error.contains("state-runtime-error.tal:4"), "{error}");
        assert!(error.contains(expected), "{error}");
    }
}
