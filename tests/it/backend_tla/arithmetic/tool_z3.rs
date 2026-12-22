use super::*;

#[test]
fn arithmetic_and_nested_writes_hold_on_z3_when_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "arithmetic_and_nested_writes_hold_on_z3_when_available",
    ) {
        return;
    }
    let (checked, compilation) = compile(MODEL);
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        3,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn zero_power_zero_is_located_on_z3_when_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "zero_power_zero_is_located_on_z3_when_available",
    ) {
        return;
    }
    let (checked, compilation) = compile(zero_power_source());
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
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
fn dynamic_power_reports_each_symbolic_engine_limit() {
    let source = "state exponent: 0..2\ninit { exponent = 0 }\nstep { next { exponent' = exponent + 1 } }\ninvariant power { 2 ^ exponent >= 1 }\nspec main {}\n";
    let checked = check::check(parser::parse("dynamic-power.tal", source).unwrap()).unwrap();
    let error = match backend::compile_apalache(&checked, "Model", Some(1)) {
        Ok(_) => panic!("dynamic exponent unexpectedly compiled for Apalache"),
        Err(error) => error,
    };
    assert_eq!(
        error.message,
        "power with a non-constant exponent is not supported on the Apalache engine yet"
    );

    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        report.jobs[0]
            .error
            .as_deref()
            .is_some_and(|error| error.contains(
                "power with a non-constant exponent is not supported on the symbolic engine (Z3) yet"
            )),
        "{report:#?}"
    );
}

#[test]
fn apalache_checks_power_exponents_at_function_calls() {
    let model = |power: &str, exponent: &str| {
        let text = format!(
            "fn power(x: Int) -> Int {{ {power} }}\n\
             fn forward(ignored: Int, x: Int) -> Int {{ power(x) }}\n\
             state n: 0..3\ninit {{ n = 0 }}\nstep {{ next {{ n' = n }} }}\n\
             invariant ok {{ forward(n, {exponent}) >= 1 }}\n\
             spec main {{ allow Deadlock }}\n"
        );
        check::check(parser::parse("power-call.tal", &text).unwrap()).unwrap()
    };
    for power in ["2 ^ x", "int.pow(2, x)"] {
        let dynamic = model(power, "n");
        let error = match backend::compile_apalache(&dynamic, "Model", Some(1)) {
            Ok(_) => panic!("{power}: a state-dependent exponent reached through calls compiled"),
            Err(error) => error,
        };
        assert_eq!(
            error.message,
            "power with a non-constant exponent is not supported on the Apalache engine yet"
        );
        assert_eq!(error.span.line, 1);
        backend::compile(&dynamic, "Model").unwrap();
        let constant = model(power, "3");
        backend::compile_apalache(&constant, "Model", Some(1)).unwrap();
    }
}
