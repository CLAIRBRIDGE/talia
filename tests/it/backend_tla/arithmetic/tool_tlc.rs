use super::*;

#[test]
fn arithmetic_and_nested_writes_agree_with_tlc_when_available() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "arithmetic_and_nested_writes_agree_with_tlc_when_available",
    ) {
        return;
    }
    let (checked, compilation) = compile(MODEL);
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let tlc = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(90),
        false,
    )
    .unwrap();
    if support::skip_when_denied(
        tlc.jobs.iter().any(|job| {
            job.error
                .as_deref()
                .is_some_and(|error| error.contains("java.rmi.server.ExportException"))
        }),
        "arithmetic_and_nested_writes_agree_with_tlc_when_available",
        "sandbox denied the TLC RMI socket",
    ) {
        return;
    }
    for (native, tlc) in native.jobs.iter().zip(&tlc.jobs) {
        assert_eq!(
            tlc.actual, native.actual,
            "native={native:#?}\ntlc={tlc:#?}"
        );
        assert_eq!(
            tlc.states, native.states,
            "native={native:#?}\ntlc={tlc:#?}"
        );
    }
}

#[test]
fn zero_power_zero_is_located_on_tlc_when_available() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "zero_power_zero_is_located_on_tlc_when_available",
    ) {
        return;
    }
    let (checked, compilation) = compile(zero_power_source());
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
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
fn function_typed_module_parameter_runs_natively() {
    let files = BTreeMap::from([
        (
            "constraint.tal".to_string(),
            include_str!("../../../fixtures/instances/function_parameter/constraint.tal")
                .to_string(),
        ),
        (
            "main.tal".to_string(),
            include_str!("../../../fixtures/instances/function_parameter/main.tal").to_string(),
        ),
    ]);
    let provider = modules::FileMapProvider::new(files).unwrap();
    let project = modules::load(&provider, "main.tal").unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_eq!(report.jobs[0].actual, trace::Actual::Holds, "{report:#?}");
    assert!(
        report
            .jobs
            .iter()
            .any(|job| job.property == "callback_accepted" && job.actual == trace::Actual::Witness),
        "{report:#?}"
    );
    if !support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "function_typed_module_parameter_runs_natively",
    ) {
        let tlc = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(90),
            false,
        )
        .unwrap();
        if support::skip_when_denied(
            tlc.jobs.iter().any(|job| {
                job.error
                    .as_deref()
                    .is_some_and(|error| error.contains("java.rmi.server.ExportException"))
            }),
            "function_typed_module_parameter_runs_natively",
            "sandbox denied the TLC RMI socket",
        ) {
            return;
        }
        for (native, tlc) in report.jobs.iter().zip(&tlc.jobs) {
            assert_eq!(
                tlc.actual, native.actual,
                "native={native:#?}\ntlc={tlc:#?}"
            );
        }
    }
}
