use super::*;

#[test]
fn fixed_keys_tlc_reports_out_of_domain_errors() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "fixed_keys_tlc_reports_out_of_domain_errors",
    ) {
        return;
    }
    for (body, message) in [
        (
            "next { flags'[9] = True }",
            "indexed update is outside the fixed domain",
        ),
        ("require flags[9]\nnext {}", "map lookup key is absent"),
    ] {
        let source = format!(
            "const nodes = 0..2\nstate flags[nodes]: Bool\ninit {{ flags = {{i in nodes |-> False}} }}\nstep {{ {body} }}\ninvariant okay {{ True }}\nspec main {{}}\n"
        );
        let checked = check::check(parser::parse("fixed-keys.tal", &source).unwrap()).unwrap();
        let compiled = backend::compile(&checked, "Model").unwrap();
        let report = trace::check(
            &compiled.artifacts,
            &compiled.source,
            &checked,
            Duration::from_secs(30),
            false,
        )
        .unwrap();
        assert!(!report.jobs.is_empty());
        assert!(
            report.jobs.iter().any(|job| job
                .error
                .as_ref()
                .is_some_and(|error| error.contains(message))),
            "{report:#?}"
        );
    }
}
