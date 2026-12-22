use super::*;

#[test]
fn native_and_tlc_agree_on_sum() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "native_and_tlc_agree_on_sum",
    ) {
        return;
    }
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/parity/native-map-sum.tal",
            "--engine",
            "parity",
            "--timeout",
            "30",
        ])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{text}");
    assert!(text.contains("(tlc and native agree)"), "{text}");
    assert!(
        text.contains("correct holds") && text.contains("finished is reachable"),
        "{text}"
    );
}

#[test]
fn nested_refinement_keeps_its_sum_support_module() {
    let abstract_source = r#"
state values: Map(Int, Int)
init { values = {0: -1} }
step { next {} }
invariant correct { map.sum_on(values, {0}) == -1 }
spec abstract_spec {}
"#;
    let main_source = include_str!("../../../fixtures/modules/mapped_functions_sum/main.tal")
        .replace("invariant mapped_total { abstracted.total == -1 }", "");
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        ("abstract.tal".into(), abstract_source.into()),
        ("main.tal".into(), main_source),
    ]))
    .unwrap();
    let project = modules::load(&provider, "main.tal").unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let compiled = backend::compile(&checked, "Model").unwrap();
    assert!(
        compiled
            .artifacts
            .modules
            .iter()
            .any(|(name, _)| name == "Functions")
    );
    assert_eq!(
        compiled
            .artifacts
            .modules
            .iter()
            .filter(|(name, _)| name == "Functions")
            .count(),
        1
    );
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "nested_refinement_keeps_its_sum_support_module",
    ) {
        return;
    }
    let report = trace::check(
        &compiled.artifacts,
        &compiled.source,
        &checked,
        Duration::from_secs(30),
        false,
    )
    .unwrap();
    assert!(report.jobs.iter().all(|job| job.matched), "{report:#?}");
}

#[test]
fn absent_key_in_a_sum_or_fold_ends_the_scenario_on_both_engines() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "absent_key_in_a_sum_or_fold_ends_the_scenario_on_both_engines",
    ) {
        return;
    }
    for (file, place) in [
        (
            "tests/fixtures/parity/absent-key-map-sum-on.tal",
            "tests/fixtures/parity/absent-key-map-sum-on.tal:6:19",
        ),
        (
            "tests/fixtures/parity/absent-key-functions-sum-on.tal",
            "talia:functions:24:3",
        ),
        (
            "tests/fixtures/parity/absent-key-fold-function-on.tal",
            "tests/fixtures/parity/absent-key-fold-function-on.tal:7:19",
        ),
        (
            "tests/fixtures/parity/absent-key-fold-op-ignores-value.tal",
            "tests/fixtures/parity/absent-key-fold-op-ignores-value.tal:8:19",
        ),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args([
                "check",
                file,
                "--engine",
                "parity",
                "--json",
                "--workers",
                "1",
            ])
            .args(["--timeout", "60"])
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        let first = stdout.lines().next().unwrap_or_default();
        let report: serde_json::Value = serde_json::from_str(first).unwrap_or_else(|error| {
            panic!(
                "{file}: {error}: {stdout}{}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
        assert_eq!(
            report["comparison"]["engines_disagree_count"], 0,
            "{file}: {report:#}"
        );
        let jobs = report["jobs"].as_array().unwrap();
        for engine in ["native", "tlc"] {
            assert_eq!(
                jobs.iter().filter(|job| job["engine"] == engine).count(),
                2,
                "{file}: the types job and the invariant on {engine}: {report:#}"
            );
        }
        let error = format!("Talia {place}: map lookup key is absent");
        for job in jobs {
            assert_eq!(job["actual"], "ToolError", "{file}: {job:#}");
            assert_eq!(job["error"], error.as_str(), "{file}: {job:#}");
        }
    }
}

#[test]
fn absent_key_with_an_op_that_ignores_the_value_follows_entry_12() {
    let test = "absent_key_with_an_op_that_ignores_the_value_follows_entry_12";
    if support::skip_without("Java/TLC", trace::discover().is_ok(), test) {
        return;
    }
    let file = "tests/fixtures/parity/absent-key-fold-op-ignores-value.tal";
    let run = |strict: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
        command.args(["check", file, "--engine", "tlc", "--json", "--workers", "1"]);
        command.args(["--timeout", "60", "--memory-limit", "4000"]);
        if strict {
            command.arg("--strict-tla");
        }
        let output = command.output().unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        let first = stdout.lines().next().unwrap_or_default().to_string();
        serde_json::from_str::<serde_json::Value>(&first)
            .unwrap_or_else(|error| panic!("{file}: {error}: {stdout}"))
    };
    let default = run(false);
    let jobs = default["jobs"].as_array().unwrap();
    assert_eq!(jobs.len(), 2, "{default:#}");
    assert!(
        jobs.iter().all(|job| job["actual"] == "Holds"),
        "{default:#}"
    );
    let warnings = default["warnings"].as_array().unwrap();
    assert!(
        warnings
            .iter()
            .any(|warning| warning["kind"] == "unread_argument"),
        "{default:#}"
    );
    let strict = run(true);
    let error = format!("Talia {file}:8:19: map lookup key is absent");
    for job in strict["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "ToolError", "{strict:#}");
        assert_eq!(job["error"], error.as_str(), "{strict:#}");
    }
}
