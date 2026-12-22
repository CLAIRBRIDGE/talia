use super::*;
use std::process::Command;

#[test]
fn filtered_list_extrema_keep_a_parseable_fold_domain_on_tlc_and_parity() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "filtered_list_extrema_keep_a_parseable_fold_domain_on_tlc_and_parity",
    ) {
        return;
    }
    let file = std::env::temp_dir().join(format!("talia-list-extrema-{}.tal", std::process::id()));
    let mut failures = Vec::new();
    for (op, answer) in [("max", 1), ("min", 0)] {
        for (initial, expected) in [(0, "Holds"), (2, "ToolError")] {
            let message = format!("list.{op} requires a non-empty list");
            let fold = |input| format!("list.{op}([i in [0, 1] | i >= {input}])");
            let at_x = fold("x");
            let at_v = fold("v");
            let cases = [
                (
                    "lambda",
                    format!(
                        "fn apply(f: fn(Int) -> Int, a: Int) -> Int {{ f(a) }}\n\
                         invariant p {{ apply(fn(v) {{ {at_v} }}, x) == {answer} }}"
                    ),
                ),
                (
                    "step invariant",
                    format!("invariant p {{ {at_x} >= 0 && x' != x }}"),
                ),
                (
                    "always",
                    format!("temporal p {{ always {{ {at_x} == {answer} }} }}"),
                ),
                (
                    "eventually",
                    format!("temporal p {{ eventually {{ {at_x} == {answer} }} }}"),
                ),
            ];
            for (place, property) in cases {
                let next = if place == "step invariant" {
                    "x' = 1 - x"
                } else {
                    ""
                };
                std::fs::write(
                    &file,
                    format!(
                        "state x: Int\ninit {{ x = {initial} }}\nstep {{ next {{ {next} }} }}\n\
                         {property}\nspec main {{}}\n"
                    ),
                )
                .unwrap();
                for engine in ["tlc", "parity"] {
                    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
                        .arg("check")
                        .arg(&file)
                        .args(["--engine", engine, "--json", "--workers", "1"])
                        .args(["--memory-limit", "4000", "--timeout", "30"])
                        .output()
                        .unwrap();
                    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
                        .unwrap_or_else(|error| {
                            panic!("{place}, {op}, {initial}, {engine}: {error}: {output:?}")
                        });
                    let jobs = report["jobs"].as_array().unwrap();
                    let legs: &[&str] = if engine == "parity" {
                        &["tlc", "native"]
                    } else {
                        &["tlc"]
                    };
                    let correct = legs.iter().all(|leg| {
                        let mut jobs = jobs.iter().filter(|job| job["engine"] == *leg);
                        let error = jobs
                            .clone()
                            .filter_map(|job| job["error"].as_str())
                            .any(|error| error.ends_with(&message));
                        jobs.any(|job| job["property"] == "p" && job["actual"] == expected)
                            && error == (initial == 2)
                    });
                    let disagrees = engine == "parity"
                        && report["comparison"]["engines_disagree"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .any(|job| initial == 0 || job["property"] != "<structural>");
                    if !correct || output.status.success() != (initial == 0) || disagrees {
                        failures.push(format!("{place}, {op}, {initial}, {engine}: {report}"));
                    }
                }
            }
        }
    }
    std::fs::remove_file(file).unwrap();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn seven_element_permutations_hold_without_tlc_stack_overflow() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "seven_element_permutations_hold_without_tlc_stack_overflow",
    ) {
        return;
    }
    let declarations = parse_file("tests/fixtures/parity/p23-permutations-seven.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    let property = report
        .jobs
        .iter()
        .find(|job| job.property == "all_permutations")
        .unwrap();
    assert_eq!(property.actual, trace::Actual::Holds, "{report:#?}");
    assert_eq!(property.states, Some(1));
}

#[test]
fn unprefixed_library_calls_match_prefixed_calls_on_tlc_when_available() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "unprefixed_library_calls_match_prefixed_calls_on_tlc_when_available",
    ) {
        return;
    }
    let declarations = parse_file("tests/fixtures/contracts/unprefixed_library.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds),
        "{report:#?}"
    );
}

#[test]
fn list_comprehensions_agree_with_tlc_when_available() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "list_comprehensions_agree_with_tlc_when_available",
    ) {
        return;
    }
    let declarations = parse_file("tests/fixtures/contracts/list_comprehensions.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let tlc = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    for (native, tlc) in native.jobs.iter().zip(&tlc.jobs) {
        assert_eq!(native.property, tlc.property);
        assert_eq!(native.actual, tlc.actual, "{}", native.property);
    }
}

#[test]
fn core_list_functions_agree_with_tlc_when_available() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "core_list_functions_agree_with_tlc_when_available",
    ) {
        return;
    }
    let declarations = parse_file("tests/fixtures/contracts/list_functions.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let tlc = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    for (native, tlc) in native.jobs.iter().zip(&tlc.jobs) {
        assert_eq!(native.property, tlc.property);
        assert_eq!(native.actual, tlc.actual, "{}", native.property);
    }
}

#[test]
fn ordered_collection_functions_agree_with_tlc_when_available() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "ordered_collection_functions_agree_with_tlc_when_available",
    ) {
        return;
    }
    for path in [
        "tests/fixtures/contracts/ordered_collections.tal",
        "tests/fixtures/contracts/ordered_composites.tal",
        "tests/fixtures/contracts/ordered_nested.tal",
        "tests/fixtures/contracts/ordered_tuples.tal",
    ] {
        let declarations = parse_file(path);
        let checked = check::check(declarations).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let tlc = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        for (native, tlc) in native.jobs.iter().zip(&tlc.jobs) {
            assert_eq!(native.property, tlc.property);
            assert_eq!(
                native.actual, tlc.actual,
                "{path}: {}: {tlc:#?}",
                native.property
            );
        }
    }
}

#[test]
fn dependent_map_domains_agree_with_tlc_when_available() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "dependent_map_domains_agree_with_tlc_when_available",
    ) {
        return;
    }
    for (path, jobs) in [
        ("tests/fixtures/contracts/dependent_map_domains.tal", 8),
        ("tests/fixtures/contracts/dependent_map_lookup.tal", 3),
    ] {
        let declarations = parse_file(path);
        let checked = check::check(declarations).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let tlc = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(60),
            false,
        )
        .unwrap();
        assert_eq!(native.jobs.len(), jobs, "{path}");
        assert_eq!(tlc.jobs.len(), jobs, "{path}");
        for (native, tlc) in native.jobs.iter().zip(&tlc.jobs) {
            assert_eq!(native.property, tlc.property);
            let expected = if native.property == "filled" {
                trace::Actual::Witness
            } else {
                trace::Actual::Holds
            };
            assert_eq!(native.actual, expected, "{path}: {}", native.property);
            assert_eq!(
                tlc.actual, expected,
                "{path}: {}: {tlc:#?}",
                native.property
            );
        }
    }
}

#[test]
fn constant_false_eventually_is_a_counterexample_on_tlc_when_available() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "constant_false_eventually_is_a_counterexample_on_tlc_when_available",
    ) {
        return;
    }
    let declarations = parse_file("tests/fixtures/parity/constant-false-eventually.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let tlc = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(60),
        false,
    )
    .unwrap();
    for (property, expected) in [
        ("pos", trace::Actual::Holds),
        ("neg", trace::Actual::Counterexample),
    ] {
        let native = native
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        let tlc = tlc
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        assert_eq!(native.actual, expected, "{property}: {native:#?}");
        assert_eq!(tlc.actual, expected, "{property}: {tlc:#?}");
        assert_eq!(native.trace.is_some(), tlc.trace.is_some(), "{property}");
    }
}
