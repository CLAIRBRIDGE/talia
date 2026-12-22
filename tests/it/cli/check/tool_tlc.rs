use super::*;

#[test]
fn simple_fair_reports_the_assumption_it_depends_on_when_tlc_is_available() {
    let output = check_assumptions(&["examples/public/drafts/simple-fair.tal"]);
    let output_text = text(&output);
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !unavailable(&output),
        "simple_fair_reports_the_assumption_it_depends_on_when_tlc_is_available",
    ) {
        return;
    }
    assert!(output.status.success(), "{output_text}");
    assert!(
        output_text.contains("holds only because of fair worker_progress"),
        "{output_text}"
    );
}

#[test]
fn generic_functions_agree_between_native_and_tlc_when_available() {
    let run = |engine: &str, fixture: &str| {
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .args([
                "check",
                fixture,
                "--engine",
                engine,
                "--json",
                "--timeout",
                "60",
                "--no-assumption-check",
            ])
            .output()
            .unwrap()
    };
    let outcomes = |output: &Output| {
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|job| {
                (
                    job["property"].as_str().unwrap().to_string(),
                    job["actual"].as_str().unwrap().to_string(),
                )
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let fixtures = [
        "tests/compiler/fixtures/valid/generic-functions.tal",
        "tests/compiler/fixtures/valid/generic-recursion.tal",
        "tests/compiler/fixtures/valid/higher-order-functions.tal",
        "tests/fixtures/contracts/parameterized_options.tal",
        "tests/fixtures/contracts/echo_parent_option.tal",
    ];
    let native = fixtures
        .iter()
        .map(|fixture| {
            let output = run("native", fixture);
            assert!(output.status.success(), "{}: {}", fixture, text(&output));
            (*fixture, outcomes(&output))
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    for fixture in fixtures {
        let tlc = run("tlc", fixture);
        if support::skip_without(
            "Java/TLC",
            tlc.status.success() || !unavailable(&tlc),
            "generic_functions_agree_between_native_and_tlc_when_available",
        ) {
            return;
        }
        assert!(tlc.status.success(), "{}: {}", fixture, text(&tlc));
        assert_eq!(native[fixture], outcomes(&tlc), "{fixture}");
    }
}

#[test]
fn port_parity_regressions_agree_between_native_and_tlc_when_available() {
    for fixture in [
        "tests/fixtures/parity/p3-recursive-assume.tal",
        "tests/fixtures/parity/p4-list-fold-domain.tal",
        "tests/fixtures/parity/p4-set-fold-domain.tal",
        "tests/fixtures/parity/p7-guarded-fairness.tal",
        "tests/fixtures/parity/p10-empty-dependent-step.tal",
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args([
                "check",
                fixture,
                "--engine",
                "parity",
                "--json",
                "--timeout",
                "60",
                "--no-assumption-check",
            ])
            .output()
            .unwrap();
        if support::skip_without(
            "Java/TLC",
            output.status.success() || !unavailable(&output),
            "port_parity_regressions_agree_between_native_and_tlc_when_available",
        ) {
            return;
        }
        assert!(output.status.success(), "{fixture}: {}", text(&output));
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(
            report["comparison"]["engines_disagree_count"], 0,
            "{fixture}"
        );
    }
}

#[test]
fn native_check_decodes_simple_and_jugs_when_tlc_is_available() {
    let jugs = check(&["examples/public/drafts/jugs-execution.tal"]);
    let jugs_text = text(&jugs);
    if support::skip_without(
        "Java/TLC",
        jugs.status.success() || !unavailable(&jugs),
        "native_check_decodes_simple_and_jugs_when_tlc_is_available",
    ) {
        return;
    }
    assert!(jugs.status.success(), "{jugs_text}");
    assert!(jugs_text.contains("four_gallons"), "{jugs_text}");
    assert!(jugs_text.contains("fill_big"), "{jugs_text}");
    assert!(jugs_text.contains("pour_big_into_small"), "{jugs_text}");

    let simple = check(&["examples/public/drafts/simple-execution.tal"]);
    let simple_text = text(&simple);
    assert!(simple.status.success(), "{simple_text}");
    let two_workers = simple_text
        .split("simple-execution.tal, spec main, scenario two_workers: ")
        .nth(1)
        .unwrap_or_else(|| panic!("{simple_text}"));
    assert!(
        two_workers.contains("✓ everyone_eventually_finishes has a counterexample"),
        "{simple_text}"
    );
    assert!(
        simple_text.contains("↺ stutters forever") || simple_text.contains("↺ loops to step"),
        "{simple_text}"
    );
    for value in ["Publish", "Observe", "Done"] {
        assert!(
            simple_text.contains(value),
            "missing {value}: {simple_text}"
        );
    }
}

#[test]
fn native_check_exercises_fairness_env_warnings_and_deadlock_when_tlc_is_available() {
    for fixture in ["fairness_scope", "strong_fairness", "env_fairness"] {
        let output = check(&[&format!("tests/fixtures/contracts/{fixture}.tal")]);
        if support::skip_without(
            "Java/TLC",
            output.status.success() || !unavailable(&output),
            "native_check_exercises_fairness_env_warnings_and_deadlock_when_tlc_is_available",
        ) {
            return;
        }
        assert!(output.status.success(), "{}", text(&output));
    }

    let env = check(&["tests/fixtures/contracts/env_fairness.tal"]);
    let env_text = text(&env);
    assert!(env_text.contains("warning:"), "{env_text}");
    assert!(env_text.contains("env action deliver"), "{env_text}");

    let deadlock = check(&["tests/fixtures/contracts/deadlock.tal"]);
    if support::skip_without(
        "Java/TLC",
        deadlock.status.success() || !unavailable(&deadlock),
        "native_check_exercises_fairness_env_warnings_and_deadlock_when_tlc_is_available",
    ) {
        return;
    }
    let deadlock_text = text(&deadlock);
    assert!(deadlock.status.success(), "{deadlock_text}");
    assert!(
        deadlock_text.contains("valid_phase reaches a deadlock"),
        "{deadlock_text}"
    );

    let simple = check(&["examples/public/drafts/simple-fair.tal"]);
    if support::skip_without(
        "Java/TLC",
        simple.status.success() || !unavailable(&simple),
        "native_check_exercises_fairness_env_warnings_and_deadlock_when_tlc_is_available",
    ) {
        return;
    }
    let simple_text = text(&simple);
    for scenario in ["two_workers", "three_workers", "five_workers"] {
        let section = simple_text
            .split(&format!("spec fair_main, scenario {scenario}: "))
            .nth(1)
            .and_then(|rest| rest.split("simple-fair.tal, spec").next())
            .unwrap_or_else(|| panic!("{scenario}: {simple_text}"));
        for property in [
            "everyone_eventually_finishes",
            "completion_has_a_witness",
            "consistent_progress",
        ] {
            assert!(
                section.contains(&format!("✓ {property} holds")),
                "{scenario} {property}: {simple_text}"
            );
        }
    }
}

#[test]
fn native_check_exercises_sets_scenario_values_and_allowed_deadlock_when_tlc_is_available() {
    for fixture in [
        "set_library",
        "scenario_parameters",
        "allow_deadlock",
        "spec_expectations",
        "int_range_tuple_map",
    ] {
        let output = check(&[&format!("tests/fixtures/contracts/{fixture}.tal")]);
        if support::skip_without(
            "Java/TLC",
            output.status.success() || !unavailable(&output),
            "native_check_exercises_sets_scenario_values_and_allowed_deadlock_when_tlc_is_available",
        ) {
            return;
        }
        assert!(output.status.success(), "{fixture}: {}", text(&output));
    }
}

#[test]
fn tlc_and_native_agree_on_a_selected_scenario_job_when_tlc_is_available() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/parameterized_branches.tal",
            "--scenario",
            "pair",
            "--property",
            "two_seen",
            "--engine",
            "parity",
            "--json",
            "--timeout",
            "60",
        ])
        .output()
        .unwrap();
    let output_text = text(&output);
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !unavailable(&output),
        "tlc_and_native_agree_on_a_selected_scenario_job_when_tlc_is_available",
    ) {
        return;
    }
    assert!(output.status.success(), "{output_text}");
    assert!(
        output_text.contains("\"selected\":1,\"total\":12"),
        "{output_text}"
    );
    for engine in ["tlc", "native"] {
        assert!(
            output_text.contains(&format!("\"engine\":\"{engine}\"")),
            "{engine}: {output_text}"
        );
    }
    assert_eq!(output_text.matches("\"actual\":\"Witness\"").count(), 2);
    assert_eq!(
        output_text
            .matches("\"name\":\"mark\",\"arguments\":[{\"name\":\"id\"")
            .count(),
        4,
        "{output_text}"
    );
    assert!(!output_text.contains("$bound"), "{output_text}");
}

#[test]
fn tlc_and_native_agree_when_a_fairness_subset_changes_the_result() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/spec_clauses.tal",
            "--engine",
            "parity",
            "--json",
            "--timeout",
            "60",
        ])
        .output()
        .unwrap();
    let output_text = text(&output);
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !unavailable(&output),
        "tlc_and_native_agree_when_a_fairness_subset_changes_the_result",
    ) {
        return;
    }
    assert!(output.status.success(), "{output_text}");
    for scenario in ["full", "subset"] {
        assert_eq!(
            output_text
                .matches(&format!(
                    "\"scenario\":\"{scenario}\",\"spec\":\"{scenario}\""
                ))
                .count(),
            4,
            "{output_text}"
        );
    }
    assert_eq!(
        output_text.matches("\"actual\":\"Counterexample\"").count(),
        2,
        "{output_text}"
    );
    assert_eq!(
        output_text.matches("\"actual\":\"Holds\"").count(),
        6,
        "{output_text}"
    );
}

#[test]
fn tlc_traces_show_empty_maps_and_inserted_keys_when_tlc_is_available() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/dynamic_map_growth.tal",
            "--engine",
            "tlc",
            "--property",
            "both",
            "--timeout",
            "60",
        ])
        .output()
        .unwrap();
    let output_text = text(&output);
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !unavailable(&output),
        "tlc_traces_show_empty_maps_and_inserted_keys_when_tlc_is_available",
    ) {
        return;
    }
    assert!(output.status.success(), "{output_text}");
    for expected in [
        "empty_set: {}",
        "empty_map: {:}",
        "grown: {:}",
        "empty_list: []",
        "grow(0)",
        "grown[0]: False",
    ] {
        assert!(output_text.contains(expected), "{expected}: {output_text}");
    }
}

#[test]
fn tlc_and_native_agree_on_every_fairness_report_job_when_tlc_is_available() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/fairness_report.tal",
            "--engine",
            "parity",
            "--timeout",
            "60",
        ])
        .output()
        .unwrap();
    let output_text = text(&output);
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !unavailable(&output),
        "tlc_and_native_agree_on_every_fairness_report_job_when_tlc_is_available",
    ) {
        return;
    }
    assert!(output.status.success(), "{output_text}");
    assert!(
        output_text.contains("covers env action toggle"),
        "{output_text}"
    );
    assert!(
        output_text.contains("the repeating loop takes toggle"),
        "{output_text}"
    );
    assert!(
        output_text.contains("only strong fair take would rule this run out"),
        "{output_text}"
    );
    assert!(
        output_text.contains("holds only because of strong fair take"),
        "{output_text}"
    );
}
