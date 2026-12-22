use super::*;

#[test]
#[ignore = "opt-in live TLC corpus differential: run with --ignored"]
fn live_both_engine_corpus_when_requested_and_tlc_is_available() {
    for entry in accepted_corpus() {
        let (_, compilation) =
            compile_entry(&entry).unwrap_or_else(|error| panic!("{entry}: {error}"));
        let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
        command.args([
            "check",
            &entry,
            "--engine",
            "parity",
            "--json",
            "--timeout",
            "60",
        ]);
        let output = command.output().unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        if crate::support::skip_when_denied(
            text.contains("Operation not permitted")
                || text.contains("cannot run Java/TLC")
                || text.contains("TLC jar not found"),
            "live TLC differential",
            &text,
        ) {
            return;
        }
        assert!(
            text.contains("\"engine\":\"tlc\"") && text.contains("\"engine\":\"native\""),
            "{entry}: {text}"
        );
        let report: serde_json::Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|error| panic!("{entry}: {error}: {text}"));
        let reports: Vec<_> = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|job| {
                (
                    job["actual"].as_str().unwrap().to_string(),
                    job["engine"].as_str().unwrap().to_string(),
                    job["states"].as_u64(),
                )
            })
            .collect();
        let cannot_check = |job: &talia::artifact::Job| {
            report["comparison"]["tlc_cannot_check"]
                .as_array()
                .is_some_and(|jobs| {
                    jobs.iter().any(|candidate| {
                        candidate["property"] == job.property.as_str()
                            && candidate["scenario"] == job.scenario.as_str()
                            && candidate["spec"] == job.spec.as_str()
                    })
                })
        };
        let count = compilation.artifacts.jobs.len();
        assert_eq!(reports.len(), count * 2, "{entry}: {text}");
        for (index, job) in compilation.artifacts.jobs.iter().enumerate() {
            let tlc = &reports[index];
            let native = &reports[index + count];
            assert_eq!(tlc.1, "tlc");
            assert_eq!(native.1, "native");
            if cannot_check(job) {
                continue;
            }
            assert_eq!(tlc.0, native.0, "{entry}: {}", job.name);
            if tlc.0 == "Holds" {
                assert_eq!(tlc.2, native.2, "{entry}: {}", job.name);
            }
        }
    }
}

#[test]
#[ignore = "opt-in live TLC differential: run with --ignored"]
fn live_tlc_fixed_domain_replacement_when_requested() {
    let file = "tests/fixtures/contracts/fixed_domain_replacement_violation.tal";
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            file,
            "--engine",
            "parity",
            "--json",
            "--timeout",
            "60",
        ])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if crate::support::skip_when_denied(
        text.contains("Operation not permitted")
            || text.contains("cannot run Java/TLC")
            || text.contains("TLC jar not found"),
        "live TLC fixed-domain differential",
        &text,
    ) {
        return;
    }
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| panic!("{error}: {text}"));
    let jobs = report["jobs"].as_array().unwrap();
    assert_eq!(jobs.len(), 4, "{text}");
    assert!(
        jobs.iter().all(|job| job["actual"] == "ToolError"),
        "{text}"
    );
    assert_eq!(report["comparison"]["engines_disagree_count"], 0, "{text}");
    assert_eq!(
        report["comparison"]["engines_disagree"]
            .as_array()
            .unwrap()
            .len(),
        0,
        "{text}"
    );
}

#[test]
#[ignore = "opt-in live TLC differential: run with --ignored"]
fn live_tlc_integer_width_contracts_when_requested() {
    for (fixture, tlc_errors, native_warning, native_error) in [
        (
            "integer_big_literal",
            &["TLC can't handle a number this big"][..],
            Some(("integer_big_literal.tal", 2, 17, 3_000_000_000_i64)),
            false,
        ),
        (
            "integer_big_scenario_parameter",
            &["For input string", "NumberFormatException"][..],
            Some((
                "integer_big_scenario_parameter.tal",
                6,
                36,
                3_000_000_000_i64,
            )),
            false,
        ),
        (
            "integer_add_overflow",
            &["Overflow when computing 2147483647+1"][..],
            Some(("integer_add_overflow.tal", 2, 16, 2_147_483_648_i64)),
            false,
        ),
        (
            "integer_multiply_overflow",
            &["Overflow when computing 50000*50000"][..],
            Some(("integer_multiply_overflow.tal", 2, 16, 2_500_000_000_i64)),
            false,
        ),
        (
            "integer_i64_overflow",
            &["Overflow when computing"][..],
            Some((
                "integer_i64_overflow.tal",
                2,
                16,
                4_611_686_014_132_420_609_i64,
            )),
            true,
        ),
        ("integer_max_boundary", &[][..], None, false),
    ] {
        let file = format!("tests/fixtures/contracts/{fixture}.tal");
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args([
                "check",
                &file,
                "--engine",
                "parity",
                "--json",
                "--timeout",
                "60",
            ])
            .output()
            .unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        if crate::support::skip_when_denied(
            text.contains("Operation not permitted")
                || text.contains("cannot run Java/TLC")
                || text.contains("TLC jar not found"),
            "live TLC integer differential",
            &text,
        ) {
            return;
        }
        assert!(
            text.contains("\"engine\":\"tlc\"") && text.contains("\"engine\":\"native\""),
            "{fixture}: {text}"
        );
        if let Some((file, line, column, value)) = native_warning {
            assert!(
                tlc_errors.iter().any(|error| text.contains(error)),
                "{fixture}: {text}"
            );
            assert!(text.contains("\"kind\":\"outside_tlc_range\""), "{text}");
            assert!(text.contains(&format!(
                "\"file\":\"tests/fixtures/contracts/{file}\",\"line\":{line},\"column\":{column}"
            )), "{fixture}: {text}");
            assert!(
                text.contains(&format!("\"value\":{value}")),
                "{fixture}: {text}"
            );
            assert!(text.contains("\"tlc_cannot_check_count\":1"), "{text}");
            if native_error {
                assert_eq!(
                    text.matches("\"actual\":\"ToolError\"").count(),
                    2,
                    "{text}"
                );
                assert!(
                    text.contains("integer exceeds the native engine's 64-bit range"),
                    "{text}"
                );
                assert!(!output.status.success(), "{fixture}: {text}");
            } else {
                assert_eq!(
                    text.matches("\"actual\":\"ToolError\"").count(),
                    1,
                    "{text}"
                );
                assert_eq!(text.matches("\"actual\":\"Holds\"").count(), 1, "{text}");
                assert!(output.status.success(), "{fixture}: {text}");
            }
        } else {
            assert_eq!(
                text.matches("\"actual\":\"Holds\"").count(),
                4,
                "{fixture}: {text}"
            );
            assert!(text.contains("\"tlc_cannot_check_count\":0"), "{text}");
            assert!(output.status.success(), "{fixture}: {text}");
        }
    }
}
