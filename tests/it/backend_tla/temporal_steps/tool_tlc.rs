use super::*;

#[test]
fn native_and_tlc_agree_on_outcomes_and_state_counts() {
    for fixture in FIXTURES {
        let native = run(
            fixture,
            &["--engine", "native", "--json", "--no-assumption-check"],
        );
        assert!(native.status.success(), "{fixture}: {}", text(&native));
        let tlc = run(
            fixture,
            &[
                "--engine",
                "tlc",
                "--json",
                "--no-assumption-check",
                "--timeout",
                "120",
            ],
        );
        if support::skip_without(
            "Java/TLC",
            tlc.status.success() || !text(&tlc).contains("cannot run Java/TLC"),
            "native_and_tlc_agree_on_outcomes_and_state_counts",
        ) {
            return;
        }
        assert!(tlc.status.success(), "{fixture}: {}", text(&tlc));
        let native = outcomes(&native);
        let tlc = outcomes(&tlc);
        assert_eq!(
            native.keys().collect::<Vec<_>>(),
            tlc.keys().collect::<Vec<_>>()
        );
        for (key, (actual, states)) in &native {
            let (tlc_actual, tlc_states) = &tlc[key];
            assert_eq!(actual, tlc_actual, "{fixture}: {key:?}");
            if !key.0.starts_with("quotient") && actual == "Holds" {
                assert_eq!(states, tlc_states, "{fixture}: {key:?}");
            }
        }
        let both = run(
            fixture,
            &[
                "--engine",
                "parity",
                "--json",
                "--no-assumption-check",
                "--timeout",
                "120",
            ],
        );
        let report = text(&both);
        assert!(both.status.success(), "{fixture}: {report}");
        assert!(report.contains("\"engines_disagree\":[]"), "{report}");
    }
}

#[test]
fn a_tautology_holds_with_its_reason_on_native_and_tlc() {
    let fixture = "tests/fixtures/contracts/local_empty_types.tal";
    let native = run(fixture, &["--engine", "native"]);
    let native_text = text(&native);
    assert!(native.status.success(), "{native_text}");
    assert!(
        native_text.contains("✓ vacuous_future holds"),
        "{native_text}"
    );
    assert!(
        native_text.contains(&format!("  {}\n", talia::trace::TAUTOLOGY_LINE)),
        "{native_text}"
    );
    let tlc = run(fixture, &["--engine", "tlc", "--json"]);
    let tlc_text = text(&tlc);
    if support::skip_without(
        "Java/TLC",
        !tlc_text.contains("cannot run Java/TLC"),
        "a_tautology_holds_with_its_reason_on_native_and_tlc",
    ) {
        return;
    }
    assert!(tlc.status.success(), "{tlc_text}");
    let report: serde_json::Value = serde_json::from_slice(&tlc.stdout).unwrap();
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "vacuous_future")
        .unwrap();
    assert_eq!(job["actual"], "Holds", "{tlc_text}");
    assert_eq!(job["reason"], talia::trace::TAUTOLOGY_REASON, "{tlc_text}");
    let both = run(fixture, &["--engine", "parity"]);
    assert!(both.status.success(), "{}", text(&both));
}
