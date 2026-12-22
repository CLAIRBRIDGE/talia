use super::*;

#[test]
fn design_fixtures_agree_between_engines_when_tlc_is_available() {
    let fixtures = [
        "tests/fixtures/enabled/coffee-can.tal",
        "tests/fixtures/enabled/yoyo.tal",
        "tests/fixtures/enabled/spanning-tree.tal",
        "tests/fixtures/enabled/multi-car-elevator.tal",
        "tests/fixtures/enabled/guard-forms.tal",
    ];
    let run = |engine: &str, fixture: &str| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
        command.args([
            "check",
            fixture,
            "--engine",
            engine,
            "--json",
            "--timeout",
            "60",
            "--no-assumption-check",
        ]);
        if engine == "tlc" {
            command.env("TALIA_TEST_TLC_ENABLED", "1");
        }
        command.output().unwrap()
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
            .collect::<BTreeMap<_, _>>()
    };
    let native = fixtures
        .iter()
        .map(|fixture| {
            let output = run("native", fixture);
            assert!(
                output.status.success(),
                "{fixture}: {}",
                output_text(&output)
            );
            (*fixture, outcomes(&output))
        })
        .collect::<BTreeMap<_, _>>();
    for fixture in fixtures {
        let tlc = run("tlc", fixture);
        let unavailable = {
            let text = output_text(&tlc);
            text.contains("cannot run Java/TLC")
                || text.contains("Java not found")
                || text.contains("TLC jar not found")
                || text.contains("TLC jar checksum mismatch")
                || text.contains("Operation not permitted")
        };
        if support::skip_without(
            "Java/TLC",
            tlc.status.success() || !unavailable,
            "design_fixtures_agree_between_engines_when_tlc_is_available",
        ) {
            return;
        }
        assert!(tlc.status.success(), "{fixture}: {}", output_text(&tlc));
        assert_eq!(native[fixture], outcomes(&tlc), "{fixture}");
    }
}
