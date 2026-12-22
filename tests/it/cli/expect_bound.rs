use std::process::Command;

mod tool_apalache;
mod tool_z3;

const THREE_STEPS: &str = "tests/fixtures/bounded/three_steps.tal";
const DEADLOCK_THREE: &str = "tests/fixtures/bounded/deadlock_three.tal";

fn check(
    model: &str,
    engine: &str,
    scenario: &str,
    length: usize,
) -> (Option<i32>, String, serde_json::Value) {
    let run = |json: bool| {
        let length = length.to_string();
        let mut arguments = vec![
            "check",
            model,
            "--engine",
            engine,
            "--scenario",
            scenario,
            "--length",
            &length,
            "--timeout",
            "120",
        ];
        if json {
            arguments.push("--json");
        }
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(&arguments)
            .output()
            .unwrap()
    };
    let text = run(false);
    let json = run(true);
    assert_eq!(text.status.code(), json.status.code(), "{text:?}\n{json:?}");
    let report = serde_json::from_slice(&json.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&json.stdout)));
    (
        text.status.code(),
        String::from_utf8_lossy(&text.stdout).into_owned(),
        report,
    )
}

fn job(report: &serde_json::Value, property: &str) -> (String, serde_json::Value) {
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no job {property}: {report}"));
    (
        job["actual"].as_str().unwrap().to_string(),
        job["matched"].clone(),
    )
}

fn three_steps(engine: &str) {
    let (code, text, report) = check(THREE_STEPS, engine, "fails", 2);
    assert_eq!(code, Some(1), "{text}");
    assert!(
        text.contains("✗ below_three: expected Counterexample, found none to length 2"),
        "{text}"
    );
    assert!(
        text.contains("✗ three: expected Witness, found none to length 2"),
        "{text}"
    );
    let bounded = serde_json::Value::Bool(false);
    assert_eq!(
        job(&report, "below_three"),
        ("BoundedHolds".into(), bounded.clone())
    );
    assert_eq!(
        job(&report, "three"),
        ("BoundedUnreachable".into(), bounded)
    );

    for length in [3, 4] {
        let (code, text, report) = check(THREE_STEPS, engine, "fails", length);
        assert_eq!(code, Some(0), "length {length}: {text}");
        assert!(
            text.contains("✓ below_three has a counterexample"),
            "{text}"
        );
        assert!(text.contains("✓ three is reachable"), "{text}");
        let found = serde_json::Value::Bool(true);
        assert_eq!(
            job(&report, "below_three"),
            ("Counterexample".into(), found.clone())
        );
        assert_eq!(job(&report, "three"), ("Witness".into(), found));
    }

    let (code, text, report) = check(THREE_STEPS, engine, "holds", 2);
    assert_eq!(code, Some(0), "{text}");
    assert!(
        text.contains("• in_range: bounded to length 2: no violation"),
        "{text}"
    );
    assert_eq!(
        job(&report, "in_range"),
        ("BoundedHolds".into(), serde_json::Value::Null)
    );
}
