use super::*;

const INITIAL: &str = "tests/fixtures/seen_disk/recorded_before_move.tal";
const SUCCESSOR: &str = "tests/fixtures/seen_disk/successor_before_move.tal";

const CASES: [(&str, &str, &[&str]); 2] = [
    (INITIAL, "1", &["initial_checks"]),
    (SUCCESSOR, "19", &["initial_checks", "level:0", "level:1"]),
];

#[test]
fn a_violation_recorded_before_the_move_survives_a_fault_at_the_move() {
    for (model, spill, before) in CASES {
        let faulty = [
            ("TALIA_TEST_SPILL_AT_STATES", spill),
            CHUNK,
            ("TALIA_TEST_SEEN_AT_STATES", "24"),
            ("TALIA_TEST_SEEN_FAULT", "move-disk-limit:1"),
        ];
        for mode in ["--exact", "--fingerprint"] {
            let case = format!("{model} {mode}");
            let run = run(model, &["--workers", "1", mode], &faulty);
            let jobs = run.report["jobs"].as_array().unwrap();
            let job = |name: &str| jobs.iter().find(|job| job["property"] == name).unwrap();
            let failed = run
                .events
                .iter()
                .position(|event| event["event"] == "seen_move_failed")
                .unwrap_or_else(|| panic!("{case}: no seen_move_failed event"));
            for want in before {
                let at = run
                    .events
                    .iter()
                    .position(|event| match want.split_once(':') {
                        Some((name, level)) => {
                            event["event"] == name
                                && event["level"] == level.parse::<u64>().unwrap()
                        }
                        None => event["event"] == *want,
                    })
                    .unwrap_or_else(|| panic!("{case}: no {want} event"));
                assert!(at < failed, "{case}: {want} after the failed move");
            }
            assert_eq!(run.events("search_route")[0]["route"], "worker", "{case}");
            let invariant = job("small_i");
            assert_eq!(invariant["actual"], "Counterexample", "{case}: {invariant}");
            assert!(!invariant["trace"].is_null(), "{case}: {invariant}");
            assert_eq!(invariant["replay"]["checked"], true, "{case}: {invariant}");
            let liveness = job("live");
            assert_eq!(liveness["actual"], "ToolError", "{case}: {liveness}");
            assert!(
                liveness["error"]
                    .as_str()
                    .is_some_and(|error| error.contains("(test fault)")),
                "{case}: {liveness}"
            );
        }
    }
}
