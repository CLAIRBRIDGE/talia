use super::differences;

const MODELS: &[&str] = &[
    "tests/fixtures/symmetry/multi-orbit.tal",
    "tests/fixtures/symmetry/paxos-shaped.tal",
    "tests/fixtures/symmetry/plain-orbit-wrong.tal",
    "tests/fixtures/symmetry/temporal-fairness.tal",
    "tests/fixtures/temporal_steps/symmetric.tal",
    "tests/fixtures/parity/native-symmetry-stutter.tal",
    "tests/fixtures/contracts/echo_parent_option.tal",
    "tests/fixtures/meaning/pick_enums.tal",
    "tests/fixtures/growth/a7_symmetry.tal",
];

#[test]
fn symmetry_prune_changes_no_result() {
    let switch = ["symmetry-prune"];
    let mut wrong = differences(
        MODELS,
        &switch,
        &["--engine", "native", "--workers", "1"],
        true,
    );
    for workers in ["4", "8"] {
        let ordered = [
            "--engine",
            "native",
            "--workers",
            workers,
            "--deterministic",
        ];
        wrong.extend(differences(MODELS, &switch, &ordered, true));
        let arrival = ["--engine", "native", "--workers", workers];
        wrong.extend(differences(MODELS, &switch, &arrival, false));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
