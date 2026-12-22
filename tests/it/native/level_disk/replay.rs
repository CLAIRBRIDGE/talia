use super::*;

#[test]
fn temporal_replay_refinement_on_disk() {
    let model = "tests/fixtures/refinement/replay-disk/model.tal";
    for mode in MODES {
        let mut args = vec!["--workers", "1"];
        args.extend(mode);
        let plain = run(model, &args, &[]);
        let disk = run(model, &args, &[("TALIA_TEST_SPILL_AT_STATES", "1"), CHUNK]);
        assert!(!disk.disk_levels.is_empty(), "{mode:?}: no disk levels");
        assert_eq!(results(&disk, true), results(&plain, true));
        let job = disk.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["actual"] == "Counterexample")
            .unwrap_or_else(|| panic!("{}", disk.report));
        assert_eq!(job["replay"]["checked"], true);
        assert_eq!(job["replay"]["path"], true);
        assert_eq!(job["replay"]["property"], true);
        assert_eq!(job["replay"]["fairness"], false);
    }
}
