use super::*;

const WIDE: &str = "tests/fixtures/level_disk/grid_wide.tal";

#[test]
fn a_level_on_disk_ends_with_a_trim_that_a_switch_turns_off() {
    let moved = [
        ("TALIA_TEST_SPILL_AT_STATES", "300"),
        ("TALIA_TEST_SEEN_AT_STATES", "600"),
        ("TALIA_TEST_MEMORY_WATCH_LIMIT_MB", "4096"),
        ("--memory-limit", "64"),
    ];
    let count = |run: &Run| {
        run.events("trim")
            .iter()
            .filter(|event| event["cause"] == "level_end")
            .count()
    };
    let args = ["--workers", "2", "--fingerprint", "--max-states", "6000"];
    let on = run(WIDE, &args, &moved);
    assert!(!on.events("seen_move").is_empty(), "no move");
    if cfg!(all(
        feature = "native",
        target_os = "linux",
        target_env = "gnu"
    )) {
        assert!(count(&on) >= 2, "{} level-end trims", count(&on));
    } else {
        assert_eq!(count(&on), 0, "level-end trim requires glibc");
    }
    let mut off_args = args.to_vec();
    off_args.extend(["--disable-opt", "join-trim"]);
    let off = run(WIDE, &off_args, &moved);
    assert!(
        !off.events("seen_move").is_empty(),
        "the disabled run did not move"
    );
    assert_eq!(count(&off), 0);
    assert_eq!(
        on.report["jobs"][0]["actual"],
        off.report["jobs"][0]["actual"]
    );
    let ram = run(WIDE, &args, &[]);
    assert_eq!(count(&ram), 0, "a search in memory trims at no level end");
}
