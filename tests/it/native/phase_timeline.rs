use serde_json::Value;
use std::process::Command;

const MODEL: &str = "tests/fixtures/observe/spill_revisit.tal";
const LEVEL: u64 = 1;
const CHUNK: u64 = 2;
const RUN: u64 = 5;
const W_EXPAND: u64 = 30;
const W_PARK: u64 = 34;

#[test]
fn the_spans_cover_the_level_loop_and_the_workers() {
    let folder = std::env::temp_dir().join(format!("talia-phase-timeline-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    let log = folder.join("engine.jsonl");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            MODEL,
            "--json",
            "--timeout",
            "120",
            "--workers",
            "4",
        ])
        .args(["--fingerprint", "--memory-limit", "256", "--engine-log"])
        .arg(&log)
        .arg("--engine-log-counters")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("XDG_CACHE_HOME", folder.join("cache"))
        .env("TALIA_TEST_SPILL_AT_STATES", "200")
        .env("TALIA_TEST_SEEN_AT_STATES", "400")
        .output()
        .unwrap();
    assert!(output.status.code().is_some(), "{output:?}");
    let events: Vec<Value> = std::fs::read_to_string(&log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let rows: Vec<[u64; 5]> = events
        .iter()
        .filter(|event| event["event"] == "phase_spans")
        .flat_map(|event| event["rows"].as_array().unwrap().iter())
        .map(|row| std::array::from_fn(|i| row[i].as_u64().unwrap()))
        .collect();
    let count = |kind| rows.iter().filter(|row| row[0] == kind).count();
    let levels = events
        .iter()
        .filter(|event| event["event"] == "level")
        .count();
    assert!(
        count(LEVEL) > 0 && count(LEVEL) == levels,
        "levels: {} spans, {levels} events",
        count(LEVEL)
    );
    assert!(count(CHUNK) > 0, "the run did not reach the disk path");
    assert!(count(RUN) > 0 && count(W_EXPAND) > 0 && count(W_PARK) > 0);
    let mut level: Vec<_> = rows.iter().filter(|row| row[0] == LEVEL).collect();
    level.sort_by_key(|row| row[2]);
    let (first, last) = (level[0][2], level.last().unwrap()[3]);
    let covered: u64 = level.iter().map(|row| row[3] - row[2]).sum();
    assert!(level.windows(2).all(|pair| pair[0][3] <= pair[1][2]));
    assert!(
        covered * 100 >= (last - first) * 95,
        "level spans cover {covered} of {}",
        last - first
    );
    let who: std::collections::BTreeSet<u64> = rows
        .iter()
        .filter(|row| row[1] > 0)
        .map(|row| row[1])
        .collect();
    assert!(!who.is_empty());
    for worker in who {
        let own: Vec<_> = rows.iter().filter(|row| row[1] == worker).collect();
        let life = own.iter().map(|row| row[3]).max().unwrap()
            - own.iter().map(|row| row[2]).min().unwrap();
        let busy: u64 = own.iter().map(|row| row[3] - row[2]).sum();
        assert!(
            busy * 100 >= life * 90,
            "worker {worker}: spans cover {busy} of {life}"
        );
    }
}
