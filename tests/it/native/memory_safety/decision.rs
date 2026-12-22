#![cfg(unix)]

use super::{TempRoot, engine_lock};
use serde_json::Value;
use std::{fs, process::Command};

const WIDE: &str = "tests/fixtures/observe/spill_wide.tal";
const ENTRY: u64 = 512;

const HEAP_ROWS: [&str; 2] = ["--disable-opt", "row-slabs"];

fn decision(path: &[&str], fingerprint: bool, spill_at: u64) -> (Value, Value) {
    let root = TempRoot::new();
    let log = root.0.join("decision.jsonl");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", WIDE, "--engine", "native", "--workers", "1"])
        .args(["--memory-limit", "4096", "--timeout", "120", "--json"])
        .args(path)
        .arg(if fingerprint {
            "--fingerprint"
        } else {
            "--exact"
        })
        .arg("--engine-log")
        .arg(&log)
        .env("XDG_CACHE_HOME", &root.0)
        .env("TALIA_TEST_SPILL_AT_STATES", spill_at.to_string())
        .output()
        .unwrap();
    let text = fs::read_to_string(&log)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)));
    let events: Vec<Value> = text
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .collect();
    let spills: Vec<_> = events
        .iter()
        .enumerate()
        .filter(|(_, event)| event["event"] == "spill")
        .collect();
    assert_eq!(
        spills.len(),
        1,
        "{path:?}: the run did not spill one time\n{text}"
    );
    let memory = |event: &&Value| event["event"] == "memory";
    let first = events.iter().find(memory).unwrap().clone();
    let at = events[..spills[0].0].iter().rfind(memory).unwrap().clone();
    (first, at)
}

fn field(event: &Value, key: &str) -> u64 {
    event[key]
        .as_u64()
        .unwrap_or_else(|| panic!("no {key}: {event}"))
}

fn assert_frontier(name: &str, first: &Value, at: &Value, blocks: u64, entries: u64) {
    let block = field(first, "frontier") - 24;
    assert!(block > 2900, "{name}: {first}");
    let frontier = field(at, "frontier");
    assert!(
        frontier >= blocks * block,
        "{name}: the decision counts {frontier} bytes of frontier, under {blocks} blocks of \
         {block} bytes: {at}"
    );
    assert!(
        frontier <= blocks * block + entries * ENTRY,
        "{name}: the decision counts {frontier} bytes of frontier, over {blocks} blocks of \
         {block} bytes and {entries} entries: {at}"
    );
}

#[test]
fn the_ordered_spill_decision_counts_the_frontier_of_its_level() {
    let _guard = engine_lock();
    for (fingerprint, blocks) in [(true, 800), (false, 601)] {
        let name = format!("ordered, fingerprint {fingerprint}");
        let path = [
            "--deterministic",
            HEAP_ROWS[0],
            HEAP_ROWS[1],
            "--disable-opt",
            "seen-disk",
        ];
        let (first, at) = decision(&path, fingerprint, 601);
        assert_eq!(field(&at, "states"), 601, "{name}: {at}");
        assert_frontier(&name, &first, &at, blocks, 800);
    }
}

#[test]
fn the_worker_spill_decision_counts_the_next_frontier() {
    let _guard = engine_lock();
    for fingerprint in [true, false] {
        let name = format!("worker, fingerprint {fingerprint}");
        let (first, at) = decision(&HEAP_ROWS, fingerprint, 2);
        assert_eq!(field(&at, "states"), 401, "{name}: {at}");
        assert_frontier(&name, &first, &at, 400, 400);
    }
}

#[test]
fn the_worker_spill_decision_counts_slab_rows() {
    let _guard = engine_lock();
    for fingerprint in [true, false] {
        let name = format!("worker, slabs, fingerprint {fingerprint}");
        let (heap_first, _) = decision(&HEAP_ROWS, fingerprint, 2);
        let block = field(&heap_first, "frontier") - 24;
        assert!(block > 2900, "{name}: {heap_first}");
        let (_, at) = decision(&[], fingerprint, 2);
        assert_eq!(field(&at, "states"), 401, "{name}: {at}");
        let slabs = field(&at, "slabs");
        assert!(slabs > 0, "{name}: no slab at the decision: {at}");
        let frontier = field(&at, "frontier");
        assert!(
            frontier + slabs * (256 << 10) >= 400 * block,
            "{name}: frontier {frontier} and {slabs} slabs under 400 blocks of {block} bytes: {at}"
        );
    }
}
