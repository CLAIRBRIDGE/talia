#![cfg(unix)]

use super::{TempRoot, engine_lock};
use serde_json::Value;
use std::{fs, path::Path, process::Command};

const CHAIN: &str = "tests/fixtures/observe/spill_chain.tal";
const GRID: &str = "tests/fixtures/observe/spill_grid.tal";
const PER_STATE: u64 = 24 + 8 + 48 + 24;
const BLOCK_HEADER: u64 = 16;
const SHARDS: u64 = 1024;

fn memory_events(model: &str, states: u64, mode: &str, name: &str) -> Vec<Value> {
    let root = TempRoot::new();
    let log = root.0.join(format!("{name}.jsonl"));
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", model, "--engine", "native", "--workers", "1"])
        .args(["--disable-opt", "row-slabs"])
        .args(["--memory-limit", "4096", "--timeout", "120", "--json"])
        .args(["--max-states", &states.to_string(), mode])
        .args(super::super::incremental_encoding_args(&[mode]))
        .arg("--engine-log")
        .arg(&log)
        .env("XDG_CACHE_HOME", &root.0)
        .env("TALIA_TEST_SPILL_AT_STATES", "1000000000000")
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{model}: {error}\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    assert!(
        report["jobs"].as_array().unwrap().iter().any(|job| {
            job["incomplete"]["budget"] == "max_states" && job["incomplete"]["states"] == states
        }),
        "{model}: {report}"
    );
    let parts =
        mode == "--fingerprint" && !super::super::incremental_encoding_disabled_for_fixture();
    let mut warnings = report["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|warning| warning["kind"] == "fingerprint_collision");
    if mode == "--exact" {
        assert!(warnings.next().is_none(), "{model}: {report}");
    } else {
        let warning = warnings.next().expect("one fingerprint collision warning");
        assert!(warnings.next().is_none(), "{model}: {report}");
        assert_eq!(field(warning, "states"), states, "{warning}");
        let risks = warning["uncovered_risks"].as_array().unwrap();
        assert!(risks.iter().any(|risk| risk == "incomplete_search"));
        assert!(risks.iter().any(|risk| risk == "first_divergence"));
        let blocks = field(warning, "polyval_blocks");
        if parts {
            assert_eq!(warning["fingerprint_algorithm"], "polyval_fields");
            assert!(blocks > 0, "{warning}");
        } else {
            assert_eq!(warning["fingerprint_algorithm"], "polyval_bytes");
            assert_eq!(blocks, field(warning, "max_state_bytes").div_ceil(16) + 1);
        }
        for key in ["examined_keys", "classification_keys", "probability"] {
            assert!(warning.get(key).is_none(), "{key}: {warning}");
        }
        let pairs = states as f64 * states.saturating_sub(1) as f64 / 2.0;
        let expected = (pairs * blocks as f64 / 2f64.powi(128)).min(1.0);
        let bound = warning["reference_bound"].as_f64().unwrap();
        assert!((bound - expected).abs() <= expected * 1e-12, "{warning}");
    }
    let text = fs::read_to_string(Path::new(&log)).unwrap_or_else(|error| {
        panic!(
            "{model}: no engine log: {error}\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let mut events = Vec::new();
    let mut incremental_successors = 0;
    for line in text.lines() {
        let event: Value = serde_json::from_str(line).unwrap();
        match event["event"].as_str() {
            Some("memory") => events.push(event),
            Some("incremental_encoding") => incremental_successors += field(&event, "successors"),
            _ => {}
        }
    }
    assert_eq!(incremental_successors > 0, parts, "{model}: {report}");
    assert!(
        events.len() >= 2,
        "{model}: the log has the event at the first state and the event at the end\n{text}"
    );
    assert!(!text.contains("\"event\":\"spill\""), "{model}: {text}");
    events
}

fn field(event: &Value, key: &str) -> u64 {
    event[key]
        .as_u64()
        .unwrap_or_else(|| panic!("no {key}: {event}"))
}

fn assert_ratio(model: &str, end: &Value, held: u64, percent: u64) {
    let estimate = field(end, "estimate");
    assert!(
        estimate >= held,
        "{model}: the estimate {estimate} is under the {held} bytes held: {end}"
    );
    assert!(
        estimate * 100 <= held * percent,
        "{model}: the estimate {estimate} is over {percent}% of the {held} bytes held: {end}"
    );
}

fn assert_resident_owners(end: &Value, row_width: u64, visited: u64, exact_shard_arrays: u64) {
    let states = field(end, "states");
    let capacity = states.next_power_of_two();
    assert_eq!(field(end, "state_table"), capacity * row_width, "{end}");
    assert_eq!(field(end, "parents"), capacity * 8, "{end}");
    assert_eq!(field(end, "visited"), visited, "{end}");
    for owner in [
        "key_table",
        "frontier",
        "adjacency",
        "edges",
        "edge_heap",
        "liveness_files",
        "slabs",
        "peak_slabs",
        "shared",
    ] {
        assert_eq!(field(end, owner), 0, "{owner}: {end}");
    }
    let charged = capacity * (row_width + 8)
        + visited
        + exact_shard_arrays
        + field(end, "state_bytes")
        + field(end, "arena")
        + field(end, "labels");
    let estimate = field(end, "estimate");
    assert!(
        (charged..=charged + 2048).contains(&estimate),
        "estimate {estimate}, columns/visited/arena/labels {charged}: {end}"
    );
}

#[test]
fn the_estimate_counts_the_block_of_a_large_row_one_time() {
    let _guard = engine_lock();
    const STATES: u64 = 3000;
    let events = memory_events(CHAIN, STATES, "--exact", "chain");
    let end = events.last().unwrap();
    assert_eq!(field(end, "states"), STATES, "{end}");
    let blocks = field(end, "state_bytes") - STATES * 24;
    assert!(blocks >= STATES * 2942, "{end}");
    assert_eq!(field(end, "shared"), blocks, "{end}");
    let held = blocks + STATES * (BLOCK_HEADER + PER_STATE);
    assert_ratio(CHAIN, end, held, 115);

    let first = &events[0];
    assert_eq!(field(first, "states"), 1, "{first}");
    let block = field(first, "state_bytes") - 24;
    assert_eq!(field(first, "frontier"), 24 + block, "{first}");
    assert_eq!(field(first, "shared"), 2 * block, "{first}");
}

#[test]
fn the_estimate_of_small_rows_has_no_shared_block() {
    let _guard = engine_lock();
    const STATES: u64 = 20000;
    let events = memory_events(GRID, STATES, "--exact", "grid");
    let end = events.last().unwrap();
    assert_eq!(field(end, "states"), STATES, "{end}");
    assert_eq!(field(end, "state_bytes"), STATES * 24, "{end}");
    let tables = SHARDS * (32 * (80 + 1) + 16);
    let table_margin = SHARDS * ((2 * 28 - 32) * (80 + 1) + 16);
    let keys_and_claims = STATES * (24 + 24);
    let locked_shard = std::mem::size_of::<std::sync::Mutex<[u64; 12]>>() as u64;
    let exact_shard_arrays = SHARDS * (locked_shard + 8);
    assert_resident_owners(
        end,
        24,
        tables + table_margin + keys_and_claims,
        exact_shard_arrays,
    );
}

#[test]
fn the_estimate_of_fingerprint_states_has_no_shared_block() {
    let _guard = engine_lock();
    const STATES: u64 = 3000;
    let events = memory_events(CHAIN, STATES, "--fingerprint", "fingerprint");
    let end = events.last().unwrap();
    assert_eq!(field(end, "states"), STATES, "{end}");
    assert_eq!(field(end, "state_bytes"), 0, "{end}");
    let slots: u64 = if super::super::incremental_encoding_disabled_for_fixture() {
        583 * 4 + 441 * 16
    } else {
        640 * 4 + 384 * 16
    };
    assert_resident_owners(end, 16, SHARDS * 128 + slots * 16, 0);
}
