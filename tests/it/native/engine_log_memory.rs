use super::{Line, legacy_value, number, same};
use serde_json::Value;

const SLAB_BYTES: u64 = 256 << 10;

const NEW_CHARGES: &[&str] = &[
    "fairness_adjacency",
    "label_payload",
    "stopped_sets",
    "properties",
    "graph_metadata",
    "visited_fixed",
    "liveness_files",
    "slab_bytes",
];

fn initial_memory(lines: &[Value]) -> Option<(&Value, &Value)> {
    let initial = lines.iter().position(|line| line["event"] == "initial")?;
    let start = &lines[initial];
    let memory = lines[initial + 1..]
        .iter()
        .find(|line| line["event"] != "spill_decision")?;
    (memory["event"] == "memory"
        && memory["sample"] == "periodic"
        && memory["scenario"] == start["scenario"]
        && memory["states"] == start["states"])
        .then_some((start, memory))
}

#[test]
fn initial_memory_pair_does_not_fall_through_to_an_unrelated_sample() {
    use serde_json::json;
    let start = json!({"event": "initial", "scenario": "s", "states": 1});
    let memory = json!({"event": "memory", "sample": "periodic", "scenario": "s", "states": 1});
    assert_eq!(
        initial_memory(&[start.clone(), memory.clone()]).unwrap().1,
        &memory
    );
    for (key, value) in [
        ("event", json!("search")),
        ("sample", json!("explicit")),
        ("scenario", json!("other")),
        ("states", json!(2)),
    ] {
        let mut unrelated = memory.clone();
        unrelated[key] = value;
        assert!(initial_memory(&[start.clone(), unrelated, memory.clone()]).is_none());
    }
    let decision = json!({"event": "spill_decision", "states": 1});
    assert_eq!(
        initial_memory(&[start.clone(), decision.clone(), memory.clone()])
            .unwrap()
            .1,
        &memory
    );
    let other = json!({"event": "search_route"});
    assert!(initial_memory(&[start.clone(), other, memory.clone()]).is_none());
}

pub(super) fn assert_initial_pair(case: &str, old: &[Line], lines: &[Value]) {
    let mut archived = old.iter();
    let (_, old_initial) = archived.find(|(name, _)| name == "initial").unwrap();
    let (name, old_memory) = archived.next().unwrap();
    assert_eq!(name, "memory", "{case}");
    assert_eq!(
        legacy_value(old_initial, "states"),
        legacy_value(old_memory, "states"),
    );
    let (initial, memory) = initial_memory(lines)
        .unwrap_or_else(|| panic!("{case}: no periodic sample at the first initial spill check"));
    same(case, "initial", old_initial, initial, &[]);
    same(
        case,
        "memory",
        old_memory,
        memory,
        &["arena", "visited", "estimate"],
    );

    let old_arena: u64 = legacy_value(old_memory, "arena").parse().unwrap();
    let shard_mutex = std::mem::size_of::<std::sync::Mutex<u64>>() as u64 - 8;
    let legacy_mutex = 8;
    assert_eq!(
        number(memory, "arena"),
        old_arena + 64 * (16 + shard_mutex - legacy_mutex),
        "{case}: {memory}"
    );
    let (slots, shards) = if case == "ring4" {
        (6912, 1024)
    } else {
        (3, 1)
    };
    let old_visited: u64 = legacy_value(old_memory, "visited").parse().unwrap();
    let key_and_claim = old_visited - slots * 48;
    assert_eq!(
        number(memory, "visited"),
        key_and_claim + slots * 2 * (80 + 1) + shards * 32,
        "{case}: {memory}"
    );

    let old_estimate: u64 = legacy_value(old_memory, "estimate").parse().unwrap();
    let shared = (number(memory, "frontier") - number(memory, "states") * 24) * 2;
    assert_eq!(number(memory, "shared"), shared, "{case}: {memory}");
    let new_charges: u64 = NEW_CHARGES.iter().map(|key| number(memory, key)).sum();
    assert_eq!(
        number(memory, "estimate"),
        old_estimate
            + (number(memory, "arena") - old_arena)
            + (number(memory, "visited") - old_visited)
            + new_charges,
        "{case}: {memory}"
    );
}

pub(super) fn assert_charge(event: &Value) {
    let bytes: u64 = [
        "state_bytes",
        "state_table",
        "key_table",
        "parents",
        "adjacency",
        "edges",
        "edge_heap",
        "labels",
        "visited",
        "frontier",
        "arena",
    ]
    .into_iter()
    .chain(NEW_CHARGES.iter().copied())
    .map(|key| number(event, key))
    .sum();
    assert_eq!(
        number(event, "estimate"),
        bytes - number(event, "shared"),
        "{event}"
    );
    assert_eq!(
        number(event, "arena_allocated"),
        number(event, "arena"),
        "{event}"
    );
    assert_eq!(
        number(event, "slab_bytes"),
        number(event, "slabs") * SLAB_BYTES,
        "{event}"
    );
    assert!(number(event, "visited_fixed") > 0, "{event}");
    number(event, "resident");
}
