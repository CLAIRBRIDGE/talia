use super::{check_with, events, scratch};
use serde_json::Value;

fn number(value: &Value, field: &str) -> u64 {
    value[field]
        .as_u64()
        .unwrap_or_else(|| panic!("missing {field}: {value}"))
}

#[test]
fn ordered_frontier_split_reconciles_at_one_and_four_workers() {
    let folder = scratch("ordered-frontier-split");
    let model = "tests/fixtures/batch-publication/edges.tal";
    for workers in ["1", "4"] {
        let args = [
            "--workers",
            workers,
            "--memory-limit",
            "2048",
            "--no-assumption-check",
            "--disable-opt",
            "seen-disk",
        ];
        let settings = [
            ("TALIA_TEST_EXPANSION_BATCH_SOURCES", "2"),
            ("TALIA_TEST_PUBLICATION_EDGE_THRESHOLD", "1"),
            ("TALIA_TEST_SPILL_AT_STATES", "33"),
        ];
        let plain = check_with(&folder, model, &args, &[], &settings);
        let path = folder.join(format!("split-{workers}.jsonl"));
        let name = path.to_string_lossy();
        let observed = check_with(&folder, model, &args, &["--engine-log", &name], &settings);
        assert_eq!(plain.status.code(), observed.status.code());
        assert_eq!(plain.stdout, observed.stdout);
        assert_eq!(plain.stderr, observed.stderr);
        let events = events(&path);
        assert_eq!(events["spill"].len(), 1);
        let mut expanded = false;
        let mut candidates = false;
        let mut next = false;
        let mut pending = false;
        let mut prepared = false;
        for event in &events["memory"] {
            assert_eq!(event["arena_allocated"], event["arena"]);
            let split = &event["ordered_frontier"];
            if split.is_null() {
                continue;
            }
            let current_bytes = number(split, "current_encoding_bytes");
            let expanded_bytes = number(split, "expanded_encoding_bytes");
            let waiting_bytes = number(split, "waiting_encoding_bytes");
            assert_eq!(current_bytes, expanded_bytes + waiting_bytes, "{event}");
            assert_eq!(
                number(split, "current_count"),
                number(split, "expanded_count") + number(split, "waiting_count"),
                "{event}"
            );
            assert!(number(split, "active_source_count") <= number(split, "waiting_count"));
            assert!(number(split, "active_source_encoding_bytes") <= waiting_bytes);
            assert!(number(split, "source_map_bytes") >= number(split, "source_map_capacity"));
            assert_eq!(
                number(split, "released_count"),
                number(split, "expanded_count"),
                "{event}"
            );
            assert_eq!(
                expanded_bytes,
                24 * number(split, "expanded_count"),
                "{event}"
            );
            expanded |= number(split, "expanded_count") > 0;
            let next_bytes = number(split, "next_encoding_bytes");
            let candidate_bytes = number(split, "candidate_accounted_bytes");
            let pending_bytes = number(split, "publication_pending_bytes");
            assert_eq!(
                number(event, "frontier"),
                current_bytes + next_bytes + candidate_bytes + pending_bytes,
                "{event}"
            );
            assert!(number(split, "current_count") <= number(split, "current_capacity"));
            assert!(number(split, "next_count") <= number(split, "next_capacity"));
            assert!(number(split, "prepared_count") <= number(split, "prepared_capacity"));
            assert!(number(split, "candidate_decoded_bytes") <= candidate_bytes);
            candidates |= number(split, "candidate_count") > 0;
            next |= number(split, "next_count") > 0;
            pending |= pending_bytes > 0;
            prepared |= number(split, "prepared_count") > 0;
        }
        assert!(
            expanded && candidates && next && pending,
            "{workers}: split samples did not cover publication"
        );
        assert!(workers == "1" || prepared, "no prepared staging observed");
        for event in events.get("arena_collection").into_iter().flatten() {
            assert!(number(event, "after") <= number(event, "before"), "{event}");
        }
    }
    std::fs::remove_dir_all(folder).unwrap();
}
