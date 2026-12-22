use super::*;

#[test]
fn failed_confirmation_parent_keeps_only_the_mixed_join_prefix() {
    let disk = run(
        "tests/fixtures/seen_disk/filter_cross_chunk.tal",
        &["--fingerprint", "--workers", "2"],
        &[
            ("TALIA_TEST_PUBLICATION_ORDER", "1"),
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "4"),
            ("TALIA_TEST_LEVEL_CHUNK", "2"),
            ("--seen-filter-entries", "512"),
            ("TALIA_TEST_SEEN_FAULT", "discovery-force-maybe:2"),
            ("TALIA_TEST_FAIL_CONFIRM_PARENT_ID", "5"),
        ],
    );
    assert_eq!(disk.code, Some(1), "{}", disk.report);
    let job = disk.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|j| j["property"] == "avoids_last")
        .unwrap();
    assert_eq!(job["actual"], "ToolError");
    assert!(
        job["error"]
            .as_str()
            .unwrap()
            .contains("injected failure appending confirmation parent row")
    );
    assert!(job["trace"].is_null());
    let joins = disk.events("pending_chunk_published");
    assert_eq!(joins.len(), 1);
    assert_eq!(joins[0]["first_id"], 4);
    assert_eq!(joins[0]["stored"], 1);
    assert_eq!(joins[0]["first_unresolved"], serde_json::json!([0, 1]));
    let failed = disk.events("confirmation_parent_failed");
    assert_eq!(failed.len(), 1);
    let e = failed[0];
    assert_eq!(e["id"], 5);
    assert_eq!(e["state_rows"], 6);
    assert_eq!(e["parent_present"], false);
    assert_eq!(e["pinned"], false);
    assert_eq!(e["previous_transition_index"], 0);
    assert_eq!(e["previous_parent_present"], true);
    let stages: Vec<_> = disk
        .events
        .iter()
        .filter_map(|e| match e["event"].as_str()? {
            "observed_publication" if e["id"].as_u64()? >= 4 => {
                Some((e["path"].as_str()?, e["id"].as_u64()?))
            }
            "join_behind_unresolved_chunk" => Some(("blocked", e["state_rows"].as_u64()?)),
            "confirmation_parent_failed" => Some(("failed", e["id"].as_u64()?)),
            _ => None,
        })
        .collect();
    assert_eq!(stages, [("join", 4), ("blocked", 5), ("failed", 5)]);
    assert!(
        !disk
            .events
            .iter()
            .skip_while(|e| e["event"] != "confirmation_parent_failed")
            .any(|e| matches!(
                e["event"].as_str(),
                Some("confirm" | "seen_sweep" | "pending_chunk_published")
            ))
    );
    eprintln!("{stages:?}; {e}; verdict={}", job["actual"]);
}
