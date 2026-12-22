use super::*;

#[test]
fn oversized_prefix_counter_uses_the_winning_logical_parent() {
    let model = "tests/fixtures/seen_disk/filter_reverse_parents.tal";
    let r = run(
        model,
        &["--fingerprint", "--workers", "2", "--engine-log-counters"],
        &[
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "3"),
            ("TALIA_TEST_LEVEL_CHUNK", "2"),
            ("--seen-filter-entries", "512"),
            ("--disable-opt", "recent-cache"),
            ("TALIA_TEST_SEEN_FAULT", "reverse-filter-parents"),
        ],
    );
    assert_eq!(r.code, Some(0), "{}", r.report);
    let raced = r.events("forced_parent_finished");
    assert_eq!(raced.len(), 2);
    assert_eq!(raced[0]["owner"], serde_json::json!([1, 1]));
    assert_eq!(raced[1]["owner"], serde_json::json!([0, 0]));
    assert_eq!(raced[0]["ticket"], raced[1]["ticket"]);
    let joins = r.events("filter_join");
    let oversized: Vec<_> = joins
        .iter()
        .filter(|e| e["reason"] == "batch_limit")
        .collect();
    assert_eq!(oversized.len(), 1);
    let event = oversized[0];
    assert_eq!(event["pending_new"], 2);
    assert_eq!(event["committed"], 0);
    assert_eq!(
        event["oversized_prefix"],
        serde_json::json!({
            "first_unresolved":[0,1],"before_cutoff":1,"before_cutoff_by_first_claimant":0,
            "other_blocker":null,"eligible":1,"next_distinct_unresolved":null,"additional_after_first":1,
            "additional_after_1_2_4_8":[1,1,1,1],"distinct_maybes_capped_at_9":1
        })
    );
    eprintln!("oversized mixed chunk: {event}");
}

#[test]
fn looking_past_one_maybe_skips_its_duplicate_but_not_the_next_key() {
    let model = "tests/fixtures/seen_disk/filter_distinct_maybes.tal";
    let run = run(
        model,
        &["--workers", "2", "--fingerprint", "--engine-log-counters"],
        &[
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("--disable-opt", "recent-cache"),
            ("TALIA_TEST_SEEN_AT_STATES", "3"),
            ("TALIA_TEST_LEVEL_CHUNK", "2"),
            ("--seen-filter-entries", "512"),
            ("TALIA_TEST_SEEN_FAULT", "reverse-filter-parents"),
        ],
    );
    assert_eq!(run.code, Some(0), "{}", run.report);
    let events = run.events("filter_join");
    let rows: Vec<_> = events
        .iter()
        .filter(|e| e["reason"] == "batch_limit")
        .collect();
    assert_eq!(rows.len(), 1);
    let e = rows[0];
    let p = &e["oversized_prefix"];
    assert_eq!(e["pending_new"], 4);
    assert_eq!(e["candidates"], 7);
    assert_eq!(p["first_unresolved"], serde_json::json!([0, 1]));
    assert_eq!(p["next_distinct_unresolved"], serde_json::json!([1, 3]));
    assert_eq!(p["before_cutoff_by_first_claimant"], 0);
    assert_eq!(p["eligible"], 1);
    assert_eq!(p["additional_after_first"], 2);
    assert_eq!(p["distinct_maybes_capped_at_9"], 2);
    assert_eq!(
        p["additional_after_1_2_4_8"],
        serde_json::json!([2, 3, 3, 3])
    );
    assert_eq!(e["committed"], 0);
    eprintln!("oversized mixed chunk, first Maybe resolved hypothetically: {e}");
}

#[test]
fn join_log_counts_the_claims_blocked_by_each_first_guard() {
    for (name, size, expected) in [
        (
            "filter_two_parents",
            "4",
            vec![("batch_limit", 257, 257, 0)],
        ),
        (
            "filter_cross_chunk",
            "2",
            vec![
                ("first_unresolved", 2, 1, 1),
                ("earlier_chunk_unresolved", 1, 1, 0),
            ],
        ),
    ] {
        let mut settings = vec![
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "2"),
            ("TALIA_TEST_LEVEL_CHUNK", size),
            ("--seen-filter-entries", "512"),
        ];
        if name == "filter_cross_chunk" {
            settings.push(("TALIA_TEST_SEEN_FAULT", "discovery-force-maybe:2"));
        } else {
            settings.push(("TALIA_TEST_SEEN_FAULT", "reverse-filter-parents"));
        }
        let disk = run(
            &format!("tests/fixtures/seen_disk/{name}.tal"),
            &["--workers", "2", "--fingerprint"],
            &settings,
        );
        assert_eq!(disk.code, Some(0), "{}", disk.report);
        if name == "filter_two_parents" {
            let completed = disk.events("forced_parent_finished");
            assert_eq!(completed.len(), 2);
            assert_eq!(completed[0]["owner"], serde_json::json!([1, 0]));
            assert_eq!(completed[1]["owner"], serde_json::json!([0, 0]));
            assert_eq!(completed[0]["ticket"], completed[1]["ticket"]);
        }
        let mut actual = Vec::new();
        for event in disk.events("filter_join") {
            let n = event["candidates"].as_u64().unwrap();
            let committed = event["committed"].as_u64().unwrap();
            assert_eq!(n, committed + event["not_committed"].as_u64().unwrap());
            assert!(event["ms"].as_f64().unwrap() >= 0.);
            if n != 0 {
                actual.push((
                    event["reason"].as_str().unwrap(),
                    n,
                    event["pending_new"].as_u64().unwrap(),
                    committed,
                ));
            }
        }
        assert_eq!(actual, expected);
        eprintln!("{name} (reason, candidates, pending new, committed): {actual:?}");
    }
}
