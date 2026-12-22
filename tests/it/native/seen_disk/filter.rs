use super::*;

#[cfg(feature = "test-hooks")]
#[path = "filter_direct.rs"]
mod direct;

#[cfg(feature = "test-hooks")]
#[path = "filter_confirm_failure.rs"]
mod confirm_failure;

#[cfg(feature = "test-hooks")]
#[path = "filter_join_log.rs"]
mod join_log;

#[test]
fn state_limit_stops_confirmation_after_a_committed_cross_chunk_prefix() {
    let model = "tests/fixtures/seen_disk/filter_cross_chunk.tal";
    let probe = ("TALIA_TEST_PUBLICATION_ORDER", "1");
    let ram = run(
        model,
        &["--fingerprint", "--workers", "1", "--max-states", "6"],
        &[probe],
    );
    let disk = run(
        model,
        &["--fingerprint", "--workers", "2", "--max-states", "6"],
        &[
            probe,
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "4"),
            ("TALIA_TEST_LEVEL_CHUNK", "2"),
            ("--seen-filter-entries", "512"),
            ("TALIA_TEST_SEEN_FAULT", "discovery-force-maybe:2"),
        ],
    );
    let rows = |r: &Run| {
        r.events("observed_publication")
            .into_iter()
            .filter(|e| e["id"].as_u64().unwrap() >= 4)
            .map(|e| (e["id"].clone(), e["fp"].clone()))
            .collect::<Vec<_>>()
    };
    let stages: Vec<_> = disk
        .events("observed_publication")
        .into_iter()
        .filter(|e| e["id"].as_u64().unwrap() >= 4)
        .map(|e| (e["id"].as_u64().unwrap(), e["path"].as_str().unwrap()))
        .collect();
    assert_eq!(stages, [(4, "join"), (5, "confirm")]);
    assert_eq!(rows(&disk), rows(&ram));
    assert_eq!(
        disk.events("pending_chunk_published")[0]["first_unresolved"],
        serde_json::json!([0, 1])
    );
    assert_eq!(
        disk.events("join_behind_unresolved_chunk")[0]["state_rows"],
        5
    );
    assert_eq!(disk.events("confirm_stopped")[0]["phase"], "b");
    let plain_disk = run(
        model,
        &["--fingerprint", "--workers", "2", "--max-states", "6"],
        &[
            probe,
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "4"),
            ("TALIA_TEST_LEVEL_CHUNK", "2"),
        ],
    );
    for (label, r) in [
        ("filter on", &disk),
        ("filter off", &plain_disk),
        ("RAM", &ram),
    ] {
        let job = r.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|j| j["property"] == "avoids_last")
            .unwrap();
        eprintln!(
            "{label}: actual={}, states={}, transitions={}, reason={}, trace={}",
            job["actual"], job["states"], job["transitions"], job["reason"], job["trace"]
        );
        assert_eq!(job["states"], 6);
        assert_eq!(job["actual"], "NotChecked");
        assert_eq!(job["incomplete"]["budget"], "max_states");
        assert_eq!(job["reason"], "budget exhausted");
        assert!(job["trace"].is_null());
    }
    eprintln!("published: {stages:?}; ID 6 absent; confirmation stopped in phase B");
    assert_eq!(disk.code, ram.code);
    assert_eq!(actuals(&disk), actuals(&ram));
    assert_eq!(results(&disk, true), results(&plain_disk, true));
}

#[test]
fn unresolved_maybe_blocks_the_next_all_no_chunk_in_the_same_level() {
    let model = "tests/fixtures/seen_disk/filter_cross_chunk.tal";
    let probe = ("TALIA_TEST_PUBLICATION_ORDER", "1");
    let ram = run(model, &["--fingerprint", "--workers", "1"], &[probe]);
    let disk = run(
        model,
        &["--fingerprint", "--workers", "2"],
        &[
            probe,
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "4"),
            ("TALIA_TEST_LEVEL_CHUNK", "2"),
            ("--seen-filter-entries", "512"),
            ("TALIA_TEST_SEEN_FAULT", "discovery-force-maybe:2"),
        ],
    );
    assert_eq!(ram.code, Some(0), "{}", ram.report);
    assert_eq!(disk.report, ram.report);
    let job = disk.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|j| j["property"] == "avoids_last")
        .unwrap();
    assert_eq!(job["actual"], "Counterexample");
    assert_eq!(job["states"], 7);
    assert!(!job["trace"]["steps"].as_array().unwrap().is_empty());
    let joins = disk.events("pending_chunk_published");
    assert_eq!(joins.len(), 1);
    assert_eq!(joins[0]["stored"], 1);
    assert_eq!(joins[0]["first_id"], 4);
    assert_eq!(joins[0]["first_unresolved"], serde_json::json!([0, 1]));
    let blocked = disk.events("join_behind_unresolved_chunk");
    assert_eq!(blocked.len(), 1);
    let second = blocked[0];
    assert_eq!(second["level"], joins[0]["level"]);
    assert_eq!(second["earlier_candidates"], 1);
    assert_eq!(second["all_no"], true);
    assert_eq!(second["candidates"], 1);
    assert_eq!(second["first_new"], serde_json::json!([2, 0]));
    assert_eq!(second["state_rows"], 5);
    let publication = |r: &Run| {
        r.events("observed_publication")
            .into_iter()
            .filter(|e| e["id"].as_u64().unwrap() >= 4)
            .map(|e| (e["id"].clone(), e["fp"].clone()))
            .collect::<Vec<_>>()
    };
    let rows = publication(&disk);
    assert_eq!(rows.len(), 3);
    assert_eq!(rows, publication(&ram));
    let events: Vec<_> = disk
        .events
        .iter()
        .filter_map(|e| match e["event"].as_str()? {
            "observed_publication" if e["id"].as_u64()? >= 4 => {
                Some((e["path"].as_str()?, e["id"].as_u64()?))
            }
            "join_behind_unresolved_chunk" => Some(("blocked", e["state_rows"].as_u64()?)),
            _ => None,
        })
        .collect();
    assert_eq!(
        events,
        [("join", 4), ("blocked", 5), ("confirm", 5), ("confirm", 6)]
    );
    eprintln!(
        "level {}: first join published ID 4; second join: {}; publication: {events:?}; all three IDs and fingerprints match RAM",
        second["level"], second
    );
}

#[test]
fn mixed_prefix_uses_the_earlier_parent_when_the_later_worker_finishes_first() {
    let model = "tests/fixtures/seen_disk/filter_reverse_parents.tal";
    let ram = run(model, &["--fingerprint", "--workers", "1"], &[]);
    let disk = run(
        model,
        &["--fingerprint", "--workers", "2"],
        &[
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "3"),
            ("TALIA_TEST_LEVEL_CHUNK", "8"),
            ("--seen-filter-entries", "512"),
            ("--disable-opt", "recent-cache"),
            ("TALIA_TEST_SEEN_FAULT", "reverse-filter-parents"),
        ],
    );
    assert_eq!(ram.code, Some(0), "{}", ram.report);
    assert_eq!(disk.report, ram.report);
    let job = disk.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|j| j["property"] == "avoids_shared")
        .unwrap();
    assert_eq!(job["actual"], "Counterexample");
    assert_eq!(job["states"], 5);
    assert_eq!(job["transitions"], 7);
    let finished = disk.events("forced_parent_finished");
    assert_eq!(finished.len(), 2);
    let (later, earlier) = (finished[0], finished[1]);
    assert_ne!(later["worker"], earlier["worker"]);
    assert_eq!(later["position"], 1);
    assert_eq!(earlier["position"], 0);
    assert_eq!(later["ticket"], earlier["ticket"]);
    assert_eq!(later["owner"], serde_json::json!([1, 1]));
    assert_eq!(earlier["owner"], serde_json::json!([0, 0]));
    let joins = disk.events("pending_chunk_published");
    assert_eq!(joins.len(), 1);
    let join = joins[0];
    assert_eq!(join["stored"], 1);
    assert_eq!(join["last_committed"], earlier["owner"]);
    assert_eq!(join["first_unresolved"], serde_json::json!([0, 1]));
    assert_eq!(join["first_deferred_new"], serde_json::json!([0, 2]));
    assert_eq!(disk.confirmed("seen"), 1);
    assert_eq!(disk.confirmed("stored"), 1);
    eprintln!(
        "finished first: {later}\nfinished second: {earlier}\njoin: {join}\n5 states, 7 transitions; counterexample trace matches RAM"
    );
}

#[test]
fn mixed_chunk_publishes_only_the_no_before_the_first_maybe() {
    let model = "tests/fixtures/seen_disk/filter_mixed_prefix.tal";
    let ram = run(model, &["--fingerprint", "--workers", "1"], &[]);
    let disk = run(
        model,
        &["--fingerprint", "--workers", "4"],
        &[
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "2"),
            ("TALIA_TEST_LEVEL_CHUNK", "8"),
            ("--seen-filter-entries", "512"),
            ("TALIA_TEST_SEEN_FAULT", "discovery-force-maybe:2"),
        ],
    );
    assert_eq!(ram.code, Some(0), "{}", ram.report);
    assert_eq!(disk.report, ram.report);
    let job = disk.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|j| j["property"] == "avoids_last")
        .unwrap();
    assert_eq!(job["states"], 5);
    assert_eq!(job["actual"], "Counterexample");
    assert!(!job["trace"]["steps"].as_array().unwrap().is_empty());
    let events = disk.events("pending_chunk_published");
    assert_eq!(events.len(), 1);
    let join = events[0];
    assert_eq!(join["stored"], 1);
    assert_eq!(join["first_id"], 2);
    for (field, t) in [
        ("last_committed", 0),
        ("first_unresolved", 1),
        ("first_deferred_new", 2),
    ] {
        assert_eq!(join[field], serde_json::json!([0, t]));
    }
    assert_eq!(disk.confirmed("stored"), 2);
    eprintln!("mixed join: {join}; confirmed later: 2; states: 5; trace matches RAM");
}

#[test]
fn parked_publication_stops_at_the_failed_parent_row_without_pinning() {
    let model = "tests/fixtures/seen_disk/confirm_check_error.tal";
    let args = ["--fingerprint", "--workers", "4", "--property", "safe"];
    let mut settings = vec![
        ("TALIA_TEST_SPILL_AT_STATES", "1"),
        ("TALIA_TEST_SEEN_AT_STATES", "2"),
        ("TALIA_TEST_LEVEL_CHUNK", "8"),
        ("--seen-filter-entries", "512"),
    ];
    let control = run(model, &args, &settings);
    let ram = run(model, &args, &[]);
    assert_eq!(control.code, Some(0), "{}", control.report);
    assert_eq!(control.report, ram.report);
    assert!(
        control
            .events("pending_chunk_published")
            .iter()
            .any(|e| e["first_id"] == 2 && e["stored"] == 3)
    );
    settings.push(("TALIA_TEST_SEEN_FAULT", "pending-parent-append:2"));
    let failed = run(model, &args, &settings);
    assert_eq!(failed.code, Some(1), "{}", failed.report);
    let job = failed.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|j| j["property"] == "safe")
        .unwrap();
    assert_eq!(job["actual"], "ToolError");
    assert!(
        job["error"]
            .as_str()
            .unwrap()
            .contains("appending pending parent row")
    );
    let events = failed.events("pending_append_failed");
    assert_eq!(events.len(), 1);
    let e = events[0];
    assert_eq!(e["id"], 3);
    assert_eq!(e["state_rows"], 4);
    assert_eq!(e["parent_present"], false);
    assert_eq!(e["still_pending"], true);
    assert_eq!(e["committed_before_failure"], 1);
    let after = failed
        .events
        .iter()
        .skip_while(|e| e["event"] != "pending_append_failed");
    assert!(!after.into_iter().any(|e| matches!(
        e["event"].as_str(),
        Some("confirm" | "seen_sweep" | "pending_chunk_published")
    )));
    eprintln!("injected parent append failure: {e}");
}

#[test]
fn filter_capacity_refusal_falls_back_but_run_damage_stops_the_search() {
    let model = "tests/fixtures/seen_disk/tier_merge_exact.tal";
    let args = ["--workers", "4", "--fingerprint"];
    let settings = [
        ("TALIA_TEST_SPILL_AT_STATES", "2"),
        ("TALIA_TEST_SEEN_AT_STATES", "4"),
        ("TALIA_TEST_LEVEL_CHUNK", "1"),
        ("--recent-states", "1"),
    ];
    let disk = run(model, &args, &settings);
    let mut small = settings.to_vec();
    small.push(("--seen-filter-entries", "1"));
    let fallback = run(model, &args, &small);
    assert!(!disk.events("seen_move").is_empty());
    assert_eq!(fallback.report, disk.report);
    assert_eq!(fallback.confirmed("filter_no"), 0);
    assert_eq!(fallback.confirmed("candidate_records_inline"), 0);

    let mut damaged = settings.to_vec();
    damaged.extend([
        ("--seen-filter-entries", "512"),
        ("TALIA_TEST_SEEN_FAULT", "run-damage"),
    ]);
    let failed = run(model, &args, &damaged);
    assert_eq!(failed.code, Some(1), "{}", failed.report);
    assert!(actuals(&failed).iter().all(|v| v == "ToolError"));
    assert!(failed.report.to_string().contains("damaged"));
    assert!(failed.events("confirm").is_empty());
}

#[test]
fn pending_claims_preserve_the_first_counterexample() {
    let model = "tests/fixtures/seen_disk/order.tal";
    let args = ["--fingerprint", "--workers", "4", "--stop-at-first"];
    let settings = [
        ("TALIA_TEST_SPILL_AT_STATES", "1"),
        ("TALIA_TEST_SEEN_AT_STATES", "2"),
        ("TALIA_TEST_LEVEL_CHUNK", "3"),
        ("--seen-filter-entries", "512"),
    ];
    let disk = run(model, &args, &settings);
    let ram = run(
        model,
        &["--fingerprint", "--workers", "1", "--stop-at-first"],
        &[],
    );
    let traces = |run: &Run| {
        run.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|j| (&j["property"], &j["actual"], &j["trace"]))
            .map(|(p, v, t)| (p.clone(), v.clone(), t.clone()))
            .collect::<Vec<_>>()
    };
    assert!(actuals(&ram).iter().any(|v| v == "Counterexample"));
    assert_eq!(traces(&disk), traces(&ram));
}

#[test]
fn two_logical_parents_publish_each_child_once() {
    let model = "tests/fixtures/seen_disk/filter_two_parents.tal";
    let ram = run(model, &["--fingerprint", "--workers", "1"], &[]);
    let disk = run(
        model,
        &["--fingerprint", "--workers", "4"],
        &[
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "2"),
            ("TALIA_TEST_LEVEL_CHUNK", "4"),
            ("--seen-filter-entries", "512"),
        ],
    );
    assert_eq!(ram.code, Some(0), "{}", ram.report);
    assert_eq!(disk.report, ram.report);
    let job = disk.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|j| j["property"] == "last_child")
        .unwrap();
    assert_eq!(job["states"], 260);
    assert_eq!(job["transitions"], 516);
    assert_eq!(job["actual"], "Counterexample");
    let parked = run(
        model,
        &["--fingerprint", "--workers", "4"],
        &[
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "2"),
            ("TALIA_TEST_LEVEL_CHUNK", "512"),
            ("--seen-filter-entries", "512"),
        ],
    );
    assert_eq!(parked.report, ram.report);
    assert!(
        parked
            .events("pending_chunk_published")
            .iter()
            .any(|e| e["stored"] == 257),
        "both parents must compete before the parked commit"
    );
    assert!(
        disk.events("confirm").iter().any(|e| {
            let inline = e["candidate_records_inline"].as_u64().unwrap();
            inline > 0 && inline < e["candidates"].as_u64().unwrap()
        }),
        "the same pass must decide disk and inline candidates"
    );
}

#[test]
fn four_workers_confirm_revisits_after_a_filter_run_merge() {
    let model = if super::super::incremental_encoding_disabled_for_fixture() {
        "tests/fixtures/seen_disk/tier_merge_exact.tal"
    } else {
        "tests/fixtures/seen_disk/tier_merge_incremental.tal"
    };
    let args = ["--workers", "4", "--fingerprint"];
    let ram = run(model, &args, &[]);
    assert_eq!(actuals(&ram), ["Holds", "Holds", "Counterexample"]);
    for reads in ["sequence", "pages"] {
        let filtered = run(
            model,
            &args,
            &[
                ("TALIA_TEST_SPILL_AT_STATES", "2"),
                ("TALIA_TEST_SEEN_AT_STATES", "4"),
                ("TALIA_TEST_LEVEL_CHUNK", "1"),
                ("--recent-states", "1"),
                ("TALIA_TEST_SEEN_READS", reads),
                ("--seen-filter-entries", "128"),
            ],
        );
        assert_eq!(filtered.code, ram.code, "{}", filtered.report);
        assert_eq!(results(&filtered, true), results(&ram, true), "{reads}");
        let passes = filtered.events("confirm");
        let merge = passes
            .iter()
            .position(|e| e["merges"] == 1)
            .expect("tier merge");
        assert!(
            passes[merge + 1..]
                .iter()
                .any(|e| e["merged_seen"] == 2 && e["filter_maybe"].as_u64().unwrap() >= 2),
            "{reads}: neither revisit may get No"
        );
        assert!(filtered.confirmed("filter_no") > 0);
    }
}

#[test]
fn filter_skips_run_files_without_changing_the_report() {
    let args = ["--fingerprint", "--workers", "1", "--scenario", "safe"];
    let disk_settings = [SPILL_AT, CHUNK, SEEN_AT, ("--recent-states", "16")];
    let mut settings = disk_settings.to_vec();
    let disk = run(GRID, &args, &settings);
    settings.push(("--seen-filter-entries", "8192"));
    let filtered = run(GRID, &args, &settings);
    assert_eq!(disk.code, Some(0), "{}", disk.report);
    assert_eq!(filtered.code, Some(0), "{}", filtered.report);
    assert_eq!(filtered.report, disk.report);
    assert!(filtered.confirmed("filter_no") > 0);
    assert!(disk.confirmed("lookup_run_opens") > filtered.confirmed("lookup_run_opens"));
    assert!(filtered.confirmed("candidate_records_inline") > 0);
    assert_eq!(disk.confirmed("candidate_records_inline"), 0);
    eprintln!(
        "grid: lookup opens {} -> {}; candidate records kept off disk {} of {}",
        disk.confirmed("lookup_run_opens"),
        filtered.confirmed("lookup_run_opens"),
        filtered.confirmed("candidate_records_inline"),
        filtered.confirmed("candidates"),
    );
}
