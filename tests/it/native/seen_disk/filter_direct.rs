use super::*;

#[test]
fn direct_after_evicted_wait_keeps_a_real_shortest_parent() {
    let model = "tests/fixtures/seen_disk/filter_reverse_parents.tal";
    let ram = run(model, &["--workers", "1", "--fingerprint"], &[]);
    let disk = run(
        model,
        &["--workers", "1", "--fingerprint", "--seen-filter-direct"],
        &[
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "3"),
            ("TALIA_TEST_LEVEL_CHUNK", "1"),
            ("--recent-states", "1"),
            ("--seen-filter-entries", "512"),
            ("--disable-opt", "recent-cache"),
            ("TALIA_TEST_SEEN_FAULT", "discovery-force-maybe"),
        ],
    );
    for (run, parent) in [(&ram, "parent(1)"), (&disk, "parent(2)")] {
        let j = run.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|j| j["property"] == "avoids_shared")
            .unwrap();
        assert_eq!(j["actual"], "Counterexample");
        assert_eq!(
            (j["states"].as_u64(), j["transitions"].as_u64()),
            (Some(5), Some(7))
        );
        let calls: Vec<_> = j["trace"]["steps"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["action"]["call"].as_str().unwrap())
            .collect();
        assert_eq!(calls, ["init", parent, "shared_child"]);
    }
    assert!(
        disk.events("seen_sweep")
            .iter()
            .any(|e| e["recent_waits"].as_u64().unwrap() > 0)
    );
    assert_eq!(disk.confirmed("stored"), 0);
}

#[test]
fn direct_no_bypasses_earlier_maybe() {
    let model = "tests/fixtures/seen_disk/filter_direct.tal";
    let ram = run(model, &["--fingerprint", "--workers", "1"], &[]);
    let off = run(
        model,
        &["--fingerprint", "--workers", "1"],
        &[
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "3"),
            ("--disable-opt", "recent-cache"),
        ],
    );
    assert_eq!(off.report, ram.report);
    assert_eq!(off.code, ram.code);
    assert!(off.events("filter_direct").is_empty());
    assert!(off.events("pending_chunk_published").is_empty());
    eprintln!("CLI shipped OFF: no filter_direct or pending_chunk_published events");
    for (extra, expected) in [
        (vec![], 3),
        (vec!["--disable-opt", "seen-filter-direct"], 0),
    ] {
        let mut args = vec!["--fingerprint", "--workers", "1", "--seen-filter-direct"];
        args.extend(extra.iter().copied());
        let disk = run(
            model,
            &args,
            &[
                ("TALIA_TEST_SPILL_AT_STATES", "1"),
                ("TALIA_TEST_SEEN_AT_STATES", "3"),
                ("--seen-filter-entries", "512"),
                ("--disable-opt", "recent-cache"),
                ("TALIA_TEST_SEEN_FAULT", "discovery-force-maybe:2"),
            ],
        );
        assert_eq!(disk.report, ram.report);
        assert_eq!(disk.code, ram.code);
        let stored = disk
            .events("filter_direct")
            .iter()
            .map(|e| e["stored"].as_u64().unwrap())
            .sum::<u64>();
        assert_eq!(stored, expected);
        eprintln!("CLI filter_direct.stored with {extra:?}: {stored}");
    }
}

#[test]
fn direct_after_swept_wait_stores_one_row() {
    let model = "tests/fixtures/seen_disk/filter_direct_dup.tal";
    let ram = run(model, &["--workers", "1", "--fingerprint"], &[]);
    for (cap, cache_off) in [("1", true), ("1", false), ("3", true), ("3", false)] {
        let mut settings = vec![
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_AT_STATES", "3"),
            ("TALIA_TEST_LEVEL_CHUNK", "1"),
            ("--recent-states", cap),
            ("--seen-filter-entries", "512"),
            ("TALIA_TEST_SEEN_FAULT", "discovery-force-maybe"),
        ];
        if cache_off {
            settings.push(("--disable-opt", "recent-cache"));
        }
        let disk = run(
            model,
            &["--workers", "1", "--fingerprint", "--seen-filter-direct"],
            &settings,
        );
        assert!(
            disk.events("seen_sweep")
                .iter()
                .any(|e| e["recent_waits"].as_u64().unwrap() > 0)
        );
        assert_eq!(
            disk.events("filter_direct")
                .iter()
                .map(|e| e["stored"].as_u64().unwrap())
                .sum::<u64>(),
            2,
            "cap {cap} cache_off {cache_off}"
        );
        assert_eq!(disk.code, ram.code, "cap {cap} cache_off {cache_off}");
        assert_eq!(disk.report, ram.report, "cap {cap} cache_off {cache_off}");
    }
}
