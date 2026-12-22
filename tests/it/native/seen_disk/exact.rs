use super::*;

const COLLIDE: &str = "tests/fixtures/seen_disk/collide.tal";
const LONG: &str = "tests/fixtures/seen_disk/long_keys.tal";
const TIER_MERGE: &str = "tests/fixtures/seen_disk/tier_merge_exact.tal";
const FP16: (&str, &str) = ("TALIA_TEST_SEEN_FP_BITS", "16");

fn assert_exact_moves(run: &Run, name: &str) {
    let moves = run.events("seen_move");
    assert!(!moves.is_empty(), "{name}: the seen set did not move");
    assert!(moves.iter().all(|event| event["exact"] == true), "{name}");
}

#[test]
fn exact_offset_columns_preserve_keys_collisions_and_traces() {
    for model in [REVISIT, RING, COLLIDE] {
        let args = ["--workers", "1", "--exact"];
        let ram = run(model, &args, &[FP16]);
        let disk = run(
            model,
            &args,
            &[FP16, SPILL_AT, CHUNK, SEEN_AT, ("--recent-states", "5")],
        );
        assert_exact_moves(&disk, model);
        assert_moved(&disk, model, true);
        assert_eq!(results(&disk, true), results(&ram, true), "{model}");
    }
}

#[test]
fn exact_mode_gives_the_report_of_ram() {
    let cases: [(&str, &[(&str, &str)]); 4] = [
        ("plain", &[]),
        ("sweeps", &[("--recent-states", "5")]),
        ("pages", &[("TALIA_TEST_SEEN_READS", "pages")]),
        (
            "sequence",
            &[
                ("TALIA_TEST_SEEN_READS", "sequence"),
                ("--recent-states", "3"),
            ],
        ),
    ];
    let grid = ["--property", "corner", "--property", "bounded"];
    for (model, select) in [(GRID, &grid[..]), (REVISIT, &[]), (RING, &[]), (LONG, &[])] {
        let mut args = vec!["--workers", "1", "--exact"];
        args.extend(select);
        let ram = run(model, &args, &[]);
        for (case, extra) in cases {
            let mut settings = vec![SPILL_AT, CHUNK, SEEN_AT];
            settings.extend_from_slice(extra);
            let disk = run(model, &args, &settings);
            let name = format!("{model} {case}");
            assert_exact_moves(&disk, &name);
            assert_moved(&disk, &name, model != GRID);
            assert_eq!(results(&disk, true), results(&ram, true), "{name}");
            if model == LONG {
                let longest = disk.events("seen_move")[0]["longest_key"].as_u64().unwrap();
                assert!(
                    longest > 4096,
                    "{name}: the longest key has {longest} bytes"
                );
            }
        }
    }
}

#[test]
fn sixteen_bit_fingerprints_keep_every_key() {
    for workers in ["1", "4"] {
        let args = ["--workers", workers, "--exact"];
        let traces = workers == "1";
        let ram = run(COLLIDE, &args, &[]);
        let ram16 = run(COLLIDE, &args, &[FP16]);
        assert_eq!(
            results(&ram16, traces),
            results(&ram, traces),
            "RAM, 16 bits"
        );
        let settings = [FP16, SPILL_AT, CHUNK, SEEN_AT, ("--recent-states", "5")];
        let disk = run(COLLIDE, &args, &settings);
        let name = format!("collide at {workers} workers");
        assert_exact_moves(&disk, &name);
        assert_moved(&disk, &name, true);
        assert!(
            disk.confirmed("shared_parent") > 0,
            "{name}: no shared fingerprint"
        );
        assert_eq!(results(&disk, traces), results(&ram, traces), "{name}");
    }
}

#[test]
fn exact_candidates_are_found_in_the_merged_run() {
    let args = ["--workers", "1", "--exact"];
    let run_fixture = |arm, settings: &[(&str, &str)]| {
        let run = run(TIER_MERGE, &args, settings);
        if std::env::var_os("TALIA_CAPTURE_MERGE_EVIDENCE").is_some() {
            eprintln!(
                "MERGE_PROBE {}",
                serde_json::json!({
                    "arm": arm,
                    "code": run.code,
                    "report": run.report,
                    "events": run.events,
                })
            );
        }
        run
    };
    let ram = run_fixture("ram", &[]);
    assert_eq!(actuals(&ram), ["Holds", "Holds", "Counterexample"]);
    assert_eq!(ram.report["jobs"][2]["states"], 15);
    let steps = ram.report["jobs"][2]["trace"]["steps"].as_array().unwrap();
    assert_eq!(steps.len(), 15);
    let comparable = |run: &Run| {
        let mut report = run.report.clone();
        report["jobs"] = results(run, true)["jobs"].clone();
        (run.code, report)
    };
    let expected = comparable(&ram);
    let settings = [
        FP16,
        ("TALIA_TEST_SPILL_AT_STATES", "2"),
        ("TALIA_TEST_SEEN_AT_STATES", "4"),
        ("TALIA_TEST_LEVEL_CHUNK", "1"),
        ("--recent-states", "1"),
    ];
    let mut revisit_level = None;
    for reads in ["pages", "sequence"] {
        let mut settings = settings.to_vec();
        settings.push(("TALIA_TEST_SEEN_READS", reads));
        let disk = run_fixture(reads, &settings);
        assert_exact_moves(&disk, reads);
        assert_moved(&disk, reads, true);
        assert_eq!(disk.confirmed("merges"), 1, "{reads}");
        assert_eq!(disk.confirmed("merge_shared"), 0, "{reads}");
        assert_eq!(disk.confirmed("merged_seen"), 2, "{reads}");
        assert_eq!(disk.confirmed("pages") > 0, reads == "pages", "{reads}");
        let events = disk.events("confirm");
        let merge = events.iter().position(|e| e["merges"] == 1).unwrap();
        assert_eq!(events[merge]["merged_seen"], 0, "{reads}");
        let revisit = events[merge + 1..]
            .iter()
            .find(|e| e["merged_seen"] == 2)
            .unwrap_or_else(|| panic!("{reads}: the revisits must follow the merge"));
        let level = revisit["level"].as_u64().unwrap();
        assert_eq!(*revisit_level.get_or_insert(level), level, "{reads}");
        assert_eq!(comparable(&disk), expected, "{reads}");
    }
    let mut settings = settings.to_vec();
    settings.extend([
        ("TALIA_TEST_SEEN_READS", "pages"),
        ("TALIA_TEST_SEEN_FAULT", "merged-lookup-miss"),
    ]);
    let missing = run_fixture("wrong-merged-lookup", &settings);
    assert_exact_moves(&missing, "wrong merged lookup");
    assert_eq!(missing.confirmed("merges"), 1);
    let faults = missing.events("seen_merged_lookup_fault");
    assert_eq!(faults.len(), 1);
    assert_eq!(faults[0]["partition"], 11);
    assert_eq!(faults[0]["tier"], 1);
    let wrong = missing
        .events("confirm")
        .into_iter()
        .find(|event| event["level"].as_u64() == revisit_level)
        .unwrap();
    assert_eq!(wrong["merged_seen"], 1);
    assert_ne!(comparable(&missing), expected);
}

#[test]
#[ignore = "10,000-state exact merge stress case"]
fn wide_exact_tier_merge_stress() {
    let args = ["--workers", "1", "--exact"];
    let ram = run(WIDE, &args, &[]);
    let settings = [
        FP16,
        SPILL_AT,
        ("TALIA_TEST_LEVEL_CHUNK", "50"),
        SEEN_AT,
        ("--recent-states", "1"),
        ("--timeout", "240"),
    ];
    let disk = run_within(WIDE, &args, &settings, Duration::from_secs(260));
    assert_exact_moves(&disk, "wide");
    assert_moved(&disk, "wide", true);
    assert!(disk.confirmed("merges") > 0, "no tier merge");
    assert_eq!(results(&disk, true), results(&ram, true));
}

#[test]
fn exact_mode_at_several_workers_gives_the_counts_of_ram() {
    for workers in ["4", "8"] {
        for model in [REVISIT, RING, LONG] {
            let args = ["--workers", workers, "--exact"];
            let ram = run(model, &args, &[]);
            let disk = run(model, &args, &[SPILL_AT, CHUNK, SEEN_AT]);
            let name = format!("{model} at {workers} workers");
            assert_exact_moves(&disk, &name);
            assert_moved(&disk, &name, true);
            assert_eq!(results(&disk, false), results(&ram, false), "{name}");
        }
    }
}

#[test]
fn a_fault_of_an_exact_seen_file_is_an_engine_error() {
    type Fault = (
        &'static str,
        &'static [(&'static str, &'static str)],
        &'static str,
    );
    let faults: [Fault; 4] = [
        (
            "run-damage",
            &[("TALIA_TEST_SEEN_READS", "pages")],
            "wrong checksum",
        ),
        (
            "run-damage",
            &[("TALIA_TEST_SEEN_READS", "sequence")],
            "wrong checksum",
        ),
        ("candidate-damage", &[], "wrong checksum"),
        ("late-drop-segment", &[], "count 4"),
    ];
    for (fault, extra, text) in faults {
        let mut settings = vec![SPILL_AT, CHUNK, SEEN_AT, ("TALIA_TEST_SEEN_FAULT", fault)];
        settings.extend_from_slice(extra);
        let limit = std::time::Duration::from_secs(20);
        let disk = run_within(REVISIT, &["--workers", "1", "--exact"], &settings, limit);
        let name = format!("{fault} {extra:?}");
        assert_exact_moves(&disk, &name);
        assert!(
            actuals(&disk).iter().all(|actual| actual == "ToolError"),
            "{name}: {}",
            disk.report
        );
        assert!(
            disk.report.to_string().contains(text),
            "{name}: {}",
            disk.report
        );
    }
    super::faults::assert_pinned_sweep_drop("--exact", "sweep-drop");
}

#[test]
fn the_late_buffer_is_bounded_in_bytes() {
    let args = ["--workers", "1", "--exact"];
    let ram = run(LONG, &args, &[]);
    let settings = [
        SPILL_AT,
        CHUNK,
        SEEN_AT,
        ("TALIA_TEST_LATE_BUFFER", "12000"),
    ];
    let disk = run(LONG, &args, &settings);
    assert_exact_moves(&disk, "long");
    let (late, segments) = (disk.confirmed("late"), disk.confirmed("late_segments"));
    assert!(
        late > 0 && segments * 2 >= late,
        "{late} late in {segments} segments"
    );
    assert_eq!(results(&disk, true), results(&ram, true));
}

#[test]
fn shared_fingerprints_in_r_and_in_a_tier_merge_keep_both_keys() {
    let args = ["--workers", "1", "--exact"];
    let ram = run(COLLIDE, &args, &[]);
    let settings = [
        FP16,
        SPILL_AT,
        CHUNK,
        SEEN_AT,
        ("--recent-states", "100000"),
        ("TALIA_TEST_SEEN_READS", "pages"),
    ];
    let disk = run(COLLIDE, &args, &settings);
    assert_exact_moves(&disk, "collide in R");
    let at = |level: u64| {
        disk.events("confirm")
            .into_iter()
            .find(|event| event["level"] == level)
            .map(|event| {
                (
                    event["candidates"].as_u64().unwrap(),
                    event["shared_parent"].as_u64().unwrap(),
                )
            })
    };
    assert!(
        at(150).is_some_and(|(_, shared)| shared > 0),
        "{:?}",
        at(150)
    );
    assert!(
        at(151).is_none_or(|(candidates, _)| candidates == 0),
        "{:?}",
        at(151)
    );
    assert_eq!(results(&disk, true), results(&ram, true), "collide in R");
    let wide = "tests/fixtures/seen_disk/collide_wide.tal";
    let slow = Duration::from_secs(600);
    let wide_args = ["--workers", "1", "--exact", "--timeout", "540"];
    let ram = run_within(wide, &wide_args, &[], slow);
    let settings = [
        FP16,
        SPILL_AT,
        ("TALIA_TEST_LEVEL_CHUNK", "50"),
        SEEN_AT,
        ("--recent-states", "1"),
    ];
    let disk = run_within(wide, &wide_args, &settings, slow);
    assert!(
        actuals(&disk).iter().all(|actual| actual != "Timeout"),
        "the run ended at its deadline: {}",
        disk.report
    );
    assert!(
        disk.confirmed("merge_shared") > 0,
        "no merge met a shared fingerprint"
    );
    assert_eq!(
        results(&disk, true),
        results(&ram, true),
        "collide_wide merges"
    );
}

#[test]
fn the_disk_limit_at_the_move_leaves_no_file() {
    let settings = [
        SPILL_AT,
        CHUNK,
        SEEN_AT,
        ("TALIA_TEST_SEEN_FAULT", "move-disk-limit:3"),
    ];
    let disk = run(REVISIT, &["--workers", "1", "--exact"], &settings);
    let failed = disk.events("seen_move_failed");
    assert_eq!(failed.len(), 1, "{}", disk.report);
    assert_eq!(failed[0]["files_left"], 0);
    assert!(
        actuals(&disk).iter().all(|actual| actual == "ToolError"),
        "{}",
        disk.report
    );
    assert!(disk.report.to_string().contains("spill disk limit reached"));
}

#[test]
fn a_wrong_fingerprint_cut_is_refused() {
    for (mode, bits) in [("--fingerprint", "16"), ("--exact", "8")] {
        let disk = run(
            REVISIT,
            &["--workers", "1", mode],
            &[("TALIA_TEST_SEEN_FP_BITS", bits)],
        );
        assert!(
            actuals(&disk).iter().all(|actual| actual == "ToolError"),
            "{}",
            disk.report
        );
        assert!(
            disk.report.to_string().contains("is refused"),
            "{}",
            disk.report
        );
    }
}

#[test]
fn the_memory_switches_change_no_result_of_a_moved_seen_set() {
    let names = ["row-slabs", "seen-disk", "join-trim"];
    let trim_every_join = ("TALIA_TEST_JOIN_TRIM_STEP", "0");
    for mode in ["--exact", "--fingerprint"] {
        for workers in ["1", "4"] {
            let traces = workers == "1";
            let mut reference = None;
            for setting in 0..8 {
                let switch: Vec<&str> = (0..3)
                    .filter(|bit| setting & (1 << bit) != 0)
                    .flat_map(|bit| ["--disable-opt", names[bit]])
                    .collect();
                let mut args = vec!["--workers", workers, mode];
                args.extend(&switch);
                let disk = run(LONG, &args, &[SPILL_AT, CHUNK, SEEN_AT, trim_every_join]);
                let name = format!("{mode} {workers} {switch:?}");
                let seen_disk = !switch.contains(&"seen-disk");
                assert_eq!(
                    !disk.events("seen_move").is_empty(),
                    seen_disk,
                    "{name}: the move"
                );
                let causes: Vec<&str> = disk
                    .events("trim")
                    .iter()
                    .filter_map(|trim| trim["cause"].as_str())
                    .filter(|cause| ["join", "batch"].contains(cause))
                    .collect();
                let trims = cfg!(all(target_os = "linux", target_env = "gnu"))
                    && !switch.contains(&"join-trim");
                assert_eq!(causes.contains(&"join"), trims, "{name}: {causes:?}");
                if !trims || !seen_disk {
                    assert!(!causes.contains(&"batch"), "{name}: {causes:?}");
                } else if disk.confirmed("late") > 0 {
                    assert!(causes.contains(&"batch"), "{name}: {causes:?}");
                }
                if switch.is_empty() {
                    let spills = disk.events("spill");
                    assert!(
                        spills.iter().any(|spill| spill["slabs"].as_u64() > Some(0)),
                        "{name}: no slab at the spill: {spills:?}"
                    );
                }
                let results = results(&disk, traces);
                match &reference {
                    None => reference = Some(results),
                    Some(reference) => assert_eq!(&results, reference, "{name}"),
                }
            }
        }
    }
}
