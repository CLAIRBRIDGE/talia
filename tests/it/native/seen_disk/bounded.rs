use super::*;

const MODEL: &str = "tests/fixtures/seen_disk/revisit_small.tal";
const ARGS: &[&str] = &["--workers", "1", "--fingerprint"];
const SETTINGS: &[(&str, &str)] = &[
    SPILL_AT,
    CHUNK,
    SEEN_AT,
    ("--memory-limit", "128"),
    ("--recent-states", "3"),
    ("TALIA_TEST_FLAT_SORT_BYTES", "16"),
];

fn check(args: &[&str], settings: &[(&str, &str)]) -> Run {
    run_within(MODEL, args, settings, Duration::from_secs(25))
}

#[test]
fn bounded_flat_move_and_both_publish_paths_match_ram() {
    let ram = check(ARGS, &[]);
    assert!(ram.events("spill").is_empty());
    assert!(ram.events("seen_move").is_empty());
    assert_eq!(actuals(&ram), ["Holds", "Holds", "Counterexample"]);
    assert_eq!(ram.events("search")[0]["states"], 441);

    for cache_off in [false, true] {
        let mut args = ARGS.to_vec();
        if cache_off {
            args.extend(["--disable-opt", "recent-cache"]);
        }
        let mut settings = SETTINGS.to_vec();
        if cache_off {
            settings.retain(|(flag, _)| *flag != "--recent-states");
            settings.extend([
                ("--recent-states", "4096"),
                ("TALIA_TEST_SEEN_READS", "sequence"),
            ]);
        } else {
            settings.push(("TALIA_TEST_SEEN_READS", "pages"));
        }
        let disk = check(&args, &settings);
        assert_moved(&disk, "bounded fingerprint", true);
        assert_eq!(disk.events("seen_move").len(), 1);
        assert_eq!(disk.events("seen_move")[0]["exact"], false);
        let sweeps = disk.events("seen_flat_sweep_memory");
        for phase in ["move", if cache_off { "release" } else { "retain" }] {
            assert!(
                sweeps
                    .iter()
                    .any(|event| event["phase"] == phase && event["pinned"].as_u64().unwrap() > 0),
                "{phase}: no nonempty bounded publication; {}",
                disk.report
            );
        }
        for event in sweeps {
            let sort = event["sort_bytes"].as_u64().unwrap();
            assert!(sort <= 16, "{event}");
            let peak = event["peak_extra_bytes"].as_u64().unwrap();
            let reserved = event["reserved_extra_bytes"].as_u64().unwrap();
            assert!(peak <= reserved, "{event}");
            assert!(event["current_bytes"].as_u64().unwrap() + reserved <= 128 << 20);
        }
        assert_eq!(results(&disk, true), results(&ram, true), "{cache_off}");
    }
}

#[test]
fn bounded_flat_faults_are_terminal_and_the_restored_search_matches_ram() {
    let ram = check(ARGS, &[]);
    for (fault, moved, message) in [
        (
            "run-list-allocation",
            false,
            "seen run list allocation failed",
        ),
        ("sweep-drop:2", true, "count 5"),
        (
            "sweep-rebuild",
            true,
            "seen sweep stopped before rebuilding R",
        ),
    ] {
        let broken = check(
            ARGS,
            &[SETTINGS, &[("TALIA_TEST_SEEN_FAULT", fault)]].concat(),
        );
        assert_eq!(
            broken.events("seen_move").len(),
            usize::from(moved),
            "{fault}"
        );
        assert_eq!(broken.code, Some(1), "{fault}: {}", broken.report);
        assert_eq!(
            actuals(&broken),
            ["ToolError", "ToolError", "ToolError"],
            "{fault}"
        );
        for job in broken.report["jobs"].as_array().unwrap() {
            assert!(
                job["error"].as_str().unwrap().contains(message),
                "{fault}: {job}"
            );
        }
        if fault == "sweep-drop:2" {
            let dropped = broken.events("seen_sweep_drop");
            assert_eq!(dropped.len(), 1);
            assert_eq!(dropped[0]["after_move"], true);
        }
    }

    let restored = check(ARGS, SETTINGS);
    assert_moved(&restored, "restored fingerprint", true);
    assert!(restored.events("seen_sweep_drop").is_empty());
    assert_eq!(results(&restored, true), results(&ram, true));
}
