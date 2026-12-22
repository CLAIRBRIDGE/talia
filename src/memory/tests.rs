#[test]
fn the_eviction_share_is_three_quarters_by_default() {
    assert_eq!(super::eviction_ratio(), 0.75);
    assert_eq!(super::eviction_share(256), 192);
    assert_eq!(super::eviction_share(4096), 3072);
    assert_eq!(super::eviction_share(1_000_001), 750_000);
    assert!(super::near_limit_with(0) || !super::near_limit_with(0));
}

use super::*;

#[test]
fn two_parallel_engine_slots_stay_within_one_budget() {
    let budget = RunBudget::for_engine(12 * 1024, "parity").unwrap();
    assert_eq!(budget.native_mb, Some(6 * 1024));
    assert_eq!(budget.tlc.unwrap().heap_mb, 4608);
    assert_eq!(budget.tlc.unwrap().direct_mb, 1536);

    let budget = RunBudget::for_engine(4 * 1024, "parity-symbolic").unwrap();
    assert_eq!(budget.z3_mb, Some(2 * 1024));
    assert_eq!(budget.apalache.unwrap().heap_mb, 1024);
    assert_eq!(budget.apalache.unwrap().direct_mb, 1024);
}

#[test]
fn the_default_is_three_quarters_of_ram_and_stays_under_the_stop() {
    let physical = physical_memory_bytes().unwrap();
    let budget = default_budget_mb().unwrap() as u64;
    assert_eq!(budget, physical / 4 * 3 / MIB);
    assert_eq!(default_stop_mb().unwrap() as u64, physical / 10 * 9 / MIB);
    assert!(budget < default_stop_mb().unwrap() as u64);
    assert_eq!(ram_bytes().unwrap(), physical);
}

#[test]
fn the_apalache_budget_outside_the_heap_holds_the_measured_parts() {
    let stack_mb = 256;
    let depth_100 = RunBudget::for_engine(3072, "apalache")
        .unwrap()
        .apalache
        .unwrap();
    assert_eq!(depth_100.heap_mb, 1536);
    assert!(
        depth_100.total_mb - depth_100.heap_mb >= 2013 - 1536 + stack_mb,
        "{depth_100:?}"
    );
    let small = RunBudget::for_engine(2048, "apalache")
        .unwrap()
        .apalache
        .unwrap();
    assert_eq!(small.heap_mb, 1024);
    assert!(
        small.total_mb - small.heap_mb >= 2013 - 1536 + stack_mb,
        "{small:?}"
    );
}

#[test]
fn an_explicit_limit_is_the_whole_share_of_a_single_engine() {
    let apalache = RunBudget::for_engine(3072, "apalache").unwrap();
    assert_eq!(apalache.apalache.unwrap().total_mb, 3072);
    assert_eq!(
        RunBudget::for_engine(2048, "apalache")
            .unwrap()
            .apalache
            .unwrap()
            .total_mb,
        2048
    );
    assert_eq!(
        RunBudget::for_engine(3072, "tlc")
            .unwrap()
            .tlc
            .unwrap()
            .total_mb,
        3072
    );
    assert_eq!(
        RunBudget::for_engine(3072, "symbolic").unwrap().z3_mb,
        Some(3072)
    );
}

#[test]
fn two_engines_split_the_default_budget_in_halves() {
    let budget = default_budget_mb().unwrap();
    let parity = RunBudget::for_engine(budget, "parity").unwrap();
    assert_eq!(
        parity.native_mb.unwrap() + parity.tlc.unwrap().total_mb,
        budget
    );
    let symbolic = RunBudget::for_engine(budget, "parity-symbolic").unwrap();
    assert_eq!(
        symbolic.z3_mb.unwrap() + symbolic.apalache.unwrap().total_mb,
        budget
    );
    assert_eq!(
        RunBudget::for_engine(budget, "tlc")
            .unwrap()
            .tlc
            .unwrap()
            .total_mb,
        budget
    );
}

#[test]
fn the_memory_stop_names_only_flags_that_can_help() {
    assert_eq!(
        over_limit_hint(true, true),
        "raise --memory-limit, or run without --exact for less memory per state"
    );
    assert_eq!(over_limit_hint(false, false), "");
    assert_eq!(over_limit_hint(true, false), "raise --memory-limit");
    assert_eq!(
        over_limit_hint(false, true),
        "run without --exact for less memory per state"
    );
}

#[test]
fn too_small_budgets_name_the_engine_minimum() {
    assert_eq!(
        RunBudget::for_engine(4095, "parity-symbolic").unwrap_err(),
        "memory budget of 4095 MB is too small for --engine parity-symbolic; minimum is 4096 MB"
    );
}

#[test]
fn the_last_resort_is_due_only_above_the_hard_limit_or_long_over_the_limit() {
    let limit = 2048 * MIB;
    let hard = hard_limit_bytes(limit);
    assert_eq!(hard, 2560 * MIB);
    let now = Instant::now();
    let late = now
        .checked_sub(STOP_GRACE + Duration::from_secs(1))
        .unwrap();
    let recent = now.checked_sub(Duration::from_secs(1)).unwrap();
    assert!(!last_resort_due(limit + 1, limit, hard, Some(recent), now));
    assert!(!last_resort_due(hard, limit, hard, Some(recent), now));
    assert!(last_resort_due(hard + 1, limit, hard, None, now));
    assert!(last_resort_due(limit + 1, limit, hard, Some(late), now));
    assert!(!last_resort_due(limit, limit, hard, Some(late), now));
}

#[test]
fn only_the_watch_without_a_first_stop_resets_its_clock_under_the_limit() {
    let limit = 2048 * MIB;
    let now = Instant::now();
    let earlier = now.checked_sub(Duration::from_secs(5)).unwrap();
    assert_eq!(
        over_limit_since(None, limit + 1, limit, false, now),
        Some(now)
    );
    assert_eq!(
        over_limit_since(Some(earlier), limit + 1, limit, false, now),
        Some(earlier)
    );
    assert_eq!(
        over_limit_since(Some(earlier), limit, limit, false, now),
        None
    );
    assert_eq!(
        over_limit_since(Some(earlier), limit, limit, true, now),
        Some(earlier)
    );
    assert_eq!(over_limit_since(None, limit, limit, true, now), None);
}

#[cfg(feature = "native")]
#[test]
fn readings_that_cross_fall_and_cross_again_turn_the_spill_trigger_off_and_restart_the_clock() {
    let limit = 512 * MIB;
    let readings = [limit + 1, limit / 2, limit + 1];
    let trigger = readings.map(|resident| spill_due(resident, limit));
    assert_eq!(trigger, [true, false, true]);
    assert!(!spill_due(limit + 1, 0));
    let start = Instant::now();
    let at = |second| start + Duration::from_secs(second);
    let hard = hard_limit_bytes(limit);
    let mut restarting = None;
    let mut kept = None;
    let mut due = Vec::new();
    for (second, resident) in [
        (0, limit + 1),
        (1, limit / 2),
        (61, limit / 2),
        (70, limit + 1),
    ] {
        restarting = over_limit_since(restarting, resident, limit, false, at(second));
        kept = over_limit_since(kept, resident, limit, true, at(second));
        due.push((
            second,
            last_resort_due(resident, limit, hard, restarting, at(second)),
            last_resort_due(resident, limit, hard, kept, at(second)),
        ));
    }
    assert_eq!(restarting, Some(at(70)));
    assert_eq!(kept, Some(at(0)));
    assert_eq!(
        due,
        [
            (0, false, false),
            (1, false, false),
            (61, false, false),
            (70, false, true)
        ]
    );
}

#[test]
fn every_platform_reads_the_present_resident_memory_through_one_function() {
    let root = std::env::var_os("TALIA_RESIDENT_SOURCE_ROOT").map_or_else(
        || std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")),
        std::path::PathBuf::from,
    );
    let read = |path: &str| std::fs::read_to_string(root.join(path)).unwrap();
    let mut sources = vec![read("src/memory.rs")];
    for entry in std::fs::read_dir(root.join("src/memory")).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|extension| extension == "rs") {
            sources.push(std::fs::read_to_string(path).unwrap());
        }
    }
    for peak in [
        ["ru", "maxrss"].join("_"),
        ["resident", "size", "max"].join("_"),
    ] {
        assert!(
            sources.iter().all(|source| !source.contains(&peak)),
            "{peak}"
        );
    }
    let resident = read("src/memory/resident.rs");
    let definition = "pub fn read_resident_bytes()";
    assert_eq!(resident.matches(definition).count(), 3);
    assert!(sources[0].matches(definition).count() == 0);
    let macos = resident
        .split("#[cfg(")
        .find(|block| block.starts_with("target_os = \"macos\")]"))
        .unwrap();
    for call in ["libc::task_info(", "libc::MACH_TASK_BASIC_INFO,"] {
        assert!(macos.contains(call), "{call}");
    }
    let field = ".resident_size";
    let exact = macos.match_indices(field).any(|(at, _)| {
        !macos[at + field.len()..].starts_with(|c: char| c.is_alphanumeric() || c == '_')
    });
    assert!(exact, "{field}");
    assert!(read("src/memory/symbolic_watch.rs").contains("use super::read_resident_bytes as"));
}

fn first_last_resort(samples: &[(u64, u64)], limit: u64, peak: bool) -> Option<u64> {
    let start = Instant::now();
    let hard = hard_limit_bytes(limit);
    let mut since = None;
    let mut high = 0;
    samples.iter().find_map(|&(second, resident)| {
        high = high.max(resident);
        let read = if peak { high } else { resident };
        let now = start + Duration::from_secs(second);
        since = over_limit_since(since, read, limit, false, now);
        last_resort_due(read, limit, hard, since, now).then_some(second)
    })
}

#[test]
fn the_linked_z3_clock_restarts_when_the_read_resident_memory_falls() {
    let limit = 512 * MIB;
    let freed = [
        (0, limit + 1),
        (1, limit / 2),
        (61, limit / 2),
        (62, limit / 2),
    ];
    assert_eq!(first_last_resort(&freed, limit, false), None);
    assert_eq!(first_last_resort(&freed, limit, true), Some(61));
    let again = [
        (0, limit + 1),
        (1, limit / 2),
        (30, limit + 1),
        (61, limit + 1),
        (91, limit + 1),
    ];
    assert_eq!(first_last_resort(&again, limit, false), Some(91));
    let stays = [(0, limit + 1), (30, limit + 1), (61, limit + 1)];
    assert_eq!(first_last_resort(&stays, limit, false), Some(61));
}

#[cfg(feature = "native")]
#[test]
fn a_memory_watch_that_cannot_start_is_an_error_that_names_the_limit() {
    let refused = watch_started(Err(std::io::Error::other("no threads left")));
    assert_eq!(
        refused.unwrap_err(),
        "cannot start the memory watch (no threads left), so the memory limit cannot be applied"
    );
    let started = watch_started(std::thread::Builder::new().spawn(|| {}));
    started.unwrap().join().unwrap();
}
