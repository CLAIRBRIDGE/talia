use super::*;
use crate::{backend, check, parser};

#[test]
fn flags_metadata_counts_the_buffer_retained_after_flush() {
    let folder = crate::explore::storage::SpillDirectory(std::env::temp_dir().join(format!(
        "talia-flags-ledger-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed),
    )));
    fs::create_dir(&folder.0).unwrap();
    let mut path = folder.0.join("flags.col");
    path.reserve_exact(4096);
    let path_capacity = path.capacity();
    let mut column = FixedColumn::create(path).unwrap();
    for _ in 0..512 {
        column.push([0]).unwrap();
    }
    column.flush().unwrap();
    let disk = DiskLevels::default();
    assert_eq!(disk.flags_metadata_bytes(), 0);
    *disk.flags.lock().unwrap() = Some(column);
    assert!(disk.flags_metadata_bytes() >= path_capacity + 512);
}

#[test]
fn a_ram_chunk_is_bounded_by_the_merge_that_it_will_need() {
    let disk = DiskLevels::default();
    assert!(!disk.chunk_full());
    for _ in 0..1000 {
        disk.count(40);
    }
    assert_eq!(disk.predicted_merge_bytes(170), 170_000);
    disk.note_merge(
        10_000,
        Some(1 << 30),
        Some((1 << 30) + 3_400_000),
        Some(4 << 30),
        170,
    );
    assert_eq!(disk.predicted_merge_bytes(170), 0);
    assert_eq!(disk.merge_cost.load(Ordering::Relaxed), 340);
    let budget = disk.ram_budget.load(Ordering::Relaxed);
    assert_eq!(budget, (1usize << 30) / 2 / 340);
    for _ in 0..budget {
        disk.count(40);
    }
    assert!(!disk.chunk_full());
    disk.count(40);
    assert!(disk.chunk_full());
    disk.note_merge(budget, None, None, None, 170);
    assert!(!disk.chunk_full(), "no limit, no budget");
}

#[test]
fn the_level_work_budget_halves_after_the_seen_move() {
    assert_eq!(level_work_sizes(32_768, 8, 16, false), (256, 4096));
    assert_eq!(level_work_sizes(32_768, 8, 16, true), (128, 2048));
    assert_eq!(level_work_sizes(512, 8, 16, true), (16, 32));
}

#[test]
fn deleted_level_disk_files_leave_room_for_later_levels() {
    let source = r#"
state n: Int
init { n = 0 }
action advance {
  require n < 300
  next { n' = n + 1 }
}
step { advance }
invariant bounded { n <= 300 }
invariant last { n < 300 }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("level-budget.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Budget").unwrap();
    let rows = 301u64;
    let encode = |n| EncodedState::encode(&State(vec![Value::Int(n)]));
    let (encoded_bytes, longest) = (0..rows)
        .map(|n| encode(n as i64).as_bytes().len() as u64)
        .fold((0, 0), |(total, longest), len| {
            (total + len, longest.max(len))
        });
    let initial = encode(0);
    let initial_extra = (initial.allocated_bytes() - initial.as_bytes().len()) as u64;
    let level_overhead = 20 + 5 + 16;
    let largest_level = level_overhead + longest;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let jobs = &compilation.artifacts.jobs;
    for fingerprint in [false, true] {
        let permanent = 9 * rows
            + if fingerprint {
                16 * rows
            } else {
                encoded_bytes + initial_extra + 28 * rows
            };
        let limit = permanent + 2 * largest_level;
        assert!(rows * level_overhead + encoded_bytes > limit);
        for direct_io in [false, true] {
            let mut options = Options {
                workers: 1,
                fingerprint,
                disabled_optimizations: DisabledOptimizations {
                    direct_io,
                    incremental_state_encoding: incremental_encoding_disabled_for_fixture(),
                    level_block_compression: level_compression_disabled_for_fixture(),
                    seen_disk: true,
                    ..Default::default()
                },
                ..Default::default()
            };
            let run = |options: &Options| {
                let report = check_with_options(
                    &compilation.source,
                    &checked,
                    &compilation.artifacts.jobs,
                    options,
                    true,
                );
                report.json()
            };
            let ram = run(&options);
            options.memory_limit_mb = Some(0);
            options.disk_limit_bytes = Some(limit);
            let case = format!("fingerprint={fingerprint}, disable direct I/O={direct_io}");
            assert_eq!(run(&options), ram, "{case}");
            let graph = explore_graph(&explorer, "main", jobs, None, None, &options);
            assert_eq!(graph.states.len(), rows as usize, "{case}");
            assert_eq!(graph.transitions, 300, "{case}");
            assert!(graph.error.is_none() && !graph.incomplete, "{case}");
            assert!(matches!(graph.parents, ParentTable::Disk(_)), "{case}");
            let spill = graph.spill.as_ref().expect("worker levels spilled");
            assert_eq!(spill.used, permanent, "{case}: level reservations remain");
            assert!(
                fs::read_dir(&spill.path).unwrap().all(|entry| {
                    !entry
                        .unwrap()
                        .file_name()
                        .to_string_lossy()
                        .starts_with("level-")
                }),
                "{case}: level files remain"
            );
        }
    }
}

#[test]
fn the_level_disk_budget_ends_a_search_on_disk_with_an_error() {
    let source = include_str!("../../tests/fixtures/level_disk/grid.tal");
    let checked = check::check(parser::parse("grid.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Grid").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let jobs: Vec<_> = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| job.spec == "main")
        .cloned()
        .collect();
    for (workers, fingerprint) in [(1, false), (1, true), (4, true)] {
        let options = Options {
            workers,
            fingerprint,
            memory_limit_mb: Some(0),
            disk_limit_bytes: Some(4096),
            disabled_optimizations: DisabledOptimizations {
                incremental_state_encoding: incremental_encoding_disabled_for_fixture(),
                level_block_compression: level_compression_disabled_for_fixture(),
                ..Default::default()
            },
            ..Options::default()
        };
        let graph = explore_graph(&explorer, "main", &jobs, None, None, &options);
        let message = graph.error.as_ref().map(|error| error.message.clone());
        assert!(
            message
                .as_deref()
                .is_some_and(|message| message.starts_with("spill disk limit reached at")),
            "{workers} workers, fingerprint {fingerprint}: {message:?}"
        );
        assert!(graph.states.len() < 1681, "{}", graph.states.len());
    }
}

#[path = "worker_handoff_tests.rs"]
mod handoff;

#[test]
fn the_ram_chunk_budget_cuts_a_chunk_only_near_the_eviction_point() {
    let _watch = crate::memory::WATCH_FOR_TEST
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let (gib, spill_at) = (1u64 << 30, 3u64 << 30);
    let disk = DiskLevels::default();
    disk.note_merge(10_000, Some(gib), Some(gib + 3_400_000), Some(4 << 30), 170);
    let budget = disk.ram_budget.load(Ordering::Relaxed);
    assert_eq!(budget, (1usize << 30) / 2 / 340);
    for _ in 0..=budget {
        disk.count(40);
    }
    disk.set_ram_gate(true);
    crate::memory::set_watch_for_test(gib, spill_at);
    assert!(
        !disk.chunk_full(),
        "far under the limit the chunk is not cut on state count"
    );
    crate::memory::set_watch_for_test(gib * 5 / 2, spill_at);
    assert!(disk.chunk_full(), "near the eviction point it is cut");
    disk.set_ram_gate(false);
    crate::memory::set_watch_for_test(gib, spill_at);
    assert!(
        disk.chunk_full(),
        "without the gate the budget is always on"
    );
    crate::memory::set_watch_for_test(0, 0);
}
