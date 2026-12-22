use super::*;
use crate::{backend, check, parser};

#[path = "seen_recent_tests/bounded_flat.rs"]
mod bounded_flat;
#[path = "seen_recent_tests/cap.rs"]
mod cap;
#[path = "seen_recent_tests/early.rs"]
mod early;
#[path = "seen_recent_tests/edges.rs"]
mod edges;
#[path = "seen_recent_tests/evaluator.rs"]
mod evaluator;
#[path = "seen_recent_tests/fixture.rs"]
mod fixture;
#[path = "seen_recent_tests/ids.rs"]
mod ids;
#[path = "seen_recent_tests/ledger.rs"]
mod ledger;
#[path = "seen_recent_tests/owners.rs"]
mod owners;
#[path = "seen_recent_tests/stopped_set.rs"]
mod stopped_set;
#[path = "seen_recent_tests/trigger.rs"]
mod trigger;
#[path = "seen_recent_tests/two_partition.rs"]
mod two_partition;
use fixture::{
    assert_parked_owner_refusal, assert_seen_mode, parked_key, parked_owner_refusal,
    with_parked_search, with_parked_search_source, with_parked_search_transport,
};

#[test]
fn sweep_reservation_checks_overflow_and_releases_on_error() {
    let _slabs = row_slab::test_pin::pin(0);
    assert!(matches!(
        check_sweep_reserve(100, 50, Some(149)),
        Err(SeenError::ConfiguredMemory {
            current: 100,
            extra: 50,
            limit: 149
        })
    ));
    assert!(check_sweep_reserve(100, 50, Some(150)).is_ok());
    assert!(matches!(
        check_sweep_reserve(usize::MAX, 1, Some(usize::MAX - 1)),
        Err(SeenError::Failure(_))
    ));
    let charge = AtomicUsize::new(41);
    {
        let _reserve = SweepReserve(&charge);
        assert_eq!(charge.load(Ordering::Acquire), 41);
    }
    assert_eq!(charge.load(Ordering::Acquire), 0);
}

#[test]
fn logical_sweep_refusal_stops_only_this_search_before_listing() {
    let _slabs = row_slab::test_pin::pin(0);
    with_parked_search(None, false, |search| {
        search.memory_limit = Some(1 << 20);
        search.sweep_ceiling = search.memory_limit;
        let mut shared = search.shared.lock().unwrap();
        let runs = search.seen_disk.files.lock().unwrap().runs_memory_bytes();
        let error = search.sweep(&mut shared).unwrap_err();
        assert!(matches!(error, SeenError::ConfiguredMemory { limit, .. } if limit == 1 << 20));
        search.stop_seen(&mut shared, error);
        assert!(search.stopped.load(Ordering::Relaxed));
        assert!(shared.graph.interrupted);
        assert!(!trace::interrupted());
        assert!(shared.graph.error.is_none());
        assert!(matches!(
            reporting::Stop::of(&shared.graph, None),
            Some(reporting::Stop::ConfiguredMemory(message))
                if message.contains("is over the limit of 1 MB")
        ));
        assert_eq!(search.seen.recent_pinned(), 1);
        assert_eq!(
            search
                .seen
                .recent_sweep_reservation()
                .load(Ordering::Relaxed),
            0
        );
        assert_eq!(
            search.seen_disk.files.lock().unwrap().runs_memory_bytes(),
            runs
        );
    });
}

#[test]
fn run_transport_allocation_refuses_before_publication_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    let source = include_str!("../../tests/fixtures/seen_disk/order.tal");
    for direct in [false, true]
        .into_iter()
        .filter(|direct| !direct || direct_io::AVAILABLE)
    {
        with_parked_search_transport(source, "main", None, false, direct, |search, _, _| {
            let mut shared = search.shared.lock().unwrap();
            let spill = shared.graph.spill.as_ref().unwrap();
            let folder = spill.path.clone();
            let used = spill.used;
            let names = || {
                let mut names: Vec<_> = fs::read_dir(&folder)
                    .unwrap()
                    .map(|entry| entry.unwrap().file_name())
                    .collect();
                names.sort();
                names
            };
            let before_files = names();
            let runs = || {
                search
                    .seen_disk
                    .files
                    .lock()
                    .unwrap()
                    .runs
                    .iter()
                    .map(Vec::len)
                    .sum::<usize>()
            };
            let before_runs = runs();
            if direct {
                direct_io::fail_next_block_allocation();
            } else {
                blocks::FAIL_BUFFER_ALLOCATION.set(true);
            }
            let error = search.sweep(&mut shared).unwrap_err().to_string();
            assert!(
                error.contains("cannot create the seen file") && error.contains("run-"),
                "{error}"
            );
            assert!(
                error.contains(&std::io::Error::from(std::io::ErrorKind::OutOfMemory).to_string()),
                "{error}"
            );
            assert_eq!(
                search
                    .seen
                    .recent_sweep_reservation()
                    .load(Ordering::Acquire),
                0
            );
            assert_eq!(search.seen.recent_pinned(), 1);
            assert_eq!(shared.graph.spill.as_ref().unwrap().used, used);
            assert_eq!(runs(), before_runs);
            assert_eq!(names(), before_files);
        });
    }
}

#[test]
fn empty_age_join_resets_clock_without_publishing_a_run() {
    let _slabs = row_slab::test_pin::pin(0);
    with_parked_search(None, false, |search| {
        let mut shared = search.shared.lock().unwrap();
        {
            let mut files = search.seen_disk.files.lock().unwrap();
            files.cap = 1;
            files.headroom = 1;
        }
        search.rebase_recent_age();
        let key = parked_key(search, '7');
        for n in 1..=23 {
            search.recent_insert(Fingerprint(0, n), &key);
        }
        search.seen.release_recent();
        assert_eq!(search.recent_size(), 0);
        assert_eq!(search.seen.recent_age_epoch(), 63);
        assert!(search.recent_chunk_full());
        let next_file = search.seen_disk.files.lock().unwrap().next_file;
        search.seen_join(&mut shared, 0).unwrap();
        assert_eq!(search.seen_disk.files.lock().unwrap().next_file, next_file);
        assert_eq!(search.recent_size(), 0);
        assert_eq!(search.seen.recent_age_epoch(), 40);
        assert!(!search.recent_chunk_full());
        search.recent_insert(Fingerprint(0, 0), &key);
        assert_eq!(search.seen.recent_age_epoch(), 41);
        assert_eq!(search.seen.recent_pinned(), 1);
    });
}

#[test]
fn failed_age_sweep_keeps_unlisted_entries_pinned() {
    let _slabs = row_slab::test_pin::pin(0);
    for stopped in [false, true] {
        with_parked_search(None, false, |search| {
            let mut shared = search.shared.lock().unwrap();
            {
                let mut files = search.seen_disk.files.lock().unwrap();
                files.cap = 16;
                files.headroom = 1;
            }
            search.rebase_recent_age();
            let first = parked_key(search, '7');
            let first_fp = search.seen.key_fingerprint(&first);
            let second = parked_key(search, '8');
            assert_ne!(first, second);
            let second_fp = Fingerprint(u64::from(partition(fp_word(first_fp)) == 0) << 56, 0);
            for n in 1..=23 {
                let wait = Fingerprint(2 << 56, n);
                assert_ne!(wait, first_fp);
                search
                    .seen
                    .recent_admit(wait, &first, 0, n as u32, &|| Ok(n))
                    .unwrap();
            }
            assert!(search.recent_holds(first_fp, &first));
            search.recent_insert(second_fp, &second);
            assert_eq!(search.seen.recent_pinned(), 2);
            assert_eq!(search.seen.recent_waits(), 23);
            assert_eq!(search.seen.recent_age_epoch(), 63);
            assert!(search.seen.recent_age_due());

            let listed = || {
                search
                    .seen_disk
                    .files
                    .lock()
                    .unwrap()
                    .runs
                    .iter()
                    .flatten()
                    .map(|run| run.path.clone())
                    .collect::<Vec<_>>()
            };
            let next_file = || search.seen_disk.files.lock().unwrap().next_file;
            let spill = shared.graph.spill.as_mut().unwrap();
            let folder = spill.path.clone();
            let filenames = || {
                let mut names: Vec<_> = fs::read_dir(&folder)
                    .unwrap()
                    .map(|entry| entry.unwrap().file_name())
                    .collect();
                names.sort();
                names
            };
            let used = spill.used;
            let exact = search.seen.is_exact();
            spill.limit = used
                + if exact {
                    exact::kind3_bound(20 + 32, 1)
                } else {
                    kind1_bytes(1)
                };
            let (old_list, old_files, old_next) = (listed(), filenames(), next_file());
            if stopped {
                drop(shared);
                search.stop_search();
                shared = search.shared.lock().unwrap();
                search.seen_join(&mut shared, 0).unwrap();
                assert!(shared.graph.incomplete);
                assert_eq!(next_file(), old_next);
            } else {
                let error = search.seen_join(&mut shared, 0).unwrap_err().to_string();
                assert!(error.contains("spill disk limit reached"), "{error}");
                assert_eq!(next_file(), old_next + 2);
            }
            assert_eq!(listed(), old_list);
            assert_eq!(filenames(), old_files);
            assert_eq!(shared.graph.spill.as_ref().unwrap().used, used);
            assert_eq!(search.seen.recent_pinned(), 2);
            assert_eq!(search.seen.recent_waits(), 23);
            assert_eq!(search.seen.recent_age_epoch(), 63);
        });
    }
}

#[test]
fn confirm_cache_off_sweep_charges_parked_level_and_writer_once() {
    let _slabs = row_slab::test_pin::pin(0);
    with_parked_search(None, true, |search| {
        let shared = search.shared.lock().unwrap();
        let folder = shared.graph.spill.as_ref().unwrap().path.clone();
        let base =
            memory::estimated_parked_graph_bytes(&shared.graph, search.seen, shared.frontier_bytes)
                + std::mem::size_of::<Search<'_, '_>>()
                + search.explorer.parked_evaluator_bytes()
                + shared.graph.prepared_metadata.worker_property_bytes
                + memory::parked_thread_bytes();
        let reservation = search.reserve_sweep_temp(&shared).unwrap();
        let extra = search
            .seen
            .recent_sweep_reservation()
            .load(Ordering::Acquire);
        drop(reservation);
        drop(shared);

        let file = level_file::LevelWriter::create(folder.join("input"), 0, false)
            .unwrap()
            .finish(&mut |_| Ok(()))
            .unwrap();
        let mut writer = level_file::LevelWriter::create(folder.join("output"), 0, false).unwrap();
        let initial = writer.owned_bytes();
        writer
            .push(0, 0, &vec![1; 1 << 20], &mut |_| Ok(()))
            .unwrap();
        assert!(writer.owned_bytes() >= initial + (1 << 19));
        let level = search.seen.level_live_charge();
        let parked = file.owned_bytes();
        let level_total = parked + writer.owned_bytes();
        level.set(level_total);

        for must_refuse in [true, false] {
            let path = folder.join("empty-candidates");
            let mut candidates = candidates::LevelCands {
                prefix_tokens: Vec::new(),
                inline: Vec::new(),
                path: path.clone(),
                out: None,
                blocks: 0,
                bytes: 0,
                guesses: 0,
                segments: vec![Vec::new(); PARTITIONS],
                taken: vec![0; PARTITIONS],
                written: vec![0; PARTITIONS],
            };
            let pass = candidates.owned_bytes()
                + 2 * std::mem::size_of::<confirm::LateFile>()
                + path.with_file_name("late-000000").capacity()
                + path.with_file_name("decisions-000000").capacity();
            candidates.out = Some(Out::create(path, false).unwrap());
            search.seen_disk.files.lock().unwrap().level = Some(candidates);
            let current = base + level_total + pass;
            search.memory_limit = Some(current + extra - usize::from(must_refuse));
            search.sweep_ceiling = search.memory_limit;
            let result = search.confirm_pass(&file, &mut writer, 0, parked);
            if must_refuse {
                assert!(matches!(result, Err(SeenError::ConfiguredMemory {
                    current: charged, extra: reserved, limit
                }) if charged == current && reserved == extra && limit == current + extra - 1));
                assert_eq!(search.seen.recent_pinned(), 1);
            } else {
                match result {
                    Ok(confirm::PassEnd::Finished) => {}
                    Ok(confirm::PassEnd::Stopped) => {
                        panic!("confirmation stopped at the memory boundary")
                    }
                    Err(error) => panic!("a single charge for each live owner fits: {error}"),
                }
                assert_eq!(search.seen.recent_pinned(), 0);
            }
            assert_eq!(
                search
                    .seen
                    .recent_sweep_reservation()
                    .load(Ordering::Acquire),
                0
            );
        }
    });
}

#[test]
fn the_exact_sweep_reservation_is_the_need_of_the_sweep_not_twice_the_keys() {
    let entries = 458_639usize;
    let shape = |key_each: usize| visited::SweepShape {
        entries,
        key_bytes: entries * key_each,
        longest: key_each + 400,
        part_entries: entries / 256 * 3 / 2,
        part_key_bytes: entries / 256 * 3 / 2 * key_each,
    };
    let extra = exact_sweep_extra(shape(2_200), 80, 1 << 20, usize::MAX / 2);
    println!("exact sweep extra at 458,639 entries: {extra} B");
    let held = 1_150_031_398usize;
    assert!(extra < 500_000_000, "{extra}");
    assert!(held + extra < 2048 << 20, "{}", held + extra);
    let doubled = exact_sweep_extra(shape(4_400), 80, 1 << 20, usize::MAX / 2);
    assert!(doubled - extra < 10_000_000, "{}", doubled - extra);
    assert_eq!(
        exact_sweep_extra(visited::SweepShape::default(), 80, 0, 0),
        41 * 8
    );
}

#[test]
fn the_exact_sweep_reservation_is_counted_at_its_real_size() {
    let bare = |entries: usize| visited::SweepShape {
        entries,
        key_bytes: 0,
        longest: 0,
        part_entries: 0,
        part_key_bytes: 0,
    };
    let (one, two) = (
        exact_sweep_extra(bare(1_000_000), 80, 0, 0),
        exact_sweep_extra(bare(2_000_000), 80, 0, 0),
    );
    assert_eq!(
        two - one,
        1_000_000 * std::mem::size_of::<(Fingerprint, EncodedState)>()
    );
    let shape = |entries: usize, key_each: usize| visited::SweepShape {
        entries,
        key_bytes: entries * key_each,
        longest: key_each + 400,
        part_entries: entries / 256 * 3 / 2,
        part_key_bytes: entries / 256 * 3 / 2 * key_each,
    };
    assert_eq!(retained_bound(shape(1_000, 100), 100, false), 50);
    let kept = retained_bound(shape(3_526_655, 300), 192 << 20, true);
    assert!((300_000..340_000).contains(&kept), "{kept}");
    assert_eq!(retained_bound(shape(1_000, 300), 192 << 20, true), 1_000);
    let car = shape(3_526_655, 300);
    let extra = exact_sweep_extra(car, 80, 1 << 20, kept);
    println!("MultiCarElevator-sized exact sweep extra: {extra} B");
    assert!(extra < 400_000_000, "{extra}");
    assert!(
        Visited::exact_rebuild_charge(car.entries, kept)
            < Visited::exact_rebuild_charge(car.entries, usize::MAX / 2)
    );
}
