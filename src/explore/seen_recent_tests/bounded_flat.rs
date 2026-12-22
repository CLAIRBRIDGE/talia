use super::fixture::with_unmoved_flat_search;
use super::*;
use crate::explore::visited::RecentAdmission;
use std::cell::Cell;
use std::collections::BTreeSet;

const ZERO: Fingerprint = Fingerprint(0, 0);
const SORT_BYTES: usize = 4 << 10;
const EXTRA_LIMIT: usize = 2 << 20;
const SHARD_SURVIVORS: usize = 4096;

fn fingerprint_row(fp: Fingerprint) -> Row {
    let mut row = [0; 16];
    row[..8].copy_from_slice(&fp.0.to_le_bytes());
    row[8..].copy_from_slice(&fp.1.to_le_bytes());
    Row::Fingerprint(row)
}

fn append_rows(shared: &mut Shared<'_>, fps: &[Fingerprint]) {
    let first = shared.graph.states.len();
    shared.graph.states.resize_rows(first + fps.len());
    for (offset, &fp) in fps.iter().enumerate() {
        shared
            .graph
            .states
            .set_row(first + offset, fingerprint_row(fp));
    }
}

fn root(shared: &Shared<'_>) -> Fingerprint {
    let StateTable::Fingerprints(rows) = &shared.graph.states else {
        panic!("expected fingerprint rows");
    };
    assert_eq!(rows.len(), 1);
    let row = &rows[0];
    Fingerprint(
        u64::from_le_bytes(row[..8].try_into().unwrap()),
        u64::from_le_bytes(row[8..].try_into().unwrap()),
    )
}

fn append_unmoved(search: &Search<'_, '_>, shared: &mut Shared<'_>, fps: &[Fingerprint]) {
    for &fp in fps {
        assert!(search.seen.flat_insert(fp), "duplicate fixture fingerprint");
    }
    append_rows(shared, fps);
}

fn filenames(path: &Path) -> Vec<PathBuf> {
    let mut names: Vec<_> = fs::read_dir(path)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    names.sort();
    names
}

#[derive(Debug, PartialEq, Eq)]
struct Publication {
    files: Vec<PathBuf>,
    disk_bytes: u64,
    runs: usize,
    run_bytes: usize,
    next_file: u64,
    cap: usize,
    headroom: usize,
    moved_at: usize,
}

fn publication(search: &Search<'_, '_>, shared: &Shared<'_>) -> Publication {
    let spill = shared.graph.spill.as_ref().unwrap();
    let files = search.seen_disk.files.lock().unwrap();
    Publication {
        files: filenames(&spill.path),
        disk_bytes: spill.used,
        runs: files.runs.iter().map(Vec::len).sum(),
        run_bytes: files.runs_memory_bytes(),
        next_file: files.next_file,
        cap: files.cap,
        headroom: files.headroom,
        moved_at: files.moved_at,
    }
}

fn assert_published<'model>(
    search: &Search<'_, 'model>,
    shared: &Shared<'model>,
    expected: &[Fingerprint],
) {
    search.check_stored(shared).unwrap();
    let files = search.seen_disk.files.lock().unwrap();
    let mut seen = BTreeSet::new();
    for (part, runs) in files.runs.iter().enumerate() {
        for meta in runs {
            assert_eq!(meta.kind, KIND_FP);
            assert_eq!(usize::from(meta.partition), part);
            assert!(meta.prefixes.len() <= 128, "unbounded kind-1 page index");
            assert!(meta.offsets.is_empty(), "fixed-width run retained offsets");
            let mut reader = super::super::runs::RunReader::open(meta).unwrap();
            let mut first = None;
            let mut previous = None;
            while let Some(entry) = reader.next().unwrap() {
                assert!(entry.key.is_none());
                assert_eq!(partition(entry.fp), part);
                assert!(previous.is_none_or(|fp| fp < entry.fp), "unsorted run");
                assert!(seen.insert(entry.fp), "fingerprint published twice");
                first.get_or_insert(entry.fp);
                previous = Some(entry.fp);
            }
            let file = meta.open().unwrap();
            for fp in [first.unwrap(), previous.unwrap()] {
                assert!(
                    meta.pages_of(fp).any(|page| meta
                        .read_page(&file, page)
                        .unwrap()
                        .iter()
                        .any(|entry| entry.fp == fp)),
                    "targeted reader missed a boundary fingerprint {fp:032x}"
                );
            }
        }
    }
    let expected: BTreeSet<_> = expected.iter().copied().map(fp_word).collect();
    assert_eq!(expected.len(), shared.graph.states.len());
    assert_eq!(seen, expected);
    assert_eq!(
        search
            .seen
            .recent_sweep_reservation()
            .load(Ordering::Acquire),
        0
    );
}

fn refused(result: Result<(), SeenError>) -> (usize, usize, usize) {
    match result {
        Err(SeenError::ConfiguredMemory {
            current,
            extra,
            limit,
        }) => (current, extra, limit),
        other => panic!("expected a configured-memory refusal, got {other:?}"),
    }
}

fn check_observation(current: usize, reserved: usize) -> flat::SweepObservation {
    let observed = flat::sweep_observation();
    assert_eq!(observed.current_bytes, current);
    assert_eq!(observed.reserved_extra_bytes, reserved);
    assert!(observed.peak_extra_bytes <= reserved);
    assert!(observed.sort_bytes > 0 && observed.sort_bytes <= SORT_BYTES);
    assert!(observed.transport_bytes > 0);
    assert!(observed.run_metadata_bytes > 0);
    assert!(observed.peak_extra_bytes >= observed.transport_bytes + observed.sort_bytes);
    observed
}

#[test]
fn bounded_flat_initial_move_spans_many_sort_pieces_at_the_byte_boundary() {
    let _slabs = row_slab::test_pin::pin(0);
    flat::set_sort_limit_bytes(SORT_BYTES);
    for count in [1025, 33_025] {
        with_unmoved_flat_search(false, |search| {
            let mut shared = search.shared.lock().unwrap();
            let first = root(&shared);
            let fps: Vec<_> = (0..count).rev().map(|low| Fingerprint(0, low)).collect();
            assert!(count as usize * 16 > SORT_BYTES);
            append_unmoved(search, &mut shared, &fps);
            assert_eq!(search.seen.flat_load().0, count as usize + 1);
            assert!(!search.seen.flat_insert(ZERO));
            let before = publication(search, &shared);
            let folder = shared.graph.spill.as_ref().unwrap().path.clone();
            assert!(!search.seen_disk.is_on());

            search.memory_limit = Some(1);
            search.sweep_ceiling = search.memory_limit;
            let (current, reserve, _) = refused(search.move_seen(&mut shared, "test"));
            assert!(
                reserve <= EXTRA_LIMIT,
                "admission used {reserve} extra bytes"
            );
            search.memory_limit = Some(current + reserve - 1);
            search.sweep_ceiling = search.memory_limit;
            assert_eq!(
                refused(search.move_seen(&mut shared, "test")),
                (current, reserve, current + reserve - 1)
            );
            assert_eq!(publication(search, &shared), before);
            assert!(!search.seen_disk.is_on());
            assert!(fps.iter().all(|&fp| search.seen.flat_contains(fp)));
            assert_eq!(
                search
                    .seen
                    .recent_sweep_reservation()
                    .load(Ordering::Acquire),
                0
            );

            search.memory_limit = Some(current + reserve);
            search.sweep_ceiling = search.memory_limit;
            search.move_seen(&mut shared, "test").unwrap();
            assert!(search.seen_disk.is_on());
            assert_eq!(search.seen.flat_load(), (0, 0, 0));
            let observed = check_observation(current, reserve);
            assert_eq!(observed.retention_scratch_bytes, 0);
            assert_eq!(observed.retention_old_new_bytes, 0);
            assert_published(search, &shared, &[&[first], fps.as_slice()].concat());

            drop(shared.graph.spill.take());
            assert!(!folder.exists());
        });
    }
}

#[test]
fn bounded_flat_retain_and_release_limit_concentrated_growth_and_keep_wait_identity() {
    let _slabs = row_slab::test_pin::pin(0);
    flat::set_sort_limit_bytes(SORT_BYTES);
    for cache_off in [false, true] {
        let previous_peak = Cell::new(None);
        for count in [8193, 16_385] {
            with_unmoved_flat_search(cache_off, |search| {
                let mut shared = search.shared.lock().unwrap();
                let first = root(&shared);
                append_unmoved(search, &mut shared, &[ZERO]);
                search.move_seen(&mut shared, "test").unwrap();
                search.seen_disk.files.lock().unwrap().cap = 2 * (SHARD_SURVIVORS + 1000);

                let pins: Vec<_> = (1..=count).rev().map(|low| Fingerprint(0, low)).collect();
                for &fp in &pins {
                    search.seen.recent_pin_flat(fp);
                }
                append_rows(&mut shared, &pins);
                search.seen.recent_age_rebase(1);
                let key = parked_key(search, '7');
                let wait = Fingerprint(0, u64::MAX);
                let admit = |fp, position, t, token| {
                    search
                        .seen
                        .recent_admit(fp, &key, position, t, &|| Ok(token))
                        .unwrap()
                };
                assert_eq!(admit(wait, 7, 3, 100), RecentAdmission::Candidate(100));
                assert_eq!(admit(wait, 7, 1, 101), RecentAdmission::Candidate(101));
                assert_eq!(admit(ZERO, 9, 0, 102), RecentAdmission::Candidate(102));
                search.seen.recent_decide(ZERO, None, 102, true);
                assert!(search.seen.flat_recent_holds(ZERO));
                assert!(!search.seen.flat_recent_holds(wait));
                assert_eq!(search.seen.recent_waits(), 1);
                assert_eq!(search.seen.recent_pinned(), pins.len());
                let before = publication(search, &shared);

                search.memory_limit = Some(1);
                search.sweep_ceiling = search.memory_limit;
                let (current, reserve, _) =
                    refused(search.publish_sweep(&mut shared, !cache_off).map(|_| ()));
                assert!(
                    reserve <= EXTRA_LIMIT,
                    "admission used {reserve} extra bytes"
                );
                search.memory_limit = Some(current + reserve - 1);
                search.sweep_ceiling = search.memory_limit;
                assert_eq!(
                    refused(search.publish_sweep(&mut shared, !cache_off).map(|_| ())),
                    (current, reserve, current + reserve - 1)
                );
                assert_eq!(publication(search, &shared), before);
                assert!(pins.iter().all(|&fp| search.seen.flat_contains(fp)));
                assert_eq!(search.seen.recent_waits(), 1);
                assert_eq!(
                    search
                        .seen
                        .recent_sweep_reservation()
                        .load(Ordering::Acquire),
                    0
                );

                search.memory_limit = Some(current + reserve);
                search.sweep_ceiling = search.memory_limit;
                if cache_off {
                    search.publish_sweep(&mut shared, false).unwrap();
                } else {
                    search.sweep(&mut shared).unwrap();
                }
                let observed = check_observation(current, reserve);
                let growth = (
                    observed.retention_scratch_bytes,
                    observed.retention_old_new_bytes,
                );
                if cache_off {
                    assert_eq!(growth, (0, 0));
                    assert_eq!(search.seen.flat_load(), (0, 0, 0));
                    search.seen.recent_decide(wait, None, 101, true);
                    assert!(!search.seen.flat_recent_holds(wait));
                    assert_eq!(admit(wait, 7, 2, 201), RecentAdmission::Candidate(201));
                    search.seen.recent_decide(wait, None, 101, true);
                    assert!(!search.seen.flat_recent_holds(wait));
                } else {
                    assert!(growth.1 > 0);
                    if let Some(prior) = previous_peak.replace(Some(growth)) {
                        assert_eq!(growth, prior, "new allocation grew with the old shard");
                    }
                    assert_eq!(search.seen.flat_load().0, SHARD_SURVIVORS);
                    assert_eq!(search.seen.recent_waits(), 1);
                    assert!(search.seen.flat_recent_holds(ZERO));
                    assert_eq!(admit(wait, 7, 2, 200), RecentAdmission::Duplicate);
                    search.seen.recent_decide(wait, None, 100, true);
                    assert!(!search.seen.flat_recent_holds(wait));
                    search.seen.recent_decide(wait, None, 101, true);
                    assert!(search.seen.flat_recent_holds(wait));
                }
                assert_eq!(search.seen.recent_pinned(), 0);
                assert_published(search, &shared, &[&[first, ZERO], pins.as_slice()].concat());
            });
        }
    }
}

#[test]
fn bounded_flat_disk_refusal_discards_a_finished_private_run_and_its_credit() {
    let _slabs = row_slab::test_pin::pin(0);
    flat::set_sort_limit_bytes(SORT_BYTES);
    for moved in [false, true] {
        with_unmoved_flat_search(false, |search| {
            let mut shared = search.shared.lock().unwrap();
            let first = root(&shared);
            if moved {
                search.move_seen(&mut shared, "test").unwrap();
            }
            let mut pins: Vec<_> = (0..1025).map(|low| Fingerprint(0, low)).collect();
            pins.push(Fingerprint(128 << 56, 0));
            if moved {
                for &fp in &pins {
                    search.seen.recent_pin_flat(fp);
                }
                append_rows(&mut shared, &pins);
            } else {
                append_unmoved(search, &mut shared, &pins);
            }
            let before = publication(search, &shared);
            let first_run = 1025 + u64::from(!moved && partition(fp_word(first)) == 0);
            shared.graph.spill.as_mut().unwrap().limit = before.disk_bytes + kind1_bytes(first_run);

            let result = if moved {
                search.sweep(&mut shared).map(|_| ())
            } else {
                search.move_seen(&mut shared, "test")
            };
            let error = result.unwrap_err();
            assert!(
                error.to_string().contains("spill disk limit reached"),
                "{error}"
            );
            let after = publication(search, &shared);
            assert!(after.next_file >= before.next_file + 2);
            assert_eq!(after.files, before.files);
            assert_eq!(after.disk_bytes, before.disk_bytes);
            assert_eq!(after.runs, before.runs);
            assert!(pins.iter().all(|&fp| search.seen.flat_contains(fp)));
            assert_eq!(
                search
                    .seen
                    .recent_sweep_reservation()
                    .load(Ordering::Acquire),
                0
            );
            search.stop_seen(&mut shared, error);
            assert!(search.stopped.load(Ordering::Relaxed));
            assert!(shared.graph.error.is_some());
        });
    }
}
