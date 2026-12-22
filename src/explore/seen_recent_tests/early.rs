use super::fixture::with_unmoved_flat_search;
use super::*;

#[test]
fn the_early_rule_sweeps_when_the_next_table_passes_the_limit() {
    let _slabs = row_slab::test_pin::pin(0);
    assert!(!early_rule(100, 100, None, 5));
    assert!(!early_rule(100, 100, Some(0), 5));
    assert!(!early_rule(100, 50, Some(150), 5));
    assert!(early_rule(100, 51, Some(150), 5));
    assert!(!early_rule(100, 51, Some(150), 0));
    assert!(early_rule(usize::MAX, 1, Some(usize::MAX - 1), 1));
}

#[test]
fn an_early_entry_moves_the_table_without_a_count_cap() {
    let _slabs = row_slab::test_pin::pin(0);
    with_unmoved_flat_search(false, |search| {
        let mut shared = search.shared.lock().unwrap();
        assert!(!search.seen_disk.is_on());
        let states = shared.graph.states.len();
        assert!(states > 0, "the initial states are stored");
        search
            .enter_candidate_mode(&mut shared, "test", EntryIds::No)
            .unwrap();
        assert!(search.seen_disk.is_on());
        {
            let files = search.seen_disk.files.lock().unwrap();
            assert!(files.early);
            assert_eq!(files.cap, EARLY_CAP);
            assert_eq!(files.headroom, EARLY_CAP / 16);
            assert_eq!(files.moved_at, states);
            let entries: u64 = files.runs.iter().flatten().map(|run| run.entries).sum();
            assert_eq!(entries, states as u64);
        }
        assert_eq!(search.seen.recent_pinned(), 0);
        search.check_stored(&shared).unwrap();
        search.sweep_if_full(&mut shared).unwrap();
        assert_eq!(search.seen_disk.files.lock().unwrap().sweeps, 0);
        let before: usize = search
            .seen_disk
            .files
            .lock()
            .unwrap()
            .runs
            .iter()
            .map(Vec::len)
            .sum();
        search
            .enter_candidate_mode(&mut shared, "test", EntryIds::No)
            .unwrap();
        let after: usize = search
            .seen_disk
            .files
            .lock()
            .unwrap()
            .runs
            .iter()
            .map(Vec::len)
            .sum();
        assert_eq!(before, after);
    });
    with_unmoved_flat_search(false, |search| {
        let mut shared = search.shared.lock().unwrap();
        search.move_seen(&mut shared, "test").unwrap();
        let files = search.seen_disk.files.lock().unwrap();
        assert!(!files.early);
        assert!(files.cap < EARLY_CAP);
    });
}
