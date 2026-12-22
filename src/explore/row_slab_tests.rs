use super::*;

pub(super) fn alone(module: &str, name: &str) -> bool {
    AVAILABLE && crate::test_tools::own_process::proceed(module, name)
}

const PER_SLAB: usize = SLAB_BYTES / MAX_SLAB_ROW - 1;

fn row(len: usize, fill: u8) -> RowBlock {
    RowBlock::copy(&vec![fill; len]).settled()
}

#[test]
fn a_row_is_settled_in_the_open_slab_and_reads_back() {
    if !alone(
        module_path!(),
        "a_row_is_settled_in_the_open_slab_and_reads_back",
    ) {
        return;
    }
    set_enabled(true);
    let before = mapped_slabs();
    let candidate = RowBlock::tagged(9, &[2; 30]);
    assert!(!candidate.in_a_slab(), "a candidate is a heap row");
    assert_eq!(mapped_slabs(), before, "a candidate maps nothing");
    let a = row(40, 1);
    let b = candidate.settled();
    assert!(a.in_a_slab() && b.in_a_slab());
    assert_eq!(&*a, &[1; 40][..]);
    assert_eq!(b[0], 9);
    assert_eq!(&b[1..], &[2; 30][..]);
    assert_eq!(
        slab_of(a.as_ptr()),
        slab_of(b.as_ptr()),
        "one slab, bump writes"
    );
    assert_eq!(mapped_slabs(), before + 1);
    assert!(candidate.settled().ptr_eq(&b));
    let copy = a.clone();
    assert!(copy.ptr_eq(&a) && !copy.ptr_eq(&b));
    assert_eq!((a.heap_len(), candidate.heap_len()), (0, 31));
    drop((a, b, copy, candidate));
    assert_eq!(mapped_slabs(), before + 1);
    release_thread_slab();
    assert_eq!(mapped_slabs(), before);
}

#[test]
fn a_closed_slab_is_unmapped_when_its_last_row_drops() {
    if !alone(
        module_path!(),
        "a_closed_slab_is_unmapped_when_its_last_row_drops",
    ) {
        return;
    }
    set_enabled(true);
    let before = mapped_slabs();
    let kept = row(100, 3);
    release_thread_slab();
    assert_eq!(mapped_slabs(), before + 1, "a live row holds its slab");
    let clone = kept.clone();
    drop(kept);
    assert_eq!(mapped_slabs(), before + 1, "the clone holds the slab");
    assert_eq!(&*clone, &[3; 100][..]);
    drop(clone);
    assert_eq!(mapped_slabs(), before);
}

#[test]
fn a_row_that_does_not_fit_opens_a_new_slab() {
    if !alone(module_path!(), "a_row_that_does_not_fit_opens_a_new_slab") {
        return;
    }
    set_enabled(true);
    let before = mapped_slabs();
    let first: Vec<RowBlock> = (0..PER_SLAB).map(|_| row(MAX_SLAB_ROW, 1)).collect();
    let third = row(MAX_SLAB_ROW, 3);
    assert!(
        first
            .iter()
            .all(|row| slab_of(row.as_ptr()) == slab_of(first[0].as_ptr()))
    );
    assert_ne!(slab_of(first[0].as_ptr()), slab_of(third.as_ptr()));
    assert_eq!(mapped_slabs(), before + 2);
    release_thread_slab();
    drop(first);
    assert_eq!(
        mapped_slabs(),
        before + 1,
        "the full slab goes at its last row"
    );
    drop(third);
    assert_eq!(mapped_slabs(), before);
}

#[test]
fn a_large_row_a_row_with_slabs_off_and_a_cached_row_are_heap_blocks() {
    if !alone(
        module_path!(),
        "a_large_row_a_row_with_slabs_off_and_a_cached_row_are_heap_blocks",
    ) {
        return;
    }
    set_enabled(true);
    let before = mapped_slabs();
    let large = row(MAX_SLAB_ROW + 1, 4);
    assert!(!large.in_a_slab());
    assert_eq!(large.len(), MAX_SLAB_ROW + 1);
    let stored = row(50, 7);
    let cached = stored.on_heap();
    assert!(stored.in_a_slab() && !cached.in_a_slab() && *cached == *stored);
    set_enabled(false);
    let off = RowBlock::tagged(5, &[6; 20]).settled();
    assert!(!off.in_a_slab());
    assert_eq!((off[0], off.len()), (5, 21));
    let clone = off.clone();
    assert!(clone.ptr_eq(&off));
    drop((large, off, clone, stored, cached));
    set_enabled(true);
    release_thread_slab();
    assert_eq!(mapped_slabs(), before);
}

#[test]
fn only_kept_rows_take_slab_space() {
    if !alone(module_path!(), "only_kept_rows_take_slab_space") {
        return;
    }
    set_enabled(true);
    let before = mapped_slabs();
    let mut kept = vec![];
    for at in 0..100_000u32 {
        let mut bytes = vec![0; 150];
        bytes[..4].copy_from_slice(&at.to_le_bytes());
        let candidate = EncodedState::from_slice(&bytes);
        if at % 10 == 0 {
            kept.push(candidate.settled());
        }
    }
    let kept_bytes = 10_000 * 150;
    assert!(
        mapped_slabs() - before <= kept_bytes / SLAB_BYTES + 2,
        "{} slabs",
        mapped_slabs() - before
    );
    assert!(kept.iter().enumerate().all(|(at, row)| {
        row.as_bytes()[..4] == (10 * at as u32).to_le_bytes() && row.block_bytes() == 0
    }));
    drop(kept);
    release_thread_slab();
    assert_eq!(mapped_slabs(), before);
}

#[test]
fn the_estimate_counts_each_mapped_slab_whole() {
    if !alone(module_path!(), "the_estimate_counts_each_mapped_slab_whole") {
        return;
    }
    set_enabled(true);
    let before = mapped_slabs();
    let rows: Vec<RowBlock> = (0..PER_SLAB + 9).map(|_| row(MAX_SLAB_ROW, 1)).collect();
    release_thread_slab();
    let pinned: Vec<RowBlock> = rows.iter().step_by(PER_SLAB).cloned().collect();
    drop(rows);
    assert_eq!(mapped_slabs() - before, pinned.len());
    let counted: usize = pinned.iter().map(RowBlock::heap_len).sum();
    assert_eq!(counted, 0);
    assert!(mapped_slab_bytes() >= pinned.len() * SLAB_BYTES);
    drop(pinned);
    assert_eq!(mapped_slabs(), before);
}

#[test]
fn a_kept_row_reads_back_while_other_slabs_come_and_go() {
    if !alone(
        module_path!(),
        "a_kept_row_reads_back_while_other_slabs_come_and_go",
    ) {
        return;
    }
    set_enabled(true);
    let kept = row(200, 8);
    release_thread_slab();
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for _ in 0..200 {
                drop(row(MAX_SLAB_ROW, 9));
                release_thread_slab();
            }
        });
    });
    assert!(kept.iter().all(|&byte| byte == 8));
}

#[test]
fn rows_dropped_on_other_threads_unmap_the_slab() {
    if !alone(
        module_path!(),
        "rows_dropped_on_other_threads_unmap_the_slab",
    ) {
        return;
    }
    set_enabled(true);
    let before = mapped_slabs();
    let rows: Vec<RowBlock> = (0..1000).map(|at| row(50, at as u8)).collect();
    release_thread_slab();
    let left = std::thread::scope(|scope| {
        let mut rows = rows;
        let tail = rows.split_off(500);
        let handle = scope.spawn(move || drop(tail));
        let clones: Vec<RowBlock> = rows.iter().map(RowBlock::clone).collect();
        drop(rows);
        handle.join().unwrap();
        clones
    });
    assert_eq!(mapped_slabs(), before + 1);
    assert!(left.iter().enumerate().all(|(at, row)| row[0] == at as u8));
    drop(left);
    assert_eq!(mapped_slabs(), before);
}

#[test]
fn many_threads_write_and_drop_rows_of_each_other() {
    if !alone(
        module_path!(),
        "many_threads_write_and_drop_rows_of_each_other",
    ) {
        return;
    }
    set_enabled(true);
    let before = mapped_slabs();
    let made: Vec<Vec<RowBlock>> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..8u8)
            .map(|thread| {
                scope.spawn(move || {
                    (0..20_000)
                        .map(|_| row(16 + usize::from(thread), thread))
                        .collect()
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| handle.join().unwrap())
            .collect()
    });
    assert!(mapped_slabs() >= before + 8);
    std::thread::scope(|scope| {
        let mut made = made;
        made.rotate_left(1);
        for (thread, rows) in made.into_iter().enumerate() {
            scope.spawn(move || {
                let owner = ((thread + 1) % 8) as u8;
                let more: Vec<RowBlock> = (0..1000).map(|_| row(40, thread as u8)).collect();
                assert!(rows.iter().all(|row| row.len() == 16 + usize::from(owner)));
                assert!(rows.iter().all(|row| row.iter().all(|&byte| byte == owner)));
                drop(rows);
                assert!(
                    more.iter()
                        .all(|row| row.iter().all(|&byte| byte == thread as u8))
                );
                drop(more);
                release_thread_slab();
            });
        }
    });
    assert_eq!(mapped_slabs(), before);
}

#[path = "row_slab_search_tests.rs"]
mod search;

#[test]
fn a_remembered_heap_block_is_never_taken_for_another_row() {
    if !alone(
        module_path!(),
        "a_remembered_heap_block_is_never_taken_for_another_row",
    ) {
        return;
    }
    set_enabled(true);
    let first = RowBlock::copy(&[1; 60]);
    let settled = first.settled();
    assert!(first.clone().settled().ptr_eq(&settled));
    drop(first);
    for at in 0..1000u32 {
        let mut bytes = vec![2; 60];
        bytes[..4].copy_from_slice(&at.to_le_bytes());
        let stored = RowBlock::copy(&bytes).settled();
        assert_eq!(&*stored, &bytes[..], "row {at}");
        assert!(!stored.ptr_eq(&settled));
    }
    assert_eq!(&*settled, &[1; 60][..]);
    drop(settled);
    release_thread_slab();
}
