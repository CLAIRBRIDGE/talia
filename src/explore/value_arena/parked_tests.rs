use super::*;

pub(in crate::explore) fn retain_test_shard_capacity(arena: &ArenaStorage) -> usize {
    let empty_shard = arena
        .shards
        .iter()
        .position(|shard| shard.lock().unwrap().buckets.capacity() == 0)
        .expect("fixture needs an empty arena shard");

    let live_bytes = arena.allocated_bytes();
    let parked_bytes = arena.parked_bytes();
    let epoch = arena.next_epoch();
    for shard in &arena.shards {
        let shard = shard.lock().unwrap();
        for bucket in shard.buckets.values() {
            for allocation in bucket.as_slice() {
                allocation.header().mark.store(epoch, Ordering::Relaxed);
            }
        }
    }

    for index in 0..32u64 {
        let hash = index * SHARDS as u64 + empty_shard as u64;
        arena.intern_hashed(&index.to_le_bytes(), Kind::Strings, hash);
    }
    let usable = arena.shards[empty_shard].lock().unwrap().buckets.capacity();
    assert!((32..=64).contains(&usable));
    // SAFETY: Every preexisting allocation was marked, the added slices are
    // unreferenced, and workers are idle.
    unsafe { arena.sweep(epoch) };
    assert!(arena.shards[empty_shard].lock().unwrap().buckets.is_empty());
    assert_eq!(arena.allocated_bytes(), live_bytes);
    let floor = usable * (std::mem::size_of::<(u64, Bucket)>() + 1);
    assert!(arena.parked_bytes() >= parked_bytes + floor);
    floor
}

#[test]
fn parked_arena_retains_collision_spare_and_releases_shrunk_tables() {
    let arena = ValueArena::default();
    let root = arena.intern_hashed(b"root", Kind::Strings, 0);
    let one_slice = arena.allocated_bytes();
    let one_payload = arena.parked_bytes();
    for index in 0..128u64 {
        arena.intern_hashed(&index.to_le_bytes(), Kind::Strings, 0);
    }

    let epoch = arena.next_epoch();
    root.header().mark.store(epoch, Ordering::Relaxed);
    // SAFETY: Only the marked root survives and there are no workers.
    unsafe { arena.sweep(epoch) };
    assert_eq!(&*root, b"root");
    assert_eq!(arena.allocated_bytes(), one_slice);
    let collision_slots = {
        let shard = arena.shards[0].lock().unwrap();
        let Bucket::Many(collision) = &shard.buckets[&0] else {
            panic!("the surviving root remains in a collision record");
        };
        assert_eq!(collision.len(), 1);
        assert!(collision.capacity() >= 129);
        collision.capacity()
    };
    let collision_bytes = std::mem::size_of::<Vec<Allocation>>()
        + collision_slots * std::mem::size_of::<Allocation>();
    assert_eq!(arena.parked_bytes(), one_payload + collision_bytes);

    let arena = ValueArena::default();
    let empty = arena.parked_bytes();
    for index in 0..129u64 {
        arena.intern_hashed(&index.to_le_bytes(), Kind::Strings, index * SHARDS as u64);
    }
    assert!(arena.shards[0].lock().unwrap().buckets.capacity() > 129 + 64);
    let epoch = arena.next_epoch();
    // SAFETY: No handle into this arena survives and there are no workers.
    unsafe { arena.sweep(epoch) };
    assert_eq!(arena.shards[0].lock().unwrap().buckets.capacity(), 0);
    assert_eq!(arena.parked_bytes(), empty);
}
