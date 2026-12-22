use super::*;

#[test]
fn swiss_table_charge_covers_fixture_buckets_and_saturates() {
    type Entry = (Fingerprint, Slot);
    let fixture = 4 * std::mem::size_of::<Entry>() + 4 + 16;
    assert!(hash_capacity_charge::<Entry>(3) >= fixture);
    assert_eq!(hash_capacity_charge::<Entry>(0), 0);
    assert_eq!(hash_capacity_charge::<Entry>(usize::MAX), usize::MAX);
    let mut table: HashMap<Fingerprint, Slot> = HashMap::default();
    let mut prior = 0;
    for n in 0..300u64 {
        table.insert(
            Fingerprint(0, n),
            Slot {
                key: None,
                claim: None,
                recent: RecentKind::Pinned(NO_ID),
                epoch: 40,
            },
        );
        let cap = table.capacity();
        assert!(cap >= prior);
        prior = cap;
        let buckets = if cap < 8 { cap + 1 } else { cap * 8 / 7 };
        assert!(
            buckets.is_power_of_two(),
            "unexpected SwissTable capacity {cap}"
        );
        let ledger = buckets * (std::mem::size_of::<Entry>() + 1) + 16;
        assert!(hash_capacity_charge::<Entry>(cap) >= ledger);
    }
}

#[test]
fn exact_cap_excludes_run_metadata_and_temporary_reservation() {
    let seen = r(true);
    let key = long_key(13);
    seen.recent_insert_key(Fingerprint(0, 1), &key);
    let charge = seen.recent_bytes();
    seen.set_recent_run_bytes(1234);
    seen.recent_sweep_reservation()
        .store(5678, Ordering::Relaxed);
    assert_eq!(seen.recent_bytes(), charge);
    assert!(
        seen.estimated_bytes()
            >= charge
                .saturating_sub(
                    seen.recent_slabs
                        .lock()
                        .unwrap()
                        .len()
                        .saturating_mul(crate::explore::row_slab::SLAB_BYTES),
                )
                .saturating_add(1234 + 5678)
    );
    seen.set_recent_run_bytes(usize::MAX);
    seen.recent_sweep_reservation()
        .store(usize::MAX, Ordering::Relaxed);
    assert_eq!(seen.estimated_bytes(), usize::MAX);
    assert_eq!(seen.recent_bytes(), charge);
    seen.recent_sweep_reservation().store(0, Ordering::Relaxed);
}

#[test]
fn rebuild_reserve_covers_live_collision_maps_and_slab_set() {
    let seen = r(true);
    let fp = Fingerprint(0, 0);
    for n in 0..20u8 {
        seen.recent_insert_key(fp, &long_key(n));
    }
    let mut replacement = VisitedShard::default();
    let mut slabs = std::collections::HashSet::new();
    let shard = seen.shards[0].lock().unwrap();
    for (fingerprint, old) in shard.primary.iter().chain(
        shard
            .collisions
            .iter()
            .flat_map(|(f, slots)| slots.iter().map(move |slot| (f, slot))),
    ) {
        let key = old.key.as_ref().unwrap().clone();
        if let Some(id) = key.slab_identity() {
            slabs.insert(id);
        }
        replacement.key_bytes += key.allocated_bytes();
        replacement.claimless += 1;
        let slot = Slot {
            key: Some(key),
            claim: None,
            recent: old.recent,
            epoch: old.epoch,
        };
        match replacement.primary.entry(*fingerprint) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(slot);
            }
            std::collections::hash_map::Entry::Occupied(_) => {
                let slots = replacement.collisions.entry(*fingerprint).or_default();
                let before = slots.capacity();
                slots.push(slot);
                replacement.collision_entries += 1;
                replacement.collision_capacity += slots.capacity() - before;
            }
        }
    }
    let replacement_charge =
        replacement.estimated_bytes() + hash_capacity_charge::<usize>(slabs.capacity());
    let reserve = Visited::recent_rebuild_charge(20);
    assert!(reserve >= replacement_charge);
    let old_charge = shard.estimated_bytes();
    seen.recent_sweep_reservation()
        .store(reserve, Ordering::Relaxed);
    assert!(seen.estimated_bytes() >= old_charge + replacement_charge);
    seen.recent_sweep_reservation().store(0, Ordering::Relaxed);
}

#[test]
fn collision_charge_covers_independent_bucket_and_slab_ledger() {
    fn swiss_bytes(capacity: usize, item_size: usize) -> usize {
        if capacity == 0 {
            return 0;
        }
        let buckets = if capacity < 8 {
            capacity + 1
        } else {
            capacity * 8 / 7
        };
        assert!(buckets.is_power_of_two());
        buckets * (item_size + 1) + 16
    }
    let seen = r(true);
    let zero = Fingerprint(0, 0);
    seen.recent_insert_key(zero, &long_key(0));
    for n in 1..20u8 {
        seen.recent_admit(zero, &long_key(n), n as u32, 0, &|| Ok(n as u64))
            .unwrap();
    }
    let (mut ledger, collision_capacity) = {
        let shard = seen.shards[0].lock().unwrap();
        let slots = shard.collisions.get(&zero).unwrap();
        assert!(slots.capacity() > slots.len());
        let keys: usize = shard
            .primary
            .values()
            .chain(shard.collisions.values().flatten())
            .map(|slot| slot.key.as_ref().unwrap().allocated_bytes())
            .sum();
        (
            keys + swiss_bytes(
                shard.primary.capacity(),
                std::mem::size_of::<(Fingerprint, Slot)>(),
            ) + swiss_bytes(
                shard.collisions.capacity(),
                std::mem::size_of::<(Fingerprint, Vec<Slot>)>(),
            ) + slots.capacity() * std::mem::size_of::<Slot>(),
            slots.capacity(),
        )
    };
    assert!(collision_capacity >= 19);
    let slabs = seen.recent_slabs.lock().unwrap();
    ledger += swiss_bytes(slabs.capacity(), std::mem::size_of::<usize>())
        + slabs.len() * crate::explore::row_slab::SLAB_BYTES;
    drop(slabs);
    assert_eq!(seen.recent_waits(), 19);
    assert!(seen.recent_bytes() >= ledger);
}

#[cfg(all(feature = "native", unix, not(target_arch = "wasm32")))]
#[test]
fn shared_slab_is_charged_once_across_rebuild_and_other_owner() {
    let seen = r(true);
    let first = long_key(11);
    let second = long_key(12);
    let first_fp = Fingerprint(0, 1);
    let second_fp = Fingerprint(0, 2);
    seen.recent_insert_key(first_fp, &first);
    seen.recent_insert_key(second_fp, &second);
    let other = {
        let shard = seen.shards[0].lock().unwrap();
        let a = shard.primary.get(&first_fp).unwrap().key.as_ref().unwrap();
        let b = shard.primary.get(&second_fp).unwrap().key.as_ref().unwrap();
        assert!(a.slab_identity().is_some());
        assert_eq!(a.slab_identity(), b.slab_identity());
        a.clone()
    };
    assert_eq!(
        seen.recent_bytes() - seen.estimated_bytes(),
        crate::explore::row_slab::SLAB_BYTES
    );
    seen.exact_retain_after_sweep(2, false, true).unwrap();
    assert_eq!(seen.recent_len(), 1);
    assert_eq!(
        seen.recent_bytes() - seen.estimated_bytes(),
        crate::explore::row_slab::SLAB_BYTES
    );
    assert_eq!(other.as_bytes(), first.as_bytes());
    seen.recent_clear();
    assert_eq!(other.as_bytes(), first.as_bytes());
}

#[test]
fn r_slots_hold_no_claim_block() {
    use std::{alloc::Layout, collections::HashSet, mem::size_of};

    let (before, after) = (
        Visited::with_shards(Some(4), true),
        Visited::with_shards(Some(4), true),
    );
    for n in 0..100 {
        let key = long_key(n);
        let fp = before.key_fingerprint(&key);
        before.claim_fingerprint(&key, fp).unwrap();
        after.recent_insert_key(fp, &key);
    }
    assert_eq!(after.recent_len(), 100);
    let mut slab_ids = HashSet::new();
    let mut claims = 0;
    let mut claim_bytes = 0;
    let mut before_key_bytes = 0;
    let mut after_key_bytes = 0;
    let key_charge = |key: &EncodedState| {
        size_of::<EncodedState>() + key.slab_identity().map_or(key.as_bytes().len(), |_| 0)
    };
    for (old, recent) in before.shards.iter().zip(&after.shards) {
        let old = old.lock().unwrap();
        let recent = recent.lock().unwrap();
        assert_eq!(old.primary.capacity(), recent.primary.capacity());
        assert_eq!(old.primary.len(), recent.primary.len());
        assert_eq!(old.collisions.capacity(), 0);
        assert_eq!(recent.collisions.capacity(), 0);
        for (fp, slot) in &old.primary {
            let claim = slot.claim.as_ref().unwrap();
            assert_eq!(Arc::strong_count(claim), 1);
            let (layout, _) = Layout::new::<[AtomicUsize; 2]>()
                .extend(Layout::for_value(claim.as_ref()))
                .unwrap();
            claims += 1;
            claim_bytes += layout.pad_to_align().size();

            let newer = &recent.primary[fp];
            assert!(newer.claim.is_none());
            let old_key = slot.key.as_ref().unwrap();
            let new_key = newer.key.as_ref().unwrap();
            assert_eq!(old_key, new_key);
            before_key_bytes += key_charge(old_key);
            after_key_bytes += key_charge(new_key);
            slab_ids.extend(new_key.slab_identity());
        }
    }
    assert_eq!(claims, 100);
    assert_eq!(
        before.estimated_bytes() - before_key_bytes,
        after.old_table_bytes() - after_key_bytes + claim_bytes
    );
    let capacity = {
        let index = after.recent_slabs.lock().unwrap();
        assert_eq!(*index, slab_ids);
        index.capacity()
    };
    let index_charge = after.estimated_bytes() - after.old_table_bytes();
    if capacity == 0 {
        assert_eq!(index_charge, 0);
    } else {
        let buckets = if capacity < 8 {
            capacity + 1
        } else {
            capacity * 8 / 7
        };
        let bytes_per_bucket = size_of::<usize>() + 1;
        let layout = (buckets * size_of::<usize>()).next_multiple_of(16) + buckets + 16;
        let upper = layout + (2 * capacity - buckets) * bytes_per_bucket + 16;
        assert!((layout..=upper).contains(&index_charge), "{index_charge}");
    }
    assert_eq!(
        after.recent_bytes() - after.estimated_bytes(),
        slab_ids.len() * crate::explore::row_slab::SLAB_BYTES
    );
    let taken = after.recent_take_sorted();
    assert_eq!(taken.len(), 100);
    assert!(
        taken
            .iter()
            .all(|(fp, key)| *fp == after.key_fingerprint(key))
    );
}

#[test]
fn a_swept_r_has_no_size_left() {
    let seen = Visited::with_shards(Some(4), true);
    for round in 0..2 {
        for n in 0..100 {
            let key = long_key(n);
            seen.recent_insert_key(seen.key_fingerprint(&key), &key);
        }
        assert_eq!(seen.recent_len(), 100, "round {round}");
        assert!(seen.estimated_bytes() > 0);
        assert!(seen.recent_bytes() >= seen.estimated_bytes());
        let counted = seen.recent_slab_keys();
        let taken = seen.recent_take_sorted();
        assert_eq!(taken.len(), 100, "round {round}");
        let in_slabs = taken.iter().filter(|(_, key)| key.slab_bytes() > 0).count();
        assert_eq!(in_slabs, counted, "round {round}");
        assert_eq!(seen.recent_slab_keys(), 0, "round {round}");
        drop(taken);
        assert_eq!(seen.recent_len(), 0, "round {round}");
        assert_eq!(seen.estimated_bytes(), 0, "round {round}: capacity kept");
        assert_eq!(seen.recent_bytes(), 0, "round {round}: slab bytes kept");
    }
}

#[test]
fn r_counts_the_keys_that_live_in_slabs() {
    let seen = Visited::with_shards(Some(4), true);
    for n in 0..50 {
        let key = long_key(n);
        seen.recent_insert_key(seen.key_fingerprint(&key), &key);
    }
    let counted = seen.recent_slab_keys();
    let held: usize = seen
        .shards
        .iter()
        .map(|shard| {
            let shard = shard.lock().unwrap();
            let slots = shard
                .primary
                .values()
                .chain(shard.collisions.values().flatten());
            slots
                .filter(|slot| slot.key.as_ref().is_some_and(|key| key.slab_bytes() > 0))
                .count()
        })
        .sum();
    assert_eq!(counted, held);
    if counted > 0 {
        let slabs = {
            let slabs = seen.recent_slabs.lock().unwrap();
            slabs.len()
        };
        assert_eq!(
            seen.recent_bytes(),
            seen.estimated_bytes() + slabs * crate::explore::row_slab::SLAB_BYTES
        );
    }
}
