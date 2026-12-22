use super::*;
use std::collections::HashSet as PlainSet;

#[test]
fn pending_new_later_worker_arrives_first_but_earlier_parent_wins() {
    use std::sync::mpsc::sync_channel;
    for fp in [Fingerprint(0, 0), Fingerprint(2, 7)] {
        let seen = FlatSeen::new(0);
        let clock = RecentClock::new();
        let (send, recv) = sync_channel(0);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                assert_eq!(
                    seen.admit_claim(fp, (9, 0), &|| Ok(17), &clock, None, true)
                        .unwrap(),
                    RecentAdmission::PendingNew(17)
                );
                send.send(()).unwrap();
            });
            let (seen, clock) = (&seen, &clock);
            scope.spawn(move || {
                recv.recv().unwrap();
                assert!(!seen.recent_holds(fp, clock));
                for at in [(3, 7), (3, 2), (8, 0)] {
                    assert_eq!(
                        seen.admit_claim(fp, at, &|| panic!("second ticket"), clock, None, true)
                            .unwrap(),
                        RecentAdmission::Duplicate
                    );
                }
            });
        });
        assert_eq!(seen.recent_pinned(), 0);
        assert!(seen.commit_pending(fp, 18, (3, 2)).is_err());
        let parent = seen.pending_parent(fp, 17).unwrap();
        assert_eq!(parent, (3, 2));
        assert!(seen.commit_pending(fp, 17, (9, 0)).is_err());
        assert_eq!(seen.recent_pinned(), 0);
        seen.commit_pending(fp, 17, parent).unwrap();
        assert!(seen.commit_pending(fp, 17, parent).is_err());
        assert_eq!(seen.recent_pinned(), 1);
        assert_eq!(
            seen.admit_claim(
                fp,
                (10, 0),
                &|| panic!("already published"),
                &clock,
                None,
                true
            )
            .unwrap(),
            RecentAdmission::Seen
        );
    }
}

struct Numbers(u64);

impl Numbers {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

fn fingerprints(seed: u64, pool: usize, count: usize) -> Vec<Fingerprint> {
    let mut numbers = Numbers(seed);
    let mut pool: Vec<Fingerprint> = (0..pool)
        .map(|_| Fingerprint(numbers.next(), numbers.next()))
        .collect();
    pool[0] = Fingerprint(0, 0);
    pool[1] = Fingerprint(0, 1);
    pool[2] = Fingerprint(1, 0);
    pool[3] = Fingerprint(pool[4].0, pool[4].1 ^ 1);
    pool[5] = Fingerprint(pool[6].0 ^ 1, pool[6].1);
    (0..count)
        .map(|_| pool[(numbers.next() % pool.len() as u64) as usize])
        .collect()
}

fn table_bytes(seen: &FlatSeen) -> usize {
    seen.shards
        .iter()
        .map(|shard| shard.0.lock().unwrap().table.cap * std::mem::size_of::<Slot>())
        .sum()
}

#[test]
fn sweep_keeps_parked_slot_order_for_age_ties() {
    let seen = FlatSeen::new(0);
    let clock = RecentClock::new();
    clock.reset(1_000);
    for n in 1..=12 {
        let fp = Fingerprint(0, n);
        seen.recent_admit(fp, n as u32, 0, &|| Ok(n), &clock, None)
            .unwrap();
        seen.recent_pin(fp, &clock);
    }
    let parked: Vec<_> = {
        let shard = seen.shards[0].0.lock().unwrap();
        shard
            .table
            .slots()
            .iter()
            .filter(|slot| **slot != EMPTY)
            .map(|slot| Fingerprint(slot[0], slot[1]))
            .collect()
    };
    let expected: PlainSet<_> = parked.iter().take(6).copied().collect();
    let mut sorted = parked.clone();
    sorted.sort_unstable_by_key(|fp| (fp.0, fp.1));
    assert_ne!(expected, sorted.iter().take(6).copied().collect());
    let mut counts = [0; 256];
    seen.sweep_sort(&mut counts);
    let mut written = Vec::new();
    seen.sweep_each(&mut |fp| {
        written.push(fp);
        Ok(())
    })
    .unwrap();
    assert_eq!(written, sorted);
    seen.retain_after_sweep(clock.epoch(), 12, true).unwrap();
    let shard = seen.shards[0].0.lock().unwrap();
    let actual: PlainSet<_> = shard.recent.keys().copied().collect();
    assert_eq!(actual, expected);
}

#[test]
fn a_frozen_rebase_preserves_the_special_zero_slot_and_its_wait_token() {
    let seen = FlatSeen::new(0);
    let clock = RecentClock::new();
    let zero = Fingerprint(0, 0);
    assert_eq!(
        seen.recent_admit(zero, 0, 0, &|| Ok(9), &clock, None)
            .unwrap(),
        RecentAdmission::Candidate(9)
    );
    for _ in 0..23 {
        clock.note();
    }
    assert_eq!(clock.epoch(), 63);
    seen.recent_rebase(clock.epoch());
    clock.reset(1);
    {
        let shard = seen.shards[0].0.lock().unwrap();
        assert!(shard.zero);
        assert_eq!(
            shard.recent[&zero],
            (
                RecentKind::Wait {
                    token: 9,
                    position: 0,
                    t: 0
                },
                18
            )
        );
    }
    assert!(!seen.recent_holds(zero, &clock));
    seen.recent_decide(zero, 8, true);
    seen.recent_decide(zero, 9, false);
    assert!(!seen.recent_holds(zero, &clock));
    seen.recent_decide(zero, 9, true);
    assert!(seen.recent_holds(zero, &clock));
}

#[test]
fn failed_sweep_releases_sort_buffer_without_changing_slots() {
    let seen = FlatSeen::new(0);
    let clock = RecentClock::new();
    let fp = Fingerprint(0, 7);
    seen.recent_pin(fp, &clock);
    let mut counts = [0; 256];
    seen.sweep_sort(&mut counts);
    assert!(
        seen.sweep_each(&mut |_| Err("write failed".into()))
            .is_err()
    );
    assert_eq!(seen.load().0, 1);
    assert!(seen.recent_holds(fp, &clock));
}

#[test]
fn age_clamped_entries_all_survive_when_below_target() {
    let seen = FlatSeen::new(0);
    let clock = RecentClock::new();
    for n in 1..=4 {
        seen.recent_pin(Fingerprint(0, n), &clock);
    }
    {
        let mut shard = seen.shards[0].0.lock().unwrap();
        for (_, stamp) in shard.recent.values_mut() {
            *stamp = 0;
        }
    }
    seen.retain_after_sweep(40, 10, true).unwrap();
    assert_eq!(seen.len(), 4);
}

#[test]
fn rebuild_reserve_covers_flat_overlapping_allocations() {
    for count in [12, 49, 97] {
        let seen = FlatSeen::new(0);
        let clock = RecentClock::new();
        for n in 1..=count {
            seen.recent_pin(Fingerprint(0, n as u64), &clock);
        }
        let shard = seen.shards[0].0.lock().unwrap();
        let mut keep = Vec::with_capacity(count);
        keep.extend(
            shard
                .recent
                .iter()
                .map(|(fp, (kind, stamp))| (*fp, *kind, *stamp)),
        );
        let mut capacity = MIN_SLOTS;
        while count > load_limit(capacity, true) {
            capacity = next_cap(capacity, shard.seed, true).unwrap();
        }
        let table = Table::empty(capacity, true);
        let mut metadata = HashMap::with_capacity_and_hasher(keep.len(), Default::default());
        for (fp, kind, stamp) in &keep {
            metadata.insert(*fp, (*kind, *stamp));
        }
        let overlap = keep.capacity() * std::mem::size_of::<(Fingerprint, RecentKind, u8)>()
            + table.cap * std::mem::size_of::<Slot>()
            + hash_capacity_charge::<(Fingerprint, (RecentKind, u8))>(metadata.capacity());
        assert!(Visited::recent_rebuild_charge(count) >= overlap);
        assert_eq!(shard.len, count);
    }
}

#[test]
fn a_new_table_contains_nothing() {
    for shard_bits in [0, 10] {
        let seen = FlatSeen::new(shard_bits);
        for fp in [Fingerprint(0, 0), Fingerprint(0, 1), Fingerprint(1, 0)]
            .into_iter()
            .chain(fingerprints(9, 100, 100))
        {
            assert!(!seen.contains(fp), "{fp:?}");
        }
        assert_eq!(seen.len(), 0);
        assert_eq!(seen.estimated_bytes(), (1 << shard_bits) * SHARD_BYTES);
    }
}

#[test]
fn the_flat_table_answers_as_a_hash_set_through_growth() {
    for (shard_bits, dense) in [0, 3, 10]
        .into_iter()
        .flat_map(|bits| [(bits, true), (bits, false)])
    {
        let seen = FlatSeen::with_layout(shard_bits, dense);
        let mut plain = PlainSet::new();
        for (index, fp) in fingerprints(shard_bits.into(), 60_000, 200_000)
            .into_iter()
            .enumerate()
        {
            assert_eq!(seen.insert(fp), plain.insert(fp), "insert {index}: {fp:?}");
            if index % 9_973 == 0 {
                assert!(plain.iter().all(|fp| seen.contains(*fp)));
                assert_eq!(seen.len(), plain.len());
            }
        }
        assert!(plain.iter().all(|fp| seen.contains(*fp)));
        assert_eq!(seen.len(), plain.len());
        let others = fingerprints(1_000 + u64::from(shard_bits), 20_000, 20_000);
        for fp in others
            .iter()
            .copied()
            .chain(plain.iter().map(|fp| Fingerprint(fp.0, !fp.1)))
            .chain(plain.iter().map(|fp| Fingerprint(!fp.0, fp.1)))
        {
            assert_eq!(seen.contains(fp), plain.contains(&fp), "{fp:?}");
        }
        assert_eq!(seen.table_bytes.load(Ordering::Relaxed), table_bytes(&seen));
        assert_eq!(
            seen.estimated_bytes(),
            table_bytes(&seen) + (1 << shard_bits) * SHARD_BYTES
        );
        for shard in seen.shards.iter() {
            let shard = shard.0.lock().unwrap();
            if dense {
                assert_eq!(shard.table.cap % BUCKET_SLOTS, 0);
                assert!(shard.len * 8 <= shard.table.cap * 7);
                assert!(shard.table.cap <= shard.seed || shard.len * 8 > shard.table.cap * 6);
            } else {
                assert!(shard.table.cap.is_power_of_two() || shard.table.cap == 0);
                assert!(shard.len * 4 <= shard.table.cap * 3);
                assert!(shard.table.cap <= MIN_SLOTS || shard.len * 8 > shard.table.cap * 3);
            }
        }
    }
}

#[test]
fn the_dense_capacities_grow_by_an_eighth_in_whole_buckets() {
    let seed = seed_cap(0, true);
    assert_eq!(seed, 16 * DENSE_GROWTH_DIVISOR * BUCKET_SLOTS);
    let mut cap = MIN_SLOTS;
    let mut climb = vec![cap];
    while cap < seed {
        cap = next_cap(cap, seed, true).unwrap();
        climb.push(cap);
    }
    assert_eq!(climb, [4, 16, 64, 256, 512]);
    assert_eq!(seed_cap(15, true), seed + 15 * BUCKET_SLOTS);
    for _ in 0..200 {
        let next = next_cap(cap, seed, true).unwrap();
        assert_eq!(next % BUCKET_SLOTS, 0);
        assert!(next > cap && next * 8 <= cap * 9 + 28, "{cap} to {next}");
        let members = load_limit(cap, true);
        assert!(
            members * 13 >= next * 10 - 10 * 4,
            "{cap} to {next}, {members} members"
        );
        cap = next;
    }
    assert_eq!(next_cap(576, 512, true), Some(576 + 4 * 18));
    assert_eq!(next_cap(8, 8, true), Some(12));
    assert_eq!(load_limit(512, true), 448);
    assert_eq!(load_limit(516, true), 451);
    assert_eq!(next_cap(usize::MAX / 4 * 4, 512, true), None);
    assert_eq!(seed_cap(5, false), MIN_SLOTS);
    assert_eq!(next_cap(8, 4, false), Some(16));
    assert_eq!(load_limit(8, false), 6);
    assert_eq!(next_cap(usize::MAX / 2 + 1, 4, false), None);
    let seeds: Vec<usize> = (0..16).map(|shard| seed_cap(shard, true)).collect();
    let mut caps = seeds.clone();
    assert_eq!(caps.iter().collect::<PlainSet<_>>().len(), 16);
    for _ in 0..60 {
        for (cap, seed) in caps.iter_mut().zip(&seeds) {
            *cap = next_cap(*cap, *seed, true).unwrap();
        }
        assert_eq!(caps.iter().collect::<PlainSet<_>>().len(), 16, "{caps:?}");
    }
}

#[test]
fn the_dense_probe_wraps_and_finds_every_member_of_a_crowded_table() {
    for dense in [true, false] {
        let seen = FlatSeen::with_layout(0, dense);
        let mut plain = PlainSet::new();
        for n in 0..5_000u64 {
            for fp in [
                Fingerprint(n % 7, n),
                Fingerprint(u64::MAX, n),
                Fingerprint(n, u64::MAX),
            ] {
                assert_eq!(seen.insert(fp), plain.insert(fp), "{dense} {fp:?}");
            }
        }
        assert!(plain.iter().all(|fp| seen.contains(*fp)));
        assert!(!seen.contains(Fingerprint(5, 1 << 40)));
        assert_eq!(seen.len(), plain.len());
        let shard = seen.shards[0].0.lock().unwrap();
        let stored = shard
            .table
            .slots()
            .iter()
            .filter(|slot| **slot != EMPTY)
            .count();
        assert_eq!(stored + usize::from(shard.zero), plain.len());
        assert_eq!(shard.table.dense, dense);
    }
}

#[test]
fn retention_rebuilds_a_table_on_the_capacity_ladder_of_its_layout() {
    for dense in [true, false] {
        let seen = FlatSeen::with_layout(0, dense);
        let clock = RecentClock::new();
        clock.reset(1_000);
        for n in 1..=3_000u64 {
            seen.recent_pin(Fingerprint(n, n.rotate_left(17) | 1), &clock);
        }
        seen.retain_after_sweep(clock.epoch(), 1_000, true).unwrap();
        let shard = seen.shards[0].0.lock().unwrap();
        let (cap, len) = (shard.table.cap, shard.len);
        assert!(len > 0 && len <= 1_000);
        assert!(len <= load_limit(cap, dense));
        let mut ladder = MIN_SLOTS;
        let mut below = 0;
        while ladder < cap {
            below = ladder;
            ladder = next_cap(ladder, shard.seed, dense).unwrap();
        }
        assert_eq!(ladder, cap, "{dense}: a capacity off the ladder");
        assert!(below == 0 || len > load_limit(below, dense));
        assert_eq!(
            seen.table_bytes.load(Ordering::Relaxed),
            cap * std::mem::size_of::<Slot>()
        );
    }
}

#[cfg(feature = "native")]
#[test]
fn one_worker_wins_each_fingerprint_while_the_table_grows() {
    const WORKERS: usize = 8;
    let all = fingerprints(77, 30_000, 30_000);
    let distinct: PlainSet<Fingerprint> = all.iter().copied().collect();
    for shard_bits in [0, 2] {
        let seen = FlatSeen::new(shard_bits);
        let wins: Vec<Vec<Fingerprint>> = thread::scope(|scope| {
            let handles: Vec<_> = (0..WORKERS)
                .map(|worker| {
                    let (seen, all) = (&seen, &all);
                    scope.spawn(move || {
                        let start = worker * all.len() / WORKERS;
                        (0..all.len())
                            .map(|index| all[(start + index) % all.len()])
                            .filter(|fp| seen.insert(*fp))
                            .collect()
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let won: Vec<Fingerprint> = wins.into_iter().flatten().collect();
        let won_set: PlainSet<Fingerprint> = won.iter().copied().collect();
        assert_eq!(won.len(), won_set.len(), "a fingerprint with two winners");
        assert_eq!(won_set, distinct, "a fingerprint with no winner");
        assert_eq!(seen.len(), distinct.len());
        assert!(distinct.iter().all(|fp| seen.contains(*fp)));
    }
}

#[path = "flat_counts_tests.rs"]
mod counts;
