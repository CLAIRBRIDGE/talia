use super::*;

fn r(exact: bool) -> Visited {
    if exact {
        Visited::with_shards(Some(1), true)
    } else {
        Visited::flat(Some(1))
    }
}

fn holds(seen: &Visited, fp: Fingerprint, key: &EncodedState) -> bool {
    if seen.is_exact() {
        seen.recent_holds_key(fp, key)
    } else {
        seen.flat_recent_holds(fp)
    }
}

fn clear_by_sweep(seen: &Visited) {
    if seen.is_exact() {
        drop(seen.recent_take_sorted());
    } else {
        seen.flat_sweep_for_retention(&mut |_| Ok(()), &mut |_| Ok(()))
            .unwrap();
        seen.release_recent();
    }
}

#[test]
fn age_window_freezes_during_65_wait_overshoot_at_cap_32() {
    let seen = r(true);
    seen.recent_clock.reset(1);
    let next = AtomicU64::new(0);
    let token = || Ok(next.fetch_add(1, Ordering::Relaxed));
    let mut stamps = Vec::new();
    for n in 0..65u8 {
        let key = long_key(n);
        let fp = Fingerprint(0, n as u64);
        assert!(matches!(
            seen.recent_admit(fp, &key, n as u32, 0, &token),
            Ok(RecentAdmission::Candidate(_))
        ));
        let shard = seen.shards[0].lock().unwrap();
        stamps.push(shard.primary.get(&fp).unwrap().epoch);
    }
    assert!(seen.recent_age_due());
    assert_ne!(
        stamps[0], stamps[64],
        "64 insertions must not alias the first stamp"
    );
    assert_eq!(seen.recent_clock.epoch(), 63);
    assert!(stamps[22..].iter().all(|stamp| *stamp == 63));
    assert_eq!(stamps[0], 41);
    let expected: std::collections::HashSet<_> = {
        let shard = seen.shards[0].lock().unwrap();
        shard
            .primary
            .iter()
            .filter(|(_, slot)| slot.epoch == 63)
            .take(16)
            .map(|(fp, _)| *fp)
            .collect()
    };
    assert_eq!(expected.len(), 16);
    seen.exact_retain_after_sweep(32, false, true).unwrap();
    let shard = seen.shards[0].lock().unwrap();
    let actual: std::collections::HashSet<_> = shard.primary.keys().copied().collect();
    assert_eq!(actual, expected);
}

#[test]
fn age_rebase_preserves_old_survivors_over_multiple_windows() {
    let seen = r(true);
    seen.recent_clock.reset(1);
    let key = long_key(0);
    let fp = Fingerprint(0, 0);
    let token = || Ok(1);
    seen.recent_admit(fp, &key, 0, 0, &token).unwrap();
    for round in 0..3 {
        for _ in 0..23 {
            seen.recent_clock.note();
        }
        assert!(seen.recent_age_due());
        assert_eq!(seen.recent_age_epoch(), 63);
        seen.recent_age_rebase(1);
        assert_eq!(seen.recent_age_epoch(), 40);
        assert!(!seen.recent_age_due());
        let stamp = seen.shards[0]
            .lock()
            .unwrap()
            .primary
            .get(&fp)
            .unwrap()
            .epoch;
        assert_eq!(
            stamp,
            if round == 0 { 18 } else { 0 },
            "old stamp after window {round}"
        );
    }
    let newer = long_key(1);
    let newer_fp = Fingerprint(0, 1);
    seen.recent_admit(newer_fp, &newer, 1, 0, &|| Ok(2))
        .unwrap();
    seen.exact_retain_after_sweep(2, false, true).unwrap();
    let shard = seen.shards[0].lock().unwrap();
    assert!(!shard.primary.contains_key(&fp));
    assert!(shard.primary.contains_key(&newer_fp));
}

#[test]
fn age_counter_saturates_without_overflow() {
    let clock = RecentClock::new();
    clock.period.store(u64::MAX, Ordering::Release);
    clock.inserts.store(u64::MAX - 1, Ordering::Release);
    clock.note();
    clock.note();
    assert_eq!(clock.inserts.load(Ordering::Acquire), u64::MAX);
    assert!(clock.due());
    assert!(clock.epoch() <= 63);
}

#[test]
fn worker_age_counts_flush_at_quantum_and_park() {
    let clock = RecentClock::new();
    clock.reset(10_000);
    let (mut first, mut second) = (0, 0);
    for _ in 0..4095 {
        clock.note_buffered(&mut first);
    }
    assert_eq!(clock.inserts.load(Ordering::Acquire), 0);
    clock.note_buffered(&mut first);
    assert_eq!(clock.inserts.load(Ordering::Acquire), 4096);
    for _ in 0..7 {
        clock.note_buffered(&mut second);
    }
    clock.flush(&mut second);
    assert_eq!(clock.inserts.load(Ordering::Acquire), 4103);
    assert_eq!(second, 0);
    clock.reset(1);
    clock.note_buffered(&mut first);
    assert_eq!(first, 0);
    assert_eq!(clock.epoch(), 41);
    clock.inserts.store(u64::MAX - 1, Ordering::Release);
    clock.period.store(u64::MAX, Ordering::Release);
    let mut oversized = 4096;
    clock.flush(&mut oversized);
    assert!(clock.due());
    assert_eq!(clock.inserts.load(Ordering::Acquire), u64::MAX);
}

#[test]
fn buffered_waits_count_insertions_and_flush_at_join() {
    for exact in [false, true] {
        let seen = r(exact);
        seen.recent_clock.reset(100);
        let (mut first, mut second) = (0, 0);
        let key = long_key(9);
        let token = || Ok(1);
        let fp = Fingerprint(0, 1);
        assert!(matches!(
            seen.recent_admit_buffered(fp, &key, 0, 0, &token, &mut first),
            Ok(RecentAdmission::Candidate(1))
        ));
        assert_eq!(
            seen.recent_admit_buffered(fp, &key, 1, 0, &token, &mut first),
            Ok(RecentAdmission::Duplicate)
        );
        assert!(matches!(
            seen.recent_admit_buffered(Fingerprint(0, 2), &key, 0, 0, &token, &mut second),
            Ok(RecentAdmission::Candidate(1))
        ));
        assert_eq!((first, second), (1, 1));
        assert_eq!(seen.recent_clock.inserts.load(Ordering::Acquire), 0);
        seen.flush_recent_age(&mut first);
        seen.flush_recent_age(&mut second);
        assert_eq!(seen.recent_clock.inserts.load(Ordering::Acquire), 2);
        assert_eq!((first, second), (0, 0));
    }
}

#[test]
fn age_freeze_preserves_wait_cache_and_zero_identity() {
    let seen = r(true);
    seen.recent_clock.reset(1);
    let fp = Fingerprint(0, 0);
    let a = long_key(1);
    let b = long_key(2);
    let pinned = Fingerprint(1, 0);
    let c = long_key(3);
    seen.recent_insert_key(pinned, &c);
    let next = AtomicU64::new(0);
    let token = || Ok(next.fetch_add(1, Ordering::Relaxed));
    seen.recent_admit(fp, &a, 0, 0, &token).unwrap();
    seen.recent_admit(fp, &b, 0, 1, &token).unwrap();
    seen.recent_decide(fp, Some(&a), 0, true);
    for _ in 0..23 {
        seen.recent_clock.note();
    }
    assert_eq!(seen.recent_age_epoch(), 63);
    seen.recent_age_rebase(1);
    let shard = seen.shards[0].lock().unwrap();
    assert_eq!(shard.primary[&pinned].recent, RecentKind::Pinned(NO_ID));
    assert_eq!(shard.primary[&pinned].epoch, 18);
    assert_eq!(shard.primary[&fp].recent, RecentKind::Cached);
    assert_eq!(shard.primary[&fp].epoch, 19);
    let wait = &shard.collisions[&fp][0];
    assert_eq!(
        wait.recent,
        RecentKind::Wait {
            token: 1,
            position: 0,
            t: 1
        }
    );
    assert_eq!(wait.epoch, 20);
    drop(shard);
    assert!(seen.recent_holds_key(pinned, &c));
    assert_eq!(seen.recent_pinned(), 1);
    assert!(seen.recent_holds_key(fp, &a));
    assert!(!seen.recent_holds_key(fp, &b));
    seen.recent_decide(fp, Some(&b), 0, true);
    assert!(!seen.recent_holds_key(fp, &b));
    seen.recent_decide(fp, Some(&b), 1, false);
    assert!(!seen.recent_holds_key(fp, &b));
    seen.recent_decide(fp, Some(&b), 1, true);
    assert!(seen.recent_holds_key(fp, &b));
}

#[test]
fn age_ties_use_parked_shard_slot_order() {
    {
        let seen = Visited::flat(Some(2));
        let key = long_key(1);
        let next = AtomicU64::new(0);
        let token = || Ok(next.fetch_add(1, Ordering::Relaxed));
        let fps = [
            Fingerprint(0, 1),
            Fingerprint(0, 2),
            Fingerprint(1 << 63, 1),
            Fingerprint(1 << 63, 2),
        ];
        for (n, fp) in fps.iter().enumerate() {
            seen.recent_clock.reset(1);
            seen.recent_admit(*fp, &key, n as u32, 0, &token).unwrap();
        }
        seen.flat_sweep_for_retention(&mut |_| Ok(()), &mut |_| Ok(()))
            .unwrap();
        seen.flat_retain_after_sweep(4, true).unwrap();
        assert_eq!(seen.recent_waits(), 2);
        for (n, fp) in fps.iter().enumerate() {
            let result = seen
                .recent_admit(*fp, &key, n as u32 + 10, 0, &token)
                .unwrap();
            if n < 2 {
                assert_eq!(result, RecentAdmission::Duplicate);
            } else {
                assert!(matches!(result, RecentAdmission::Candidate(_)));
            }
        }

        let seen = Visited::with_shards(Some(2), true);
        seen.recent_clock.reset(1);
        for (n, fp) in fps.into_iter().enumerate() {
            seen.recent_admit(fp, &key, n as u32, 0, &token).unwrap();
        }
        let now = seen.recent_age_epoch();
        let tied = {
            let mut shard = seen.shards[0].lock().unwrap();
            for slot in shard.primary.values_mut() {
                slot.epoch = 0;
            }
            *shard.primary.keys().next().unwrap()
        };
        {
            let mut shard = seen.shards[1].lock().unwrap();
            shard.primary.get_mut(&fps[2]).unwrap().epoch = 0;
            shard.primary.get_mut(&fps[3]).unwrap().epoch = now;
        }
        seen.exact_retain_after_sweep(4, false, true).unwrap();
        let actual: Vec<_> = seen
            .shards
            .iter()
            .flat_map(|shard| {
                shard
                    .lock()
                    .unwrap()
                    .primary
                    .keys()
                    .copied()
                    .collect::<Vec<_>>()
            })
            .collect();
        assert_eq!(actual, [tied, fps[3]]);
    }
}

#[test]
fn exact_sweep_keeps_younger_colliding_keys_and_wait_tokens() {
    let seen = r(true);
    seen.recent_clock.reset(1);
    let fp = Fingerprint(0, 0);
    let old = long_key(1);
    let young = long_key(2);
    seen.recent_insert_key(fp, &old);
    seen.recent_admit(fp, &young, 1, 0, &|| Ok(42)).unwrap();
    seen.exact_retain_after_sweep(2, false, true).unwrap();
    assert_eq!(seen.recent_len(), 1);
    assert!(!seen.recent_holds_key(fp, &old));
    assert!(!seen.recent_holds_key(fp, &young));
    seen.recent_decide(fp, Some(&young), 41, true);
    assert!(!seen.recent_holds_key(fp, &young));
    seen.recent_decide(fp, Some(&young), 42, true);
    assert!(seen.recent_holds_key(fp, &young));
}

#[test]
fn exact_cross_shard_ties_promote_collision_without_losing_token() {
    let seen = Visited::with_shards(Some(2), true);
    let zero = Fingerprint(0, 0);
    let other = Fingerprint(1 << 63, 0);
    let old = long_key(1);
    let wait = long_key(2);
    let young = long_key(3);
    let older = long_key(4);
    seen.recent_insert_key(zero, &old);
    seen.recent_admit(zero, &wait, 0, 0, &|| Ok(77)).unwrap();
    seen.recent_insert_key(other, &young);
    seen.recent_insert_key(other, &older);
    let now = seen.recent_clock.epoch();
    {
        let mut shard = seen.shards[0].lock().unwrap();
        shard.primary.get_mut(&zero).unwrap().epoch = 0;
        shard.collisions.get_mut(&zero).unwrap()[0].epoch = now;
    }
    {
        let mut shard = seen.shards[1].lock().unwrap();
        shard.primary.get_mut(&other).unwrap().epoch = now;
        shard.collisions.get_mut(&other).unwrap()[0].epoch = 0;
    }
    seen.exact_retain_after_sweep(4, false, true).unwrap();
    assert_eq!(seen.recent_len(), 2);
    assert_eq!(
        seen.shards[0]
            .lock()
            .unwrap()
            .primary
            .get(&zero)
            .unwrap()
            .key
            .as_ref(),
        Some(&wait)
    );
    assert!(!seen.recent_holds_key(zero, &old));
    assert!(!seen.recent_holds_key(zero, &wait));
    assert!(seen.recent_holds_key(other, &young));
    seen.recent_decide(zero, Some(&wait), 77, true);
    assert!(seen.recent_holds_key(zero, &wait));
    assert!(!seen.recent_holds_key(other, &older));
}

#[test]
fn byte_cap_rebuild_handles_one_oversized_key() {
    let seen = r(true);
    let key = long_key(7);
    let fp = Fingerprint(0, 0);
    seen.recent_insert_key(fp, &key);
    let one = seen.recent_bytes();
    seen.exact_retain_after_sweep(one, true, true).unwrap();
    assert_eq!(seen.recent_len(), 1);
    assert!(seen.recent_holds_key(fp, &key));
    assert!(seen.recent_bytes() <= one);
    seen.exact_retain_after_sweep(one - 1, true, true).unwrap();
    assert_eq!(seen.recent_len(), 0);
    assert_eq!(seen.recent_bytes(), 0);
}

#[test]
fn exact_age_rebuild_obeys_byte_cap_and_oversized_key() {
    let old = EncodedState::from_bytes(vec![1; 70_000]);
    let young = EncodedState::from_bytes(vec![2; 70_000]);
    let old_fp = Fingerprint(0, 1);
    let young_fp = Fingerprint(0, 2);
    let one = r(true);
    one.recent_insert_key(young_fp, &young);
    let half = one.recent_bytes();
    let seen = r(true);
    seen.recent_clock.reset(1);
    seen.recent_insert_key(old_fp, &old);
    seen.recent_insert_key(young_fp, &young);
    seen.exact_retain_after_sweep(half * 2, true, true).unwrap();
    assert_eq!(seen.recent_len(), 1);
    assert!(seen.recent_bytes() <= half);
    assert!(!seen.recent_holds_key(old_fp, &old));
    assert!(seen.recent_holds_key(young_fp, &young));
    seen.exact_retain_after_sweep(half, true, true).unwrap();
    assert_eq!(seen.recent_len(), 1);
    seen.exact_retain_after_sweep(half - 1, true, true).unwrap();
    assert_eq!(seen.recent_len(), 0);
}

#[test]
fn exact_cache_disabled_discards_wait_before_decision() {
    let seen = r(true);
    let fp = Fingerprint(0, 0);
    let key = long_key(3);
    seen.recent_admit(fp, &key, 0, 0, &|| Ok(17)).unwrap();
    seen.exact_retain_after_sweep(0, false, false).unwrap();
    seen.recent_decide(fp, Some(&key), 17, true);
    assert_eq!(seen.recent_waits(), 0);
    assert!(!seen.recent_holds_key(fp, &key));
}

#[test]
fn uncached_confirmation_releases_tables_and_ignores_old_decisions() {
    for exact in [false, true] {
        let seen = r(exact);
        let empty_bytes = seen.estimated_bytes();
        let waiting = long_key(3);
        let zero = Fingerprint(0, 0);
        assert_eq!(
            seen.recent_admit(zero, &waiting, 0, 0, &|| Ok(17)).unwrap(),
            RecentAdmission::Candidate(17)
        );
        let pinned = long_key(4);
        let fp = Fingerprint(1, 1);
        if exact {
            seen.recent_insert_key(fp, &pinned);
        } else {
            seen.recent_pin_flat(fp);
        }
        assert!(seen.estimated_bytes() > empty_bytes);
        seen.release_recent();
        seen.recent_decide(zero, exact.then_some(&waiting), 17, true);
        assert_eq!(seen.estimated_bytes(), empty_bytes);
        assert_eq!(seen.recent_pinned(), 0);
        assert_eq!(seen.recent_waits(), 0);
        assert!(!holds(&seen, zero, &waiting));
        assert!(!holds(&seen, fp, &pinned));
    }
}

fn long_key(n: u8) -> EncodedState {
    EncodedState::from_bytes((0..200).map(|at| n ^ at).collect())
}

mod accounting;
mod admission;
