use super::*;

#[test]
fn the_counts_equal_a_scan_after_every_kind_of_change() {
    let seen = FlatSeen::new(3);
    let clock = RecentClock::new();
    let fp = |n: u64| Fingerprint(n.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1, n);
    for n in 1..=300u64 {
        assert!(seen.insert(fp(n)));
    }
    seen.assert_counts();
    assert!(seen.insert(Fingerprint(0, 0)));
    for n in 301..=420u64 {
        let absent = n % 3 == 0;
        seen.admit_claim(fp(n), (n as u32, 0), &|| Ok(n), &clock, None, absent)
            .unwrap();
    }
    seen.assert_counts();
    assert!(seen.recent_waits() > 100);
    for n in 301..=360u64 {
        seen.recent_decide(fp(n), n, true);
    }
    for n in (363..=420u64).step_by(3) {
        seen.commit_pending_id(fp(n), n, (n as u32, 0), n as u32)
            .unwrap();
    }
    seen.assert_counts();
    for n in 361..=380u64 {
        seen.recent_pin_id(fp(n), &clock, n as u32);
    }
    for n in 500..=560u64 {
        seen.recent_pin_id(fp(n), &clock, n as u32);
    }
    seen.assert_counts();
    let pinned = seen.recent_pinned();
    assert_eq!(
        pinned,
        seen.len() - seen.recent_waits() - seen.cached.load(Ordering::Relaxed)
    );
    seen.retain_bounded(clock.epoch(), 40, true, &mut |_, _, _| {})
        .unwrap();
    seen.assert_counts();
    seen.release_recent();
    seen.assert_counts();
    assert_eq!(
        (seen.recent_waits(), seen.recent_pinned(), seen.load().0),
        (0, 0, 0)
    );
}

#[test]
fn a_levels_bookkeeping_takes_no_shard_lock() {
    let seen = FlatSeen::new(4);
    let clock = RecentClock::new();
    for n in 1..=200u64 {
        seen.insert(Fingerprint(n.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1, n));
    }
    seen.admit_claim(Fingerprint(77, 77), (1, 0), &|| Ok(5), &clock, None, false)
        .unwrap();
    let guards: Vec<_> = seen
        .shards
        .iter()
        .map(|shard| shard.0.lock().unwrap())
        .collect();
    let answered = std::thread::scope(|scope| {
        let handle = scope.spawn(|| {
            (
                seen.load(),
                seen.recent_waits(),
                seen.recent_pinned(),
                seen.estimated_bytes(),
            )
        });
        let started = crate::clock::Instant::now();
        while !handle.is_finished() {
            assert!(
                started.elapsed() < std::time::Duration::from_secs(5),
                "the bookkeeping waits for a shard lock: it scans the table"
            );
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
        handle.join().unwrap()
    });
    drop(guards);
    let ((members, slots, bytes), waits, pinned, estimate) = answered;
    assert_eq!((members, waits, pinned), (201, 1, 200));
    assert!(slots * 16 == bytes && estimate >= bytes);
}
