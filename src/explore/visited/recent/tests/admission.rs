use super::*;

#[test]
fn wait_seen_promotes_only_matching_token() {
    for exact in [false, true] {
        let seen = r(exact);
        let key = long_key(1);
        let fp = Fingerprint(0, 0);
        let next = AtomicU64::new(10);
        let token = || Ok(next.fetch_add(1, Ordering::Relaxed));
        assert_eq!(
            seen.recent_admit(fp, &key, 5, 0, &token).unwrap(),
            RecentAdmission::Candidate(10)
        );
        seen.recent_decide(fp, exact.then_some(&key), 9, true);
        assert!(!holds(&seen, fp, &key));
        seen.recent_decide(fp, exact.then_some(&key), 10, false);
        assert!(!holds(&seen, fp, &key), "NEW must not become cached");
        seen.recent_decide(fp, exact.then_some(&key), 10, true);
        assert!(holds(&seen, fp, &key));
        assert_eq!(seen.recent_pinned(), 0);
        assert_eq!(seen.recent_waits(), 0);
    }
}

#[test]
fn sweep_before_decisions_invalidates_old_waits() {
    for exact in [false, true] {
        let seen = r(exact);
        let key = long_key(2);
        let fp = Fingerprint(0, 0);
        let next = AtomicU64::new(1);
        let token = || Ok(next.fetch_add(1, Ordering::Relaxed));
        assert_eq!(
            seen.recent_admit(fp, &key, 8, 0, &token).unwrap(),
            RecentAdmission::Candidate(1)
        );
        clear_by_sweep(&seen);
        assert_eq!(
            seen.recent_admit(fp, &key, 4, 0, &token).unwrap(),
            RecentAdmission::Candidate(2)
        );
        seen.recent_decide(fp, exact.then_some(&key), 1, true);
        assert!(!holds(&seen, fp, &key));
        seen.recent_decide(fp, exact.then_some(&key), 2, true);
        assert!(holds(&seen, fp, &key));
    }
}

#[test]
fn duplicate_candidate_keeps_earliest_position_and_new_pins() {
    for exact in [false, true] {
        let seen = r(exact);
        let key = long_key(3);
        let fp = Fingerprint(5, 7);
        let next = AtomicU64::new(0);
        let token = || Ok(next.fetch_add(1, Ordering::Relaxed));
        assert_eq!(
            seen.recent_admit(fp, &key, 9, 1, &token).unwrap(),
            RecentAdmission::Candidate(0)
        );
        assert_eq!(
            seen.recent_admit(fp, &key, 10, 0, &token).unwrap(),
            RecentAdmission::Duplicate
        );
        assert_eq!(
            seen.recent_admit(fp, &key, 4, 2, &token).unwrap(),
            RecentAdmission::Candidate(1)
        );
        seen.recent_decide(fp, exact.then_some(&key), 0, true);
        assert!(!holds(&seen, fp, &key));
        if exact {
            seen.recent_insert_key(fp, &key)
        } else {
            seen.recent_pin_flat(fp)
        }
        seen.recent_decide(fp, exact.then_some(&key), 1, false);
        assert!(holds(&seen, fp, &key));
        assert_eq!(seen.recent_pinned(), 1);
    }
}

#[test]
fn exact_colliding_keys_keep_distinct_waits() {
    let seen = r(true);
    let fp = Fingerprint(0, 0);
    let a = long_key(1);
    let b = long_key(2);
    let next = AtomicU64::new(0);
    let token = || Ok(next.fetch_add(1, Ordering::Relaxed));
    assert_eq!(
        seen.recent_admit(fp, &a, 0, 0, &token).unwrap(),
        RecentAdmission::Candidate(0)
    );
    assert_eq!(
        seen.recent_admit(fp, &b, 0, 1, &token).unwrap(),
        RecentAdmission::Candidate(1)
    );
    seen.recent_decide(fp, Some(&a), 1, true);
    assert!(!holds(&seen, fp, &a));
    seen.recent_decide(fp, Some(&b), 1, true);
    assert!(holds(&seen, fp, &b));
    assert!(!holds(&seen, fp, &a));
}

#[test]
fn failed_flat_sweep_never_makes_a_cached_entry() {
    let seen = r(false);
    let fp = Fingerprint(1, 2);
    let key = long_key(1);
    seen.recent_pin_flat(fp);
    let result =
        seen.flat_sweep_for_retention(&mut |_| Ok(()), &mut |_| Err("publication failed".into()));
    assert!(result.is_err());
    assert!(holds(&seen, fp, &key));
    assert_eq!(seen.recent_pinned(), 1);
}

#[test]
fn token_allocation_failure_does_not_install_a_wait() {
    for exact in [false, true] {
        let seen = r(exact);
        let key = long_key(1);
        let fp = Fingerprint(0, 0);
        let error = || Err("token overflow".to_string());
        assert!(seen.recent_admit(fp, &key, 1, 0, &error).is_err());
        assert_eq!(seen.recent_waits(), 0);
        assert!(!holds(&seen, fp, &key));
    }
}

#[test]
fn wait_growth_uses_entries_or_exact_allocated_bytes() {
    for exact in [false, true] {
        let seen = r(exact);
        let key = long_key(9);
        let fp = Fingerprint(0, 0);
        let token = || Ok(1);
        seen.reset_recent_growth();
        assert_eq!(
            seen.recent_admit(fp, &key, 0, 0, &token).unwrap(),
            RecentAdmission::Candidate(1)
        );
        assert_eq!(seen.recent_growth(false), 1);
        if exact {
            assert!(seen.recent_growth(true) >= key.as_bytes().len());
        } else {
            assert_eq!(seen.recent_growth(true), 1);
        }
        assert_eq!(
            seen.recent_admit(fp, &key, 1, 0, &token).unwrap(),
            RecentAdmission::Duplicate
        );
        assert_eq!(seen.recent_growth(false), 1);
        seen.reset_recent_growth();
        assert_eq!(seen.recent_growth(false), 0);
    }
}

#[test]
fn the_zero_fingerprint_goes_to_partition_0_at_each_sweep() {
    for shards in [1, 1024] {
        let seen = Visited::flat(Some(shards));
        for _ in 0..2 {
            for fp in [
                Fingerprint(5 << 56, 1),
                Fingerprint(0, 0),
                Fingerprint(0, 7),
            ] {
                assert!(seen.flat_insert(fp));
            }
            let mut counts = [0; 256];
            let mut swept = Vec::new();
            seen.flat_sweep_for_retention(
                &mut |partitions| {
                    counts = *partitions;
                    Ok(())
                },
                &mut |fp| {
                    swept.push(fp);
                    Ok(())
                },
            )
            .unwrap();
            seen.release_recent();
            assert_eq!(
                swept,
                [
                    Fingerprint(0, 0),
                    Fingerprint(0, 7),
                    Fingerprint(5 << 56, 1)
                ]
            );
            assert_eq!((counts[0], counts[5]), (2, 1));
            assert!(!seen.flat_contains(Fingerprint(0, 0)));
            assert_eq!(seen.flat_load().0, 0);
        }
    }
}
