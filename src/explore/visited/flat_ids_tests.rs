use super::*;
use std::sync::atomic::{AtomicUsize, Ordering};

fn fp(n: u64) -> Fingerprint {
    Fingerprint(
        n.wrapping_mul(0x9E37_79B9_7F4A_7C15),
        n.wrapping_mul(31).wrapping_add(5),
    )
}

#[test]
fn a_new_state_takes_its_id_in_the_claim_and_the_loser_reads_it() {
    for shard_bits in [0, 3] {
        let seen = FlatSeen::new(shard_bits).with_ids();
        let next = AtomicUsize::new(0);
        let take = || Some(next.fetch_add(1, Ordering::Relaxed));
        let mut ids = vec![];
        for n in 0..5000u64 {
            let f = if n == 7 { Fingerprint(0, 0) } else { fp(n) };
            let (won, id) = seen.insert_with_id(f, &take).unwrap();
            assert!(won);
            assert_eq!(id as u64, n);
            ids.push((f, id));
        }
        assert_eq!(next.load(Ordering::Relaxed), 5000);
        for &(f, id) in &ids {
            assert_eq!(seen.insert_with_id(f, &take), Some((false, id)));
        }
        assert_eq!(next.load(Ordering::Relaxed), 5000, "a loser took an ID");
        let list = seen.ids_list();
        assert_eq!(list.len(), 5000);
        assert!(
            list.windows(2).all(|w| w[0].1 + 1 == w[1].1),
            "dense and sorted by ID"
        );
        assert_eq!(
            list.iter()
                .map(|&(f, id)| (f, id))
                .collect::<std::collections::HashSet<_>>(),
            ids.into_iter().collect()
        );
        assert_eq!(seen.len(), 5000);
    }
}

#[test]
fn no_id_inserts_nothing() {
    let seen = FlatSeen::new(0).with_ids();
    assert_eq!(seen.insert_with_id(fp(1), &|| None), None);
    assert_eq!(seen.insert_with_id(Fingerprint(0, 0), &|| None), None);
    assert_eq!(seen.len(), 0);
    assert_eq!(seen.insert_with_id(fp(1), &|| Some(9)), Some((true, 9)));
    assert_eq!(seen.insert_with_id(fp(1), &|| None), Some((false, 9)));
}

#[test]
fn racing_workers_agree_on_the_id() {
    let seen = FlatSeen::new(2).with_ids();
    let next = AtomicUsize::new(0);
    let wins = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for t in 0..8u64 {
            let (seen, next, wins) = (&seen, &next, &wins);
            scope.spawn(move || {
                for n in 0..3000u64 {
                    let n = (n * (2 * t + 1)) % 3000;
                    let (won, id) = seen
                        .insert_with_id(fp(n), &|| Some(next.fetch_add(1, Ordering::Relaxed)))
                        .unwrap();
                    wins.fetch_add(usize::from(won), Ordering::Relaxed);
                    let again = seen
                        .insert_with_id(fp(n), &|| panic!("a second ID"))
                        .unwrap();
                    assert_eq!(again, (false, id));
                }
            });
        }
    });
    assert_eq!(wins.load(Ordering::Relaxed), 3000);
    assert_eq!(next.load(Ordering::Relaxed), 3000);
    assert_eq!(seen.ids_list().len(), 3000);
}

#[test]
fn a_sweep_carries_the_ids_of_the_survivors_and_a_later_growth_keeps_them() {
    for shard_bits in [0, 2] {
        let seen = FlatSeen::new(shard_bits).with_ids();
        let next = AtomicUsize::new(0);
        let take = || Some(next.fetch_add(1, Ordering::Relaxed));
        let all: Vec<(Fingerprint, u32)> = (0..2000u64)
            .map(|n| {
                let f = fp(n);
                let (won, id) = seen.insert_with_id(f, &take).unwrap();
                assert!(won);
                (f, id)
            })
            .collect();
        let clock = RecentClock::new();
        for &(f, _) in all.iter().take(900) {
            seen.recent_pin(f, &clock);
        }
        seen.retain_after_sweep(clock.epoch(), 600, true).unwrap();
        let survivors: Vec<(Fingerprint, u32)> = all
            .iter()
            .copied()
            .filter(|&(f, _)| seen.contains(f))
            .collect();
        assert!(
            !survivors.is_empty() && survivors.len() < all.len(),
            "{} survivors",
            survivors.len()
        );
        for &(f, id) in &survivors {
            assert_eq!(
                seen.insert_with_id(f, &|| panic!("a survivor took a second ID")),
                Some((false, id)),
                "{shard_bits} bits"
            );
        }
        for n in 0..6000u64 {
            let admitted = seen
                .admit_claim(
                    fp(1_000_000 + n),
                    (0, n as u32),
                    &|| Ok(7),
                    &clock,
                    None,
                    true,
                )
                .unwrap();
            assert!(matches!(admitted, RecentAdmission::PendingNew(_)));
        }
        for &(f, id) in &survivors {
            assert_eq!(
                seen.insert_with_id(f, &|| panic!("a survivor took a second ID")),
                Some((false, id)),
                "{shard_bits} bits, after the growth"
            );
        }
        let listed = seen.ids_list();
        for &(f, id) in &survivors {
            assert!(listed.contains(&(f, id)), "the list has no ({f:?}, {id})");
        }
    }
}
