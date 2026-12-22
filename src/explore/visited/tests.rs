use super::charge::hash_buckets;
use super::*;
#[cfg(feature = "native")]
#[test]
fn concurrent_duplicates_share_one_claim() {
    let seen = Visited::new(12, true);
    let key = EncodedState::from_bytes(vec![7; 40]);
    let entries = thread::scope(|scope| {
        let handles: Vec<_> = (0..12)
            .map(|_| {
                let seen = &seen;
                let key = &key;
                scope.spawn(move || seen.claim(key).unwrap())
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap())
            .collect::<Vec<_>>()
    });
    assert!(entries.iter().all(|entry| Arc::ptr_eq(entry, &entries[0])));
}

#[test]
fn exact_claims_compare_bytes_even_when_fingerprints_collide() {
    let seen = Visited::new(12, true);
    let a = EncodedState::from_bytes(vec![1]);
    let b = EncodedState::from_bytes(vec![2]);
    let fp = Fingerprint(0, 0);
    let first = seen.claim_fingerprint(&a, fp).unwrap();
    let first_bytes = seen.estimated_bytes();
    let second = seen.claim_fingerprint(&b, fp).unwrap();
    assert!(!Arc::ptr_eq(&first, &second));
    let resident_bytes = seen.estimated_bytes();
    assert!(resident_bytes > first_bytes);
    assert_eq!(
        resident_bytes,
        seen.shards[0].lock().unwrap().estimated_bytes()
    );
    first.assign(0);
    second.assign(1);
    assert_eq!(seen.claim_fingerprint(&a, fp).unwrap().id(), Some(0));
    assert_eq!(seen.claim_fingerprint(&b, fp).unwrap().id(), Some(1));
    let path = std::env::temp_dir().join(format!(
        "talia-collision-spill-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    let mut states = StateTable::Memory(vec![a.clone(), b.clone()]);
    states.spill(path.clone()).unwrap();
    seen.spill(&states);
    assert_eq!(seen.resident_key_count(), 0);
    assert_eq!(
        seen.estimated_bytes(),
        resident_bytes - a.allocated_bytes() - b.allocated_bytes()
    );
    assert_eq!(seen.claim_fingerprint(&a, fp).unwrap().id(), Some(0));
    assert_eq!(seen.claim_fingerprint(&b, fp).unwrap().id(), Some(1));
    drop(seen);
    drop(states);
    fs::remove_file(path.with_extension("offsets")).unwrap();
    fs::remove_file(path).unwrap();
    let compact = Visited::new(1, false);
    assert!(Arc::ptr_eq(
        &compact.claim_fingerprint(&a, fp).unwrap(),
        &compact.claim_fingerprint(&b, fp).unwrap()
    ));
}

#[test]
fn a_claim_tells_when_the_slot_holds_its_key() {
    let seen = Visited::new(1, true);
    let key = EncodedState::from_bytes(vec![7; 100]);
    let claim = |seen: &Visited, key: &EncodedState| {
        let claimed = seen.claim_with_fingerprint_until(key, &|| false);
        claimed.unwrap().unwrap().2
    };
    assert!(claim(&seen, &key));
    let copy = EncodedState::from_bytes(vec![7; 100]);
    assert!(!claim(&seen, &copy));
    let shared = memory::shared_row_bytes;
    assert_eq!(shared(&key.clone(), None, Some(&key)), 100);
    assert_eq!(shared(&copy, None, Some(&key)), 0);
    assert_eq!(shared(&key.clone(), None, None), 0);
    let small = EncodedState::from_bytes(vec![7; 15]);
    assert!(claim(&seen, &small));
    assert_eq!(shared(&small.clone(), None, Some(&small)), 0);
    assert!(!claim(&Visited::new(1, false), &key));
    let state = EncodedState::Tail(crate::explore::row_slab::RowBlock::copy(&[0u8; 101]));
    let allowed = state.tagged(0);
    let both = shared(&state, Some(&allowed.clone()), Some(&allowed));
    assert_eq!(both, 100 + 101);
    let stopped = state.tagged(1);
    let one = shared(&state, Some(&stopped.clone()), Some(&stopped));
    assert_eq!(one, 101);
}

#[test]
fn hash_buckets_is_the_inverse_of_the_capacity_of_a_map() {
    type Entry = (Fingerprint, (RecentKind, u8));
    let mut map: HashMap<u64, Entry> = HashMap::default();
    let mut seen_capacities = std::collections::BTreeSet::new();
    for key in 0..20_000u64 {
        map.insert(key, (Fingerprint(key, key), (RecentKind::Cached, 0)));
        seen_capacities.insert(map.capacity());
    }
    assert!(seen_capacities.len() >= 8, "{seen_capacities:?}");
    for capacity in seen_capacities {
        let buckets = hash_buckets(capacity);
        assert!(buckets.is_power_of_two(), "{capacity}: {buckets}");
        let usable = if buckets <= 8 {
            buckets - 1
        } else {
            buckets / 8 * 7
        };
        assert_eq!(usable, capacity, "{buckets} buckets");
        assert!(
            hash_allocated_bytes::<Entry>(capacity) < hash_capacity_charge::<Entry>(capacity),
            "{capacity}"
        );
    }
    let big = 1_835_008;
    let (charged, allocated) = (
        hash_capacity_charge::<Entry>(big) as f64,
        hash_allocated_bytes::<Entry>(big) as f64,
    );
    assert!(
        (charged / allocated - 1.75).abs() < 0.01,
        "{charged} / {allocated}"
    );
    assert_eq!(hash_buckets(0), 0);
    assert_eq!(hash_allocated_bytes::<Entry>(0), 0);
    assert!(!resident_charge_on());
    let inside =
        with_resident_charge(|| (resident_charge_on(), hash_capacity_charge::<Entry>(big)));
    assert_eq!(inside, (true, hash_allocated_bytes::<Entry>(big)));
    assert!(!resident_charge_on());
}
