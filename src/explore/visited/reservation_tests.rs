use super::*;

#[test]
fn pending_claim_has_exactly_one_owner_and_never_exposes_a_reserved_id() {
    let seen = Visited::new(12, true);
    let key = EncodedState::from_bytes(vec![7; 40]);
    let claim = seen.claim(&key).unwrap();
    #[cfg(feature = "native")]
    let owners: usize = thread::scope(|scope| {
        let handles: Vec<_> = (0..12)
            .map(|_| {
                let claim = &claim;
                scope.spawn(move || usize::from(claim.reserve()))
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| handle.join().unwrap())
            .sum()
    });
    #[cfg(not(feature = "native"))]
    let owners = usize::from(claim.reserve());
    assert_eq!(owners, 1);
    assert_eq!(claim.id(), None);
    assert!(!claim.reserve());
    seen.assign(&key, &claim, 3);
    assert_eq!(seen.claim(&key).unwrap().id(), Some(3));
    assert!(!claim.reserve());
}

#[cfg(feature = "native")]
#[test]
fn preassigned_claim_has_one_owner_and_keeps_its_id() {
    const WORKERS: usize = 12;
    for id in [0, 3, crate::explore::id_limit::MAX_IDS - 1] {
        let claim = SeenEntry::with_id(id);
        assert_eq!(claim.id(), Some(id));
        let start = std::sync::Barrier::new(WORKERS);
        let owners: usize = thread::scope(|scope| {
            let handles: Vec<_> = (0..WORKERS)
                .map(|_| {
                    scope.spawn(|| {
                        start.wait();
                        usize::from(claim.reserve())
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|handle| handle.join().unwrap())
                .sum()
        });
        assert_eq!(owners, 1, "preassigned ID {id}");
        assert_eq!(claim.id(), Some(id));
        assert!(!claim.reserve());
        assert_eq!(claim.id(), Some(id));
    }
}
