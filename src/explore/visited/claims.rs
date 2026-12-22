use super::*;
use crate::explore::worker_panic::LockAny;
use crate::spec_trace::spec_step;

impl Visited {
    pub(in crate::explore) fn claim(&self, key: &EncodedState) -> Result<Arc<SeenEntry>, String> {
        let fp = self.key_fingerprint(key);
        self.claim_fingerprint(key, fp)
    }

    pub(in crate::explore) fn claim_with_fingerprint_until(
        &self,
        key: &EncodedState,
        stop: &dyn Fn() -> bool,
    ) -> Result<Option<(Arc<SeenEntry>, Fingerprint, bool)>, String> {
        let fp = self.key_fingerprint(key);
        self.claim_fingerprint_until(key, fp, stop)
            .map(|claim| claim.map(|(claim, held)| (claim, fp, held)))
    }

    pub(in crate::explore) fn claim_with_id_until(
        &self,
        key: &EncodedState,
        stop: &dyn Fn() -> bool,
        take_id: &dyn Fn() -> Option<usize>,
    ) -> Result<Option<(Arc<SeenEntry>, Fingerprint, bool)>, String> {
        let fp = self.key_fingerprint(key);
        self.claim_fingerprint_until_with(key, fp, stop, Some(take_id))
            .map(|claim| claim.map(|(claim, held)| (claim, fp, held)))
    }

    fn matches(
        &self,
        slot: &Slot,
        key: &EncodedState,
        stop: &dyn Fn() -> bool,
    ) -> Result<Option<bool>, String> {
        if !self.exact {
            return Ok(Some(true));
        }
        if let Some(stored) = &slot.key {
            return Ok(Some(stored == key));
        }
        let started = self.diag.then(Instant::now);
        let result = self
            .disk
            .get()
            .expect("released keys have a disk table")
            .equals_until(
                slot.claim().id().expect("released keys have an id"),
                key,
                stop,
                self.spill_io.load(Ordering::Relaxed),
            );
        if let Some(started) = started {
            self.disk_compares.fetch_add(1, Ordering::Relaxed);
            self.disk_compare_ns
                .fetch_add(started.elapsed().as_nanos() as u64, Ordering::Relaxed);
        }
        result
    }

    pub(super) fn claim_fingerprint(
        &self,
        key: &EncodedState,
        fp: Fingerprint,
    ) -> Result<Arc<SeenEntry>, String> {
        self.claim_fingerprint_until(key, fp, &|| false)
            .map(|claim| claim.unwrap().0)
    }

    fn claim_fingerprint_until(
        &self,
        key: &EncodedState,
        fp: Fingerprint,
        stop: &dyn Fn() -> bool,
    ) -> Result<Option<(Arc<SeenEntry>, bool)>, String> {
        self.claim_fingerprint_until_with(key, fp, stop, None)
    }

    fn claim_fingerprint_until_with(
        &self,
        key: &EncodedState,
        fp: Fingerprint,
        stop: &dyn Fn() -> bool,
        take_id: Option<&dyn Fn() -> Option<usize>>,
    ) -> Result<Option<(Arc<SeenEntry>, bool)>, String> {
        self.longest_key.note(key);
        if self.entry_lookup {
            return self.claim_entry_until(key, fp, stop, take_id);
        }
        let index = self.shard_index(fp);
        let mut shard = self.shards[index].lock_any();
        spec_step!("claim_fingerprint_until_lock");
        if let Some(slot) = shard.primary.get(&fp) {
            match self.matches(slot, key, stop)? {
                Some(true) => {
                    spec_step!("claim_fingerprint_until", found = 1i64);
                    spec_step!("claim_fingerprint_until_unlock");
                    return Ok(Some((Arc::clone(slot.claim()), false)));
                }
                None => return Ok(None),
                Some(false) => {
                    spec_step!("claim_fingerprint_until", found = 2i64);
                }
            }
            if let Some(slots) = shard.collisions.get(&fp) {
                for slot in slots {
                    match self.matches(slot, key, stop)? {
                        Some(true) => {
                            spec_step!("claim_fingerprint_until_collision", found = 1i64);
                            spec_step!("claim_fingerprint_until_unlock");
                            return Ok(Some((Arc::clone(slot.claim()), false)));
                        }
                        None => return Ok(None),
                        Some(false) => {
                            spec_step!("claim_fingerprint_until_collision", found = 2i64);
                        }
                    }
                }
            }
            spec_step!("claim_fingerprint_until_collision", found = 0i64);
        } else {
            spec_step!("claim_fingerprint_until", found = 0i64);
        }
        let claim = match take_id {
            Some(take_id) => match take_id() {
                Some(id) => Arc::new(SeenEntry::with_id(id)),
                None => return Ok(None),
            },
            None => Arc::new(SeenEntry {
                id: AtomicUsize::new(usize::MAX),
            }),
        };
        let slot = Slot {
            key: self.exact.then(|| key.settled()),
            claim: Some(Arc::clone(&claim)),
            recent: RecentKind::Pinned(NO_ID),
            epoch: 40,
        };
        shard.key_bytes += slot.key.as_ref().map_or(0, EncodedState::allocated_bytes);
        if let std::collections::hash_map::Entry::Vacant(e) = shard.primary.entry(fp) {
            e.insert(slot);
        } else {
            let slots = shard.collisions.entry(fp).or_default();
            let old_capacity = slots.capacity();
            slots.push(slot);
            let added_capacity = slots.capacity() - old_capacity;
            shard.collision_entries += 1;
            shard.collision_capacity += added_capacity;
        }
        self.set_shard_bytes(index, shard.estimated_bytes());
        spec_step!("claim_fingerprint_until_insert");
        spec_step!("claim_fingerprint_until_unlock");
        Ok(Some((claim, self.exact)))
    }

    fn claim_entry_until(
        &self,
        key: &EncodedState,
        fp: Fingerprint,
        stop: &dyn Fn() -> bool,
        take_id: Option<&dyn Fn() -> Option<usize>>,
    ) -> Result<Option<(Arc<SeenEntry>, bool)>, String> {
        crate::ledger_scope!(Recent);
        use std::collections::hash_map::Entry;
        let new_claim = || -> Option<Arc<SeenEntry>> {
            match take_id {
                Some(take_id) => take_id().map(|id| Arc::new(SeenEntry::with_id(id))),
                None => Some(Arc::new(SeenEntry {
                    id: AtomicUsize::new(usize::MAX),
                })),
            }
        };
        let index = self.shard_index(fp);
        let mut shard = self.shards[index].lock_any();
        spec_step!("claim_fingerprint_until_lock");
        match shard.primary.entry(fp) {
            Entry::Occupied(entry) => match self.matches(entry.get(), key, stop)? {
                Some(true) => {
                    spec_step!("claim_entry_until", found = 1i64);
                    spec_step!("claim_fingerprint_until_unlock");
                    return Ok(Some((Arc::clone(entry.get().claim()), false)));
                }
                None => return Ok(None),
                Some(false) => {
                    spec_step!("claim_entry_until", found = 2i64);
                }
            },
            Entry::Vacant(entry) => {
                spec_step!("claim_entry_until", found = 0i64);
                #[cfg(feature = "spec-trace")]
                let atomic = crate::spec_trace::atomic_section();
                let Some(claim) = new_claim() else {
                    return Ok(None);
                };
                let slot = Slot {
                    key: self.exact.then(|| key.settled()),
                    claim: Some(Arc::clone(&claim)),
                    recent: RecentKind::Pinned(NO_ID),
                    epoch: 40,
                };
                let bytes = slot.key.as_ref().map_or(0, EncodedState::allocated_bytes);
                entry.insert(slot);
                shard.key_bytes += bytes;
                self.set_shard_bytes(index, shard.estimated_bytes());
                spec_step!(
                    "claim_fingerprint_until_insert",
                    id = claim.id().map_or(-1i64, |id| id as i64)
                );
                #[cfg(feature = "spec-trace")]
                drop(atomic);
                spec_step!("claim_fingerprint_until_unlock");
                return Ok(Some((claim, self.exact)));
            }
        }
        if let Some(slots) = shard.collisions.get(&fp) {
            for slot in slots {
                match self.matches(slot, key, stop)? {
                    Some(true) => {
                        spec_step!("claim_fingerprint_until_collision", found = 1i64);
                        spec_step!("claim_fingerprint_until_unlock");
                        return Ok(Some((Arc::clone(slot.claim()), false)));
                    }
                    None => return Ok(None),
                    Some(false) => {
                        spec_step!("claim_fingerprint_until_collision", found = 2i64);
                    }
                }
            }
        }
        spec_step!("claim_fingerprint_until_collision", found = 0i64);
        let Some(claim) = new_claim() else {
            return Ok(None);
        };
        let slot = Slot {
            key: self.exact.then(|| key.settled()),
            claim: Some(Arc::clone(&claim)),
            recent: RecentKind::Pinned(NO_ID),
            epoch: 40,
        };
        shard.key_bytes += slot.key.as_ref().map_or(0, EncodedState::allocated_bytes);
        let slots = shard.collisions.entry(fp).or_default();
        let old_capacity = slots.capacity();
        slots.push(slot);
        let added_capacity = slots.capacity() - old_capacity;
        shard.collision_entries += 1;
        shard.collision_capacity += added_capacity;
        self.set_shard_bytes(index, shard.estimated_bytes());
        spec_step!("claim_fingerprint_until_insert");
        spec_step!("claim_fingerprint_until_unlock");
        Ok(Some((claim, self.exact)))
    }

    pub(in crate::explore) fn get(
        &self,
        key: &EncodedState,
    ) -> Result<(Option<usize>, bool), String> {
        let fp = self.key_fingerprint(key);
        let (claim, held) = self.claim_fingerprint_until(key, fp, &|| false)?.unwrap();
        Ok((claim.id(), held))
    }

    pub(in crate::explore) fn insert(&self, key: &EncodedState, id: usize) -> Result<(), String> {
        crate::ledger_scope!(Recent);
        let claim = self.claim(key)?;
        self.assign(key, &claim, id);
        Ok(())
    }

    pub(in crate::explore) fn assign(&self, key: &EncodedState, claim: &Arc<SeenEntry>, id: usize) {
        crate::ledger_scope!(Recent);
        claim.assign(id);
        if self.disk.get().is_none() {
            return;
        }
        self.release_key(claim, self.key_fingerprint(key));
    }

    pub(in crate::explore) fn assign_pending(&self, claim: &Arc<SeenEntry>, id: usize) {
        claim.assign(id);
    }

    pub(in crate::explore) fn release_stored_key(&self, claim: &Arc<SeenEntry>, fp: Fingerprint) {
        if self.disk.get().is_some() {
            self.release_key(claim, fp);
        }
    }

    fn release_key(&self, claim: &Arc<SeenEntry>, fp: Fingerprint) {
        let index = self.shard_index(fp);
        let mut shard = self.shards[index].lock_any();
        let slot = if Arc::ptr_eq(shard.primary[&fp].claim(), claim) {
            shard.primary.get_mut(&fp).unwrap()
        } else {
            shard
                .collisions
                .get_mut(&fp)
                .unwrap()
                .iter_mut()
                .find(|slot| Arc::ptr_eq(slot.claim(), claim))
                .unwrap()
        };
        let released = slot.key.take().map_or(0, |key| key.allocated_bytes());
        shard.key_bytes -= released;
        self.set_shard_bytes(index, shard.estimated_bytes());
    }
}
