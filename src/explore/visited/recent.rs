use super::*;
use crate::explore::worker_panic::LockAny;

mod retention;

mod charges;
pub(in crate::explore) use charges::SweepShape;
mod flat_access;
pub(in crate::explore) use flat::{FLAT_SORT_BYTES, flat_retention_reserve};

impl Visited {
    pub(in crate::explore) fn is_exact(&self) -> bool {
        self.exact
    }

    pub(in crate::explore) fn key_fingerprint(&self, key: &EncodedState) -> Fingerprint {
        if let Some(parts) = self.longest_key.parts() {
            parts.note_examined(1);
            return encoding::parts::from_bytes(key.as_bytes(), parts.tagged, |i, len| {
                parts.note_field(i, len)
            });
        }
        let fp = fingerprint(key.as_bytes());
        if self.exact && cut_fingerprints() {
            Fingerprint(fp.0 & (0xffff << 48), 0)
        } else {
            fp
        }
    }

    pub(in crate::explore) fn recent_holds_key(&self, fp: Fingerprint, key: &EncodedState) -> bool {
        let mut shard = self.shards[self.shard_index(fp)].lock_any();
        if let Some(slot) = Self::recent_slot_mut(&mut shard, fp, key) {
            slot.epoch = self.recent_clock.epoch();
            !matches!(slot.recent, RecentKind::Wait { .. })
        } else {
            false
        }
    }

    #[cfg(test)]
    pub(in crate::explore) fn recent_insert_key(&self, fp: Fingerprint, key: &EncodedState) {
        self.recent_insert_key_id(fp, key, NO_ID);
    }

    pub(in crate::explore) fn recent_insert_key_id(
        &self,
        fp: Fingerprint,
        key: &EncodedState,
        id: u32,
    ) {
        crate::ledger_scope!(Recent);
        let index = self.shard_index(fp);
        let mut shard = self.shards[index].lock_any();
        if let Some(slot) = Self::recent_slot_mut(&mut shard, fp, key) {
            slot.recent = RecentKind::Pinned(id);
            slot.epoch = self.recent_clock.epoch();
            return;
        }
        self.recent_add_key(index, &mut shard, fp, key, RecentKind::Pinned(id), None);
    }

    fn recent_slot_mut<'a>(
        shard: &'a mut VisitedShard,
        fp: Fingerprint,
        key: &EncodedState,
    ) -> Option<&'a mut Slot> {
        if shard
            .primary
            .get(&fp)
            .is_some_and(|slot| slot.key.as_ref() == Some(key))
        {
            return shard.primary.get_mut(&fp);
        }
        shard
            .collisions
            .get_mut(&fp)?
            .iter_mut()
            .find(|slot| slot.key.as_ref() == Some(key))
    }

    fn recent_add_key(
        &self,
        index: usize,
        shard: &mut VisitedShard,
        fp: Fingerprint,
        key: &EncodedState,
        recent: RecentKind,
        pending: Option<&mut u64>,
    ) {
        crate::ledger_scope!(Recent);
        let before = shard.estimated_bytes();
        let key = key.settled();
        let in_slab = key.slab_bytes();
        let slab_growth = key.slab_identity().map_or(0, |id| {
            let mut slabs = self.recent_slabs.lock_any();
            let before = hash_capacity_charge::<usize>(slabs.capacity());
            let added = slabs.insert(id);
            usize::from(added)
                .saturating_mul(super::super::row_slab::SLAB_BYTES)
                .saturating_add(
                    hash_capacity_charge::<usize>(slabs.capacity()).saturating_sub(before),
                )
        });
        let held = key.allocated_bytes();
        if let Some(pending) = pending {
            self.recent_clock.note_buffered(pending);
        } else {
            self.recent_clock.note();
        }
        let slot = Slot {
            key: Some(key),
            claim: None,
            recent,
            epoch: self.recent_clock.epoch(),
        };
        let VisitedShard {
            primary,
            collisions,
            key_bytes,
            collision_entries,
            collision_capacity,
            claimless,
        } = &mut *shard;
        *key_bytes = key_bytes.saturating_add(held);
        *claimless += 1;
        match primary.entry(fp) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(slot);
            }
            std::collections::hash_map::Entry::Occupied(_) => {
                let slots = collisions.entry(fp).or_default();
                let old_capacity = slots.capacity();
                slots.push(slot);
                *collision_entries += 1;
                *collision_capacity += slots.capacity() - old_capacity;
            }
        }
        self.set_shard_bytes(index, shard.estimated_bytes());
        self.recent_growth_entries.fetch_add(1, Ordering::Relaxed);
        self.recent_growth_bytes.fetch_add(
            shard
                .estimated_bytes()
                .saturating_sub(before)
                .saturating_add(slab_growth),
            Ordering::Relaxed,
        );
        if in_slab > 0 {
            self.recent_slab_bytes.fetch_add(in_slab, Ordering::Relaxed);
            self.recent_slab_keys.fetch_add(1, Ordering::Relaxed);
        }
    }

    #[cfg(test)]
    pub(in crate::explore) fn recent_admit(
        &self,
        fp: Fingerprint,
        key: &EncodedState,
        position: u32,
        t: u32,
        token: &dyn Fn() -> Result<u64, String>,
    ) -> Result<RecentAdmission, String> {
        crate::ledger_scope!(Recent);
        self.recent_admit_with_pending(fp, key, position, t, token, None)
    }

    pub(in crate::explore) fn recent_admit_buffered(
        &self,
        fp: Fingerprint,
        key: &EncodedState,
        position: u32,
        t: u32,
        token: &dyn Fn() -> Result<u64, String>,
        pending: &mut u64,
    ) -> Result<RecentAdmission, String> {
        crate::ledger_scope!(Recent);
        self.recent_admit_with_pending(fp, key, position, t, token, Some(pending))
    }

    pub(in crate::explore) fn flat_admit_buffered(
        &self,
        fp: Fingerprint,
        position: u32,
        t: u32,
        token: &dyn Fn() -> Result<u64, String>,
        pending: &mut u64,
    ) -> Result<RecentAdmission, String> {
        crate::ledger_scope!(Recent);
        self.flat.as_ref().unwrap().recent_admit(
            fp,
            position,
            t,
            token,
            &self.recent_clock,
            Some(pending),
        )
    }

    pub(in crate::explore) fn claim_filter_no(
        &self,
        fp: Fingerprint,
        at: (u32, u32),
        token: &dyn Fn() -> Result<u64, String>,
        pending: &mut u64,
    ) -> Result<RecentAdmission, String> {
        self.flat.as_ref().expect("fingerprint filter").admit_claim(
            fp,
            at,
            token,
            &self.recent_clock,
            Some(pending),
            true,
        )
    }

    pub(in crate::explore) fn finish_pending_new(
        &self,
        fp: Fingerprint,
        token: u64,
    ) -> Result<(u32, u32), String> {
        crate::ledger_scope!(Recent);
        self.flat
            .as_ref()
            .expect("fingerprint filter")
            .finish_pending_new(fp, token)
    }

    fn recent_admit_with_pending(
        &self,
        fp: Fingerprint,
        key: &EncodedState,
        position: u32,
        t: u32,
        token: &dyn Fn() -> Result<u64, String>,
        pending: Option<&mut u64>,
    ) -> Result<RecentAdmission, String> {
        if let Some(flat) = &self.flat {
            return flat.recent_admit(fp, position, t, token, &self.recent_clock, pending);
        }
        let index = self.shard_index(fp);
        let mut shard = self.shards[index].lock_any();
        if let Some(slot) = Self::recent_slot_mut(&mut shard, fp, key) {
            slot.epoch = self.recent_clock.epoch();
            match slot.recent {
                RecentKind::PendingNew { .. } => {
                    unreachable!("pending new claims belong to the flat table")
                }
                RecentKind::Pinned(_) | RecentKind::Cached => return Ok(RecentAdmission::Seen),
                RecentKind::Wait {
                    position: p,
                    t: old_t,
                    ..
                } if (p, old_t) <= (position, t) => return Ok(RecentAdmission::Duplicate),
                RecentKind::Wait { .. } => {}
            }
            let token = token()?;
            slot.recent = RecentKind::Wait { token, position, t };
            return Ok(RecentAdmission::Candidate(token));
        }
        let token = token()?;
        self.recent_add_key(
            index,
            &mut shard,
            fp,
            key,
            RecentKind::Wait { token, position, t },
            pending,
        );
        Ok(RecentAdmission::Candidate(token))
    }

    pub(in crate::explore) fn flush_recent_age(&self, pending: &mut u64) {
        self.recent_clock.flush(pending);
    }

    pub(in crate::explore) fn recent_issue(
        &self,
        fp: Fingerprint,
        token: &dyn Fn() -> Result<u64, String>,
    ) -> Result<u64, String> {
        if let Some(flat) = &self.flat {
            return flat.recent_issue(fp, token);
        }
        let _shard = self.shards[self.shard_index(fp)].lock_any();
        token()
    }

    pub(in crate::explore) fn recent_growth(&self, bytes: bool) -> usize {
        if let Some(flat) = &self.flat {
            return flat.recent_growth();
        }
        if bytes {
            self.recent_growth_bytes.load(Ordering::Relaxed)
        } else {
            self.recent_growth_entries.load(Ordering::Relaxed)
        }
    }

    pub(in crate::explore) fn reset_recent_growth(&self) {
        self.recent_growth_entries.store(0, Ordering::Relaxed);
        self.recent_growth_bytes.store(0, Ordering::Relaxed);
        if let Some(flat) = &self.flat {
            flat.reset_recent_growth();
        }
    }

    pub(in crate::explore) fn recent_decide(
        &self,
        fp: Fingerprint,
        key: Option<&EncodedState>,
        token: u64,
        seen: bool,
    ) {
        if let Some(flat) = &self.flat {
            flat.recent_decide(fp, token, seen);
            return;
        }
        let mut shard = self.shards[self.shard_index(fp)].lock_any();
        if let Some(slot) = Self::recent_slot_mut(&mut shard, fp, key.expect("exact decision key"))
            && matches!(slot.recent, RecentKind::Wait { token: current, .. } if current == token)
            && seen
        {
            slot.recent = RecentKind::Cached;
        }
    }

    pub(in crate::explore) fn recent_waits(&self) -> usize {
        if let Some(flat) = &self.flat {
            return flat.recent_waits();
        }
        self.shards
            .iter()
            .map(|shard| {
                let shard = shard.lock_any();
                shard
                    .primary
                    .values()
                    .chain(shard.collisions.values().flatten())
                    .filter(|slot| matches!(slot.recent, RecentKind::Wait { .. }))
                    .count()
            })
            .sum()
    }

    pub(in crate::explore) fn recent_pinned(&self) -> usize {
        if let Some(flat) = &self.flat {
            return flat.recent_pinned();
        }
        self.shards
            .iter()
            .map(|shard| {
                let shard = shard.lock_any();
                shard
                    .primary
                    .values()
                    .chain(shard.collisions.values().flatten())
                    .filter(|slot| matches!(slot.recent, RecentKind::Pinned(_)))
                    .count()
            })
            .sum()
    }

    #[cfg(test)]
    pub(in crate::explore) fn recent_pin_flat(&self, fp: Fingerprint) {
        self.recent_pin_flat_id(fp, NO_ID);
    }

    pub(in crate::explore) fn recent_pin_flat_id(&self, fp: Fingerprint, id: u32) {
        self.flat
            .as_ref()
            .expect("a flat seen set")
            .recent_pin_id(fp, &self.recent_clock, id);
    }

    pub(in crate::explore) fn recent_age_due(&self) -> bool {
        self.recent_clock.due()
    }

    pub(in crate::explore) fn recent_age_epoch(&self) -> u8 {
        self.recent_clock.epoch()
    }

    pub(in crate::explore) fn release_recent(&self) {
        if let Some(flat) = &self.flat {
            flat.release_recent();
        } else {
            self.recent_clear();
        }
    }

    pub(in crate::explore) fn recent_clear(&self) {
        for (index, shard) in self.shards.iter().enumerate() {
            *shard.lock_any() = VisitedShard::default();
            self.set_shard_bytes(index, 0);
        }
        self.recent_slab_bytes.store(0, Ordering::Relaxed);
        self.recent_slab_keys.store(0, Ordering::Relaxed);
        *self.recent_slabs.lock_any() = std::collections::HashSet::new();
    }

    #[cfg(test)]
    pub(in crate::explore) fn recent_take_sorted(&self) -> Vec<(Fingerprint, EncodedState)> {
        let entries = self.recent_pinned_sorted().expect("test allocation");
        self.recent_clear();
        entries
    }

    pub(in crate::explore) fn recent_pinned_sorted_ids(
        &self,
    ) -> Result<Vec<(Fingerprint, EncodedState, u32)>, String> {
        let mut entries = Vec::new();
        entries
            .try_reserve(self.recent_pinned())
            .map_err(|e| format!("seen sweep sorted key allocation failed: {e}"))?;
        for shard in &self.shards {
            let shard = shard.lock_any();
            let primary = shard.primary.iter();
            let collisions = shard
                .collisions
                .iter()
                .flat_map(|(fp, slots)| slots.iter().map(move |slot| (fp, slot)));
            for (fp, slot) in primary.chain(collisions) {
                let RecentKind::Pinned(id) = slot.recent else {
                    continue;
                };
                let key = slot.key.clone().expect("R holds the key of each slot");
                entries.push((*fp, key, id));
            }
        }
        entries.sort_unstable_by(|a, b| {
            (a.0.0, a.0.1, a.1.as_bytes()).cmp(&(b.0.0, b.0.1, b.1.as_bytes()))
        });
        Ok(entries)
    }

    pub(in crate::explore) fn recent_pinned_sorted(
        &self,
    ) -> Result<Vec<(Fingerprint, EncodedState)>, String> {
        let mut entries = Vec::new();
        entries
            .try_reserve(self.recent_pinned())
            .map_err(|e| format!("seen sweep sorted key allocation failed: {e}"))?;
        for shard in &self.shards {
            let shard = shard.lock_any();
            let primary = shard.primary.iter();
            let collisions = shard
                .collisions
                .iter()
                .flat_map(|(fp, slots)| slots.iter().map(move |slot| (fp, slot)));
            for (fp, slot) in primary.chain(collisions) {
                if !matches!(slot.recent, RecentKind::Pinned(_)) {
                    continue;
                }
                let key = slot.key.clone().expect("R holds the key of each slot");
                entries.push((*fp, key));
            }
        }
        entries.sort_unstable_by(|a, b| {
            (a.0.0, a.0.1, a.1.as_bytes()).cmp(&(b.0.0, b.0.1, b.1.as_bytes()))
        });
        Ok(entries)
    }
}

fn cut_fingerprints() -> bool {
    static CUT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *CUT.get_or_init(|| crate::test_hook!("SEEN_FP_BITS").is_ok_and(|bits| bits == "16"))
}

#[cfg(test)]
mod tests;

mod pinned;
