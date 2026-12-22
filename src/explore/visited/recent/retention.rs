use super::*;
use crate::explore::worker_panic::LockAny;

impl Visited {
    #[cfg(test)]
    pub(in crate::explore) fn flat_retain_after_sweep(
        &self,
        cap: usize,
        cache: bool,
    ) -> Result<(), String> {
        self.flat
            .as_ref()
            .expect("a flat seen set")
            .retain_after_sweep(self.recent_clock.epoch(), cap, cache)
    }

    pub(in crate::explore) fn exact_retain_after_sweep(
        &self,
        cap: usize,
        bytes: bool,
        cache: bool,
    ) -> Result<(), String> {
        let now = self.recent_clock.epoch();
        let slot_age = |slot: &Slot| now.saturating_sub(slot.epoch).min(40) as usize;
        let eligible = |slot: &Slot| cache || matches!(slot.recent, RecentKind::Wait { .. });
        let mut counts = [0usize; 41];
        for lock in &self.shards {
            let shard = lock.lock_any();
            let slots = shard.primary.iter().chain(
                shard
                    .collisions
                    .iter()
                    .flat_map(|(fp, slots)| slots.iter().map(move |slot| (fp, slot))),
            );
            for (_, slot) in slots {
                if eligible(slot) {
                    counts[slot_age(slot)] += 1;
                }
            }
        }
        let cutoff = |count: usize| {
            let mut younger = 0usize;
            for (a, &number) in counts.iter().enumerate() {
                if younger.saturating_add(number) >= count {
                    return (a, count.saturating_sub(younger));
                }
                younger += number;
            }
            (40, counts[40])
        };
        let make_shard = |source: &VisitedShard,
                          threshold: usize,
                          ties: &mut usize,
                          slabs: &mut std::collections::HashSet<usize>|
         -> Result<VisitedShard, String> {
            let mut result = VisitedShard::default();
            let slots = source.primary.iter().chain(
                source
                    .collisions
                    .iter()
                    .flat_map(|(fp, slots)| slots.iter().map(move |slot| (fp, slot))),
            );
            for (fp, old) in slots {
                if !eligible(old) {
                    continue;
                }
                let a = slot_age(old);
                if a > threshold || (a == threshold && *ties == 0) {
                    continue;
                }
                if a == threshold {
                    *ties -= 1;
                }
                let key = old.key.as_ref().expect("recent key");
                if let Some(id) = key.slab_identity() {
                    slabs
                        .try_reserve(1)
                        .map_err(|e| format!("seen sweep slab set allocation failed: {e}"))?;
                    slabs.insert(id);
                }
                let slot = Slot {
                    key: Some(key.clone()),
                    claim: None,
                    recent: if matches!(old.recent, RecentKind::Pinned(_)) {
                        RecentKind::Cached
                    } else {
                        old.recent
                    },
                    epoch: old.epoch,
                };
                result.key_bytes = result.key_bytes.saturating_add(key.allocated_bytes());
                result.claimless += 1;
                result
                    .primary
                    .try_reserve(1)
                    .map_err(|e| format!("seen sweep primary allocation failed: {e}"))?;
                match result.primary.entry(*fp) {
                    std::collections::hash_map::Entry::Vacant(v) => {
                        v.insert(slot);
                    }
                    std::collections::hash_map::Entry::Occupied(_) => {
                        result.collisions.try_reserve(1).map_err(|e| {
                            format!("seen sweep collision map allocation failed: {e}")
                        })?;
                        let slots = result.collisions.entry(*fp).or_default();
                        let before = slots.capacity();
                        slots.try_reserve(1).map_err(|e| {
                            format!("seen sweep collision vector allocation failed: {e}")
                        })?;
                        slots.push(slot);
                        result.collision_entries += 1;
                        result.collision_capacity += slots.capacity() - before;
                    }
                }
            }
            Ok(result)
        };
        let cost = |count: usize| -> Result<usize, String> {
            if !bytes {
                return Ok(count);
            }
            let (threshold, mut ties) = cutoff(count);
            let mut slabs = std::collections::HashSet::new();
            let mut total = 0usize;
            for lock in &self.shards {
                let shard = lock.lock_any();
                total = total.saturating_add(
                    make_shard(&shard, threshold, &mut ties, &mut slabs)?.estimated_bytes(),
                );
            }
            Ok(total
                .saturating_add(
                    slabs
                        .len()
                        .saturating_mul(crate::explore::row_slab::SLAB_BYTES),
                )
                .saturating_add(hash_capacity_charge::<usize>(slabs.capacity())))
        };
        let half = cap / 2;
        let mut low = 0;
        let mut high: usize = counts.iter().sum();
        let total = high;
        while low < high {
            let mid = low + (high - low).div_ceil(2);
            if cost(mid)? <= half {
                low = mid;
            } else {
                high = mid - 1;
            }
        }
        if bytes && low == 0 && total > 0 && cost(1)? <= cap {
            low = 1;
        }
        let expected_charge = if bytes { Some(cost(low)?) } else { None };
        let mut slab_keys = 0usize;
        let mut slab_payload = 0usize;
        let mut retained_slabs = std::collections::HashSet::new();
        let (threshold, mut ties) = cutoff(low);
        for (index, lock) in self.shards.iter().enumerate() {
            let mut shard = lock.lock_any();
            let replacement = make_shard(&shard, threshold, &mut ties, &mut retained_slabs)?;
            for slot in replacement
                .primary
                .values()
                .chain(replacement.collisions.values().flatten())
            {
                let key = slot.key.as_ref().expect("recent key");
                if key.slab_identity().is_some() {
                    slab_keys += 1;
                    slab_payload += key.slab_bytes();
                }
            }
            self.set_shard_bytes(index, replacement.estimated_bytes());
            *shard = replacement;
        }
        self.recent_slab_bytes
            .store(slab_payload, Ordering::Relaxed);
        self.recent_slab_keys.store(slab_keys, Ordering::Relaxed);
        *self.recent_slabs.lock_any() = retained_slabs;
        if self.recent_len() != low
            || expected_charge.is_some_and(|expected| self.recent_bytes() != expected)
        {
            return Err("seen sweep survivor charge changed during rebuild".into());
        }
        Ok(())
    }

    pub(in crate::explore) fn recent_age_rebase(&self, period: usize) {
        let now = self.recent_clock.epoch();
        if let Some(flat) = &self.flat {
            flat.recent_rebase(now);
        } else {
            for shard in &self.shards {
                let mut shard = shard.lock_any();
                let VisitedShard {
                    primary,
                    collisions,
                    ..
                } = &mut *shard;
                for slot in primary
                    .values_mut()
                    .chain(collisions.values_mut().flatten())
                {
                    slot.epoch = rebased_epoch(now, slot.epoch);
                }
            }
        }
        self.recent_clock.reset(period);
    }

    pub(in crate::explore) fn recent_bytes(&self) -> usize {
        let estimate = self
            .shard_bytes
            .iter()
            .map(|bytes| bytes.load(Ordering::Relaxed))
            .fold(0usize, usize::saturating_add);
        let slabs = self.recent_slabs.lock_any();
        estimate
            .saturating_add(hash_capacity_charge::<usize>(slabs.capacity()))
            .saturating_add(
                slabs
                    .len()
                    .saturating_mul(crate::explore::row_slab::SLAB_BYTES),
            )
    }

    pub(in crate::explore) fn recent_slab_keys(&self) -> usize {
        self.recent_slab_keys.load(Ordering::Relaxed)
    }

    pub(in crate::explore) fn recent_len(&self) -> usize {
        self.shards
            .iter()
            .map(|shard| {
                let shard = shard.lock_any();
                shard.primary.len() + shard.collision_entries
            })
            .sum()
    }
}
