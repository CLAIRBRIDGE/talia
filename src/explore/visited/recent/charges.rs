use super::*;
use crate::explore::worker_panic::LockAny;

pub(in crate::explore) struct LivePassCharge<'a>(&'a AtomicUsize);

impl LivePassCharge<'_> {
    pub(in crate::explore) fn set(&self, bytes: usize) {
        self.0.store(bytes, Ordering::Release);
    }
}

impl Drop for LivePassCharge<'_> {
    fn drop(&mut self) {
        self.0.store(0, Ordering::Release);
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(in crate::explore) struct SweepShape {
    pub(in crate::explore) entries: usize,
    pub(in crate::explore) key_bytes: usize,
    pub(in crate::explore) longest: usize,
    pub(in crate::explore) part_entries: usize,
    pub(in crate::explore) part_key_bytes: usize,
}

impl Visited {
    pub(in crate::explore) fn confirm_live_charge(&self) -> LivePassCharge<'_> {
        LivePassCharge(&self.confirm_live_bytes)
    }

    pub(in crate::explore) fn phase_b_live_charge(&self) -> LivePassCharge<'_> {
        LivePassCharge(&self.phase_b_live_bytes)
    }

    pub(in crate::explore) fn phase_b_live_bytes(&self) -> usize {
        self.phase_b_live_bytes.load(Ordering::Acquire)
    }

    #[cfg(feature = "native")]
    pub(in crate::explore) fn pool_live_charge(&self) -> LivePassCharge<'_> {
        LivePassCharge(&self.pool_live_bytes)
    }

    pub(in crate::explore) fn level_live_charge(&self) -> LivePassCharge<'_> {
        LivePassCharge(&self.level_live_bytes)
    }

    pub(in crate::explore) fn set_level_live_bytes(&self, bytes: usize) {
        self.level_live_bytes.store(bytes, Ordering::Release);
    }

    pub(in crate::explore) fn recent_sweep_shape(&self) -> SweepShape {
        if let Some(flat) = &self.flat {
            return SweepShape {
                entries: flat.load().0,
                ..SweepShape::default()
            };
        }
        let mut shape = SweepShape::default();
        let mut parts = [(0usize, 0usize); 256];
        for lock in &self.shards {
            let shard = lock.lock_any();
            for (fp, slot) in shard.primary.iter().chain(
                shard
                    .collisions
                    .iter()
                    .flat_map(|(fp, slots)| slots.iter().map(move |slot| (fp, slot))),
            ) {
                shape.entries = shape.entries.saturating_add(1);
                let part = &mut parts[(fp.0 >> 56) as usize];
                part.0 += 1;
                if let Some(key) = &slot.key {
                    let len = key.as_bytes().len();
                    shape.key_bytes = shape.key_bytes.saturating_add(len);
                    shape.longest = shape.longest.max(len);
                    part.1 = part.1.saturating_add(len);
                }
            }
        }
        for (entries, bytes) in parts {
            shape.part_entries = shape.part_entries.max(entries);
            shape.part_key_bytes = shape.part_key_bytes.max(bytes);
        }
        shape
    }

    pub(in crate::explore) fn recent_sweep_reservation(&self) -> &AtomicUsize {
        &self.recent_sweep_reserved
    }

    pub(in crate::explore) fn set_recent_run_bytes(&self, bytes: usize) {
        self.recent_run_bytes.store(bytes, Ordering::Relaxed);
    }

    pub(in crate::explore) fn exact_rebuild_charge(entries: usize, retained: usize) -> usize {
        let survivors = (entries / 2 + entries / 16 + 16).min(retained.saturating_add(16));
        let capacity = survivors.saturating_mul(2).saturating_add(16);
        hash_capacity_charge::<(Fingerprint, Slot)>(capacity)
            .saturating_add(hash_capacity_charge::<(Fingerprint, Vec<Slot>)>(16))
            .saturating_add(hash_capacity_charge::<usize>(capacity))
    }

    #[cfg(test)]
    pub(in crate::explore) fn recent_rebuild_charge(entries: usize) -> usize {
        let capacity = entries.saturating_mul(2).saturating_add(16);
        hash_capacity_charge::<(Fingerprint, Slot)>(capacity)
            .saturating_add(hash_capacity_charge::<(Fingerprint, Vec<Slot>)>(capacity))
            .saturating_add(hash_capacity_charge::<usize>(capacity))
            .saturating_add(hash_capacity_charge::<(Fingerprint, (RecentKind, u8))>(
                capacity,
            ))
            .saturating_add(capacity.saturating_mul(std::mem::size_of::<Slot>()))
            .saturating_add(capacity.saturating_mul(std::mem::size_of::<(
                Fingerprint,
                RecentKind,
                u8,
            )>()))
            .saturating_add(
                entries
                    .saturating_mul(4)
                    .saturating_add(16)
                    .saturating_mul(std::mem::size_of::<[u64; 2]>()),
            )
    }

    #[cfg(test)]
    pub(in crate::explore) fn resident_key_count(&self) -> usize {
        self.shards
            .iter()
            .map(|shard| {
                let shard = shard.lock_any();
                shard
                    .primary
                    .values()
                    .chain(shard.collisions.values().flatten())
                    .filter(|slot| slot.key.is_some())
                    .count()
            })
            .sum()
    }
}
