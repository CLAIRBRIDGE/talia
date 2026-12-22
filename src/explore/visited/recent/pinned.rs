use super::*;
use crate::explore::worker_panic::LockAny;

impl Visited {
    #[cfg(test)]
    pub(in crate::explore) fn recent_pinned_id(
        &self,
        fp: Fingerprint,
        key: Option<&EncodedState>,
    ) -> Option<u32> {
        self.recent_pinned_id_bytes(fp, key.map(EncodedState::as_bytes))
    }

    pub(in crate::explore) fn recent_pinned_id_bytes(
        &self,
        fp: Fingerprint,
        key: Option<&[u8]>,
    ) -> Option<u32> {
        if let Some(flat) = &self.flat {
            return flat.pinned_id(fp);
        }
        let key = key?;
        let mut shard = self.shards[self.shard_index(fp)].lock_any();
        let held = |slot: &Slot| slot.key.as_ref().map(EncodedState::as_bytes) == Some(key);
        let slot = if shard.primary.get(&fp).is_some_and(held) {
            shard.primary.get_mut(&fp)?
        } else {
            shard
                .collisions
                .get_mut(&fp)?
                .iter_mut()
                .find(|slot| held(slot))?
        };
        match slot.recent {
            RecentKind::Pinned(id) if id != NO_ID && slot.claim.is_none() => Some(id),
            _ => None,
        }
    }
}
