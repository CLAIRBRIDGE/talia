use super::*;
use crate::explore::worker_panic::LockAny;

impl Visited {
    pub(in crate::explore) fn flat_pin_probe(&self, fp: Fingerprint) -> Option<bool> {
        let shard = self.flat.as_ref()?.shard(fp).lock_any();
        Some(matches!(
            shard.recent.get(&fp),
            Some((RecentKind::Pinned(_), _))
        ))
    }
    pub(in crate::explore) fn pending_parent(
        &self,
        fp: Fingerprint,
        ticket: u64,
    ) -> Result<(u32, u32), String> {
        self.flat
            .as_ref()
            .expect("fingerprint filter")
            .pending_parent(fp, ticket)
    }

    pub(in crate::explore) fn commit_pending(
        &self,
        fp: Fingerprint,
        ticket: u64,
        parent: (u32, u32),
    ) -> Result<(), String> {
        self.commit_pending_id(fp, ticket, parent, NO_ID)
    }

    pub(in crate::explore) fn commit_pending_id(
        &self,
        fp: Fingerprint,
        ticket: u64,
        parent: (u32, u32),
        id: u32,
    ) -> Result<(), String> {
        self.flat
            .as_ref()
            .expect("fingerprint filter")
            .commit_pending_id(fp, ticket, parent, id)
    }
}

impl FlatSeen {
    pub(super) fn pending_parent(
        &self,
        fp: Fingerprint,
        ticket: u64,
    ) -> Result<(u32, u32), String> {
        match self.shard(fp).lock_any().recent.get(&fp) {
            Some((RecentKind::PendingNew { token, position, t }, _)) if *token == ticket => {
                Ok((*position, *t))
            }
            _ => Err("no pending fingerprint for this publication ticket".into()),
        }
    }

    #[cfg(test)]
    pub(super) fn commit_pending(
        &self,
        fp: Fingerprint,
        ticket: u64,
        parent: (u32, u32),
    ) -> Result<(), String> {
        self.commit_pending_id(fp, ticket, parent, NO_ID)
    }

    pub(super) fn commit_pending_id(
        &self,
        fp: Fingerprint,
        ticket: u64,
        parent: (u32, u32),
        id: u32,
    ) -> Result<(), String> {
        let mut shard = self.shard(fp).lock_any();
        if let Some((kind, _)) = shard.recent.get_mut(&fp)
            && let RecentKind::PendingNew { token, position, t } = *kind
            && ticket == token
            && parent == (position, t)
        {
            *kind = RecentKind::Pinned(id);
            self.waits.fetch_sub(1, Ordering::Relaxed);
            return Ok(());
        }
        Err("published fingerprint does not match the winning claim".into())
    }
}

impl FlatSeen {
    pub(in crate::explore::visited) fn pinned_id(&self, fp: Fingerprint) -> Option<u32> {
        match self.shard(fp).lock_any().recent.get(&fp) {
            Some((RecentKind::Pinned(id), _)) if *id != NO_ID => Some(*id),
            _ => None,
        }
    }
}
