use super::*;
use crate::explore::worker_panic::LockAny;

impl FlatSeen {
    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.shards
            .iter()
            .map(|shard| {
                let shard = shard.0.lock_any();
                shard.len + usize::from(shard.zero)
            })
            .sum()
    }

    #[cfg(test)]
    pub(super) fn assert_counts(&self) {
        let (mut members, mut waits, mut cached, mut charge, mut slots) = (0, 0, 0, 0, 0);
        for shard in &self.shards {
            let shard = shard.0.lock_any();
            members += shard.len + usize::from(shard.zero);
            charge += recent_map_charge(shard.recent.capacity());
            slots += shard.table.cap;
            for (kind, _) in shard.recent.values() {
                let (w, c) = class(*kind);
                waits += w;
                cached += c;
            }
        }
        assert_eq!(self.members.load(Ordering::Relaxed), members, "members");
        assert_eq!(self.waits.load(Ordering::Relaxed), waits, "waits");
        assert_eq!(self.cached.load(Ordering::Relaxed), cached, "cached");
        assert_eq!(
            self.recent_charge.load(Ordering::Relaxed),
            charge,
            "recent charge"
        );
        assert_eq!(self.load().1, slots, "slots");
    }
}
