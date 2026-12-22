use super::*;
use crate::explore::worker_panic::LockAny;

impl ArenaStorage {
    #[cfg(feature = "spec-trace")]
    pub(in crate::explore) fn current_epoch(&self) -> u64 {
        self.epoch.load(Ordering::Relaxed)
    }

    pub(in crate::explore) fn next_epoch(&self) -> u64 {
        let epoch = self.epoch.fetch_add(1, Ordering::Relaxed).wrapping_add(1);
        assert_ne!(epoch, 0, "value arena collection epoch exhausted");
        epoch
    }

    /// All workers must be idle and every surviving handle must have been marked.
    /// Public borrowed-value API calls never invoke this operation.
    pub(in crate::explore) unsafe fn sweep(&self, epoch: u64) {
        #[cfg(feature = "gc-poison")]
        self.poison.counts.0.fetch_add(1, Ordering::Relaxed);
        let mut freed = 0;
        for shard in &self.shards {
            let mut shard = shard.lock_any();
            let mut freed_slices = 0usize;
            let mut freed_collisions = 0usize;
            let mut keep = |allocation: &Allocation| {
                let live = allocation.header().mark.load(Ordering::Relaxed) == epoch;
                if !live {
                    #[cfg(feature = "gc-poison")]
                    {
                        allocation
                            .header()
                            .mark
                            .store(poison::POISON_MARK, Ordering::Relaxed);
                        self.poison.counts.1.fetch_add(1, Ordering::Relaxed);
                    }
                    let layout = allocation.layout();
                    freed += Allocation::accounted_bytes(layout);
                    freed_slices = freed_slices.saturating_add(layout.size());
                }
                live
            };
            shard.buckets.retain(|_, bucket| match bucket {
                Bucket::One(allocation) => keep(allocation),
                Bucket::Many(allocations) => {
                    allocations.retain(&mut keep);
                    if allocations.is_empty() {
                        freed_collisions =
                            freed_collisions.saturating_add(bucket.collision_bytes());
                        false
                    } else {
                        true
                    }
                }
            });
            if shard.payload_bytes != usize::MAX {
                shard.payload_bytes = shard
                    .payload_bytes
                    .checked_sub(freed_slices.saturating_add(freed_collisions))
                    .expect("arena freed more payload than it owned");
            }
            if shard.buckets.capacity() > shard.buckets.len().saturating_mul(4).max(64) {
                shard.buckets.shrink_to_fit();
                shard.bucket_capacity = shard.buckets.capacity();
            }
        }
        self.bytes.fetch_sub(freed, Ordering::Relaxed);
    }
}

impl<T> ArenaSlice<'_, T> {
    fn mark_shallow(&self, epoch: u64) -> bool {
        self.header().mark.swap(epoch, Ordering::Relaxed) != epoch
    }
}
impl<'a> ArenaSlice<'a, Value<'a>> {
    pub(in crate::explore) fn mark_values(&self, epoch: u64) {
        if self.mark_shallow(epoch) {
            for value in self.iter() {
                value.mark(epoch);
            }
        }
    }
}
impl Value<'_> {
    pub(in crate::explore) fn mark(&self, epoch: u64) {
        match self {
            Value::Record(_, v) | Value::Tuple(v) | Value::List(v) => v.mark_values(epoch),
            Value::Message(_, name, v) => {
                name.0.mark_shallow(epoch);
                v.mark_values(epoch);
            }
            Value::Set(v) => v.mark(epoch),
            Value::Map(v) => v.mark(epoch),
            Value::String(s) => {
                s.0.mark_shallow(epoch);
            }
            Value::Function(FunctionValue::Lambda(v, _)) => v.mark_values(epoch),
            Value::Int(_)
            | Value::Bool(_)
            | Value::Enum(..)
            | Value::Function(FunctionValue::Named(..)) => {}
        }
    }
}
