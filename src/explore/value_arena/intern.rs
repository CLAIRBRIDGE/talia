use super::*;
use crate::explore::worker_panic::LockAny;

#[inline(always)]
pub(super) fn count_intern(kind: Kind, hit: bool) {
    match (kind, hit) {
        (Kind::Values, true) => crate::count!(intern_values_hit),
        (Kind::Values, false) => crate::count!(intern_values_miss),
        (Kind::Strings, true) => crate::count!(intern_string_hit),
        (Kind::Strings, false) => crate::count!(intern_string_miss),
        (Kind::Symbols, true) => crate::count!(intern_symbols_hit),
        (Kind::Symbols, false) => crate::count!(intern_symbols_miss),
    }
}

impl ArenaStorage {
    pub(super) fn intern<T: Copy + Eq + Hash + Send + Sync>(
        &self,
        values: &[T],
        kind: Kind,
    ) -> ArenaSlice<'_, T> {
        let hash = content_hash(values, kind);
        self.intern_hashed(values, kind, hash)
    }

    pub(super) fn intern_hashed<T: Copy + Eq + Hash + Send + Sync>(
        &self,
        values: &[T],
        kind: Kind,
        hash: u64,
    ) -> ArenaSlice<'_, T> {
        let mut shard = self.shards[hash as usize % SHARDS].lock_any();
        if let Some(bucket) = shard.buckets.get(&hash) {
            for allocation in bucket.as_slice() {
                if allocation.kind != kind {
                    continue;
                }
                // SAFETY: kind uniquely identifies T; each element is immutable
                // and every reference stored inside it lives at least as long
                // as this borrow of the arena. The lock protects insertion only.
                let stored = unsafe { ArenaSlice::from_raw(allocation.pointer.cast()) };
                if stored.as_slice() == values {
                    count_intern(kind, true);
                    #[cfg(feature = "counters")]
                    if kind == Kind::Values {
                        crate::explore::counters::intern_sites::note(values.len(), true);
                    }
                    return stored;
                }
            }
        }
        count_intern(kind, false);
        #[cfg(feature = "counters")]
        if kind == Kind::Values {
            crate::explore::counters::intern_sites::note(values.len(), false);
        }
        let layout = interned_layout::<T>(values.len());
        // SAFETY: the layout holds a non-empty header, so its size is not zero.
        let raw = unsafe { std::alloc::alloc(layout) }.cast::<Interned<T>>();
        let Some(pointer) = NonNull::new(raw) else {
            std::alloc::handle_alloc_error(layout)
        };
        // SAFETY: `raw` is a fresh allocation of `layout`, which is aligned for
        // the header and T and holds the header then `values.len()` elements.
        unsafe {
            raw.write(Interned {
                length: values.len(),
                digest: hash,
                owner: self,
                mark: AtomicU64::new(0),
                items: [],
            });
            let items = (&raw mut (*raw).items).cast::<T>();
            std::ptr::copy_nonoverlapping(values.as_ptr(), items, values.len());
        }
        self.bytes
            .fetch_add(Allocation::accounted_bytes(layout), Ordering::Relaxed);
        let allocation = Allocation {
            pointer: pointer.cast(),
            kind,
        };
        debug_assert_eq!(allocation.layout(), layout);
        let collision_growth = match shard.buckets.entry(hash) {
            std::collections::hash_map::Entry::Occupied(entry) => {
                let bucket = entry.into_mut();
                let before = bucket.collision_bytes();
                bucket.push(allocation);
                bucket.collision_bytes() - before
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(Bucket::One(allocation));
                0
            }
        };
        shard.bucket_capacity = shard.bucket_capacity.max(shard.buckets.capacity());
        shard.payload_bytes = shard
            .payload_bytes
            .saturating_add(layout.size())
            .saturating_add(collision_growth);
        // SAFETY: the header and elements are written, and the arena owns them
        // for at least as long as the returned borrow of self.
        unsafe { ArenaSlice::from_raw(pointer) }
    }
}
