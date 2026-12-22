use super::intern::count_intern;
use super::*;
use crate::spec_trace::spec_expand_step;

const SLOTS: usize = 1 << 12;

struct Front {
    arena: u64,
    epoch: u64,
    slots: Box<[*const ()]>,
    tags: Box<[u16]>,
}

thread_local! {
    static FRONT: std::cell::RefCell<Option<Front>> = const { std::cell::RefCell::new(None) };
}

pub(in crate::explore) fn parked_front_bytes() -> usize {
    FRONT.with_borrow(|front| {
        front.as_ref().map_or(0, |front| {
            std::mem::size_of_val(&*front.slots).saturating_add(std::mem::size_of_val(&*front.tags))
        })
    })
}

impl ValueArena {
    pub(in crate::explore) fn set_intern_front_enabled(&mut self, enabled: bool) {
        self.storage_mut().intern_front_enabled = enabled;
    }
}

impl ArenaStorage {
    pub fn values_from_slice<'a>(&'a self, values: &[Value<'a>]) -> ArenaSlice<'a, Value<'a>> {
        if !values.iter().all(|value| self.owns(value)) {
            return self.values(values.to_vec());
        }
        if !self.intern_front_enabled {
            return self.intern(values, Kind::Values);
        }
        let hash = content_hash(values, Kind::Values);
        let slot = (hash >> 32) as usize & (SLOTS - 1);
        let tag = (hash >> 48) as u16;
        let epoch = self.epoch.load(Ordering::Relaxed);
        spec_expand_step!("worker_expand_read_epoch", 0, epoch = epoch);
        let cached = FRONT.with(|front| {
            let mut front = front.borrow_mut();
            #[cfg(feature = "spec-trace")]
            let is_new = front.is_none();
            let front = front.get_or_insert_with(|| Front {
                arena: self.id,
                epoch,
                slots: vec![std::ptr::null(); SLOTS].into_boxed_slice(),
                tags: vec![0; SLOTS].into_boxed_slice(),
            });
            spec_expand_step!(
                "worker_expand_front",
                1,
                stale = if is_new {
                    -1i64
                } else {
                    i64::from(front.arena != self.id || front.epoch != epoch)
                },
            );
            if front.arena != self.id || front.epoch != epoch {
                front.arena = self.id;
                front.epoch = epoch;
                front.slots.fill(std::ptr::null());
                front.tags.fill(0);
            }
            if front.tags[slot] == tag {
                front.slots[slot]
            } else {
                std::ptr::null()
            }
        });
        if !cached.is_null() {
            // SAFETY: this slot was written for this arena in this epoch. A
            // collection, the only way to free an entry, starts a new epoch.
            let stored = unsafe {
                ArenaSlice::<'a, Value<'a>>::from_raw(NonNull::new_unchecked(
                    cached.cast_mut().cast(),
                ))
            };
            if stored.header().digest == hash && stored.as_slice() == values {
                count_intern(Kind::Values, true);
                #[cfg(feature = "counters")]
                crate::explore::counters::intern_sites::note(values.len(), true);
                return stored;
            }
        }
        let interned = self.intern_hashed(values, Kind::Values, hash);
        let entry = interned.0.as_ptr().cast_const().cast::<()>();
        FRONT.with(|front| {
            if let Some(front) = front.borrow_mut().as_mut() {
                front.slots[slot] = entry;
                front.tags[slot] = tag;
            }
        });
        interned
    }
}
