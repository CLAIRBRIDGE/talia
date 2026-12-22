use std::alloc::{Layout, alloc_zeroed, dealloc, handle_alloc_error};

pub(super) type Slot = [u64; 2];
pub(super) const EMPTY: Slot = [0, 0];
pub(super) const MIN_SLOTS: usize = 4;
pub(super) const BUCKET_SLOTS: usize = 4;
pub(super) const DENSE_GROWTH_DIVISOR: usize = 8;

pub(super) fn seed_cap(shard: usize, dense: bool) -> usize {
    if dense {
        (16 * DENSE_GROWTH_DIVISOR + (shard & 15)) * BUCKET_SLOTS
    } else {
        MIN_SLOTS
    }
}

pub(super) fn load_limit(cap: usize, dense: bool) -> usize {
    if dense {
        cap / 8 * 7 + cap % 8 * 7 / 8
    } else {
        cap / 4 * 3
    }
}

pub(super) fn next_cap(cap: usize, seed: usize, dense: bool) -> Option<usize> {
    if dense && cap < seed {
        Some(cap.saturating_mul(4).min(seed))
    } else if dense {
        (cap / BUCKET_SLOTS)
            .div_ceil(DENSE_GROWTH_DIVISOR)
            .checked_mul(BUCKET_SLOTS)
            .and_then(|added| cap.checked_add(added))
    } else {
        cap.checked_mul(2)
    }
}

pub(super) struct Table {
    slots: *mut Slot,
    ids: *mut u32,
    pub(super) cap: usize,
    pub(super) dense: bool,
}

// SAFETY: the table owns its allocation; the shard lock orders every access.
unsafe impl Send for Table {}

impl Table {
    pub(super) const NONE: Self = Self {
        slots: std::ptr::NonNull::dangling().as_ptr(),
        ids: std::ptr::null_mut(),
        cap: 0,
        dense: false,
    };

    pub(super) fn layout(cap: usize) -> Layout {
        Layout::from_size_align(cap * std::mem::size_of::<Slot>(), 64)
            .expect("flat seen table size")
    }

    fn ids_layout(cap: usize) -> Layout {
        Layout::from_size_align(cap * std::mem::size_of::<u32>(), 64)
            .expect("flat seen id array size")
    }

    #[cfg(test)]
    pub(super) fn empty(cap: usize, dense: bool) -> Self {
        Self::empty_with_ids(cap, dense, false)
    }

    pub(super) fn empty_with_ids(cap: usize, dense: bool, ids: bool) -> Self {
        crate::ledger_scope!(Seen);
        let layout = Self::layout(cap);
        // SAFETY: the layout has a size of at least 64 bytes; all zero is `EMPTY`.
        let slots = unsafe { alloc_zeroed(layout) };
        if slots.is_null() {
            handle_alloc_error(layout);
        }
        let ids = if ids {
            let layout = Self::ids_layout(cap);
            // SAFETY: as above; an ID of zero is read only for a slot that holds a state.
            let array = unsafe { alloc_zeroed(layout) };
            if array.is_null() {
                handle_alloc_error(layout);
            }
            array.cast()
        } else {
            std::ptr::null_mut()
        };
        Self {
            slots: slots.cast(),
            ids,
            cap,
            dense,
        }
    }

    pub(super) fn has_ids(&self) -> bool {
        !self.ids.is_null()
    }

    pub(super) fn set_id(&mut self, position: usize, id: u32) {
        assert!(
            self.has_ids(),
            "a flat seen table with no ID array was asked to store an ID (a table made without `empty_with_ids`)"
        );
        assert!(position < self.cap, "an ID position past the table");
        // SAFETY: `cap` entries were allocated; `&mut self` is the one handle.
        unsafe { *self.ids.add(position) = id };
    }

    pub(super) fn id_at(&self, position: usize) -> u32 {
        assert!(
            self.has_ids(),
            "a flat seen table with no ID array was asked for an ID (a table made without `empty_with_ids`)"
        );
        assert!(position < self.cap, "an ID position past the table");
        // SAFETY: as in `set_id`.
        unsafe { *self.ids.add(position) }
    }

    pub(super) fn try_empty(cap: usize, dense: bool, ids: bool) -> Result<Self, String> {
        crate::ledger_scope!(Seen);
        let bytes = cap
            .checked_mul(std::mem::size_of::<Slot>())
            .ok_or_else(|| "seen sweep flat table size overflow".to_string())?;
        let layout = Layout::from_size_align(bytes, 64)
            .map_err(|_| "seen sweep flat table layout overflow".to_string())?;
        // SAFETY: nonzero, valid layout; the returned allocation is owned by Table.
        let slots = unsafe { alloc_zeroed(layout) };
        if slots.is_null() {
            return Err("seen sweep flat table allocation failed".into());
        }
        let ids = if ids {
            let layout = Self::ids_layout(cap);
            // SAFETY: as above; an ID of zero is read only for a slot that holds a state.
            let array = unsafe { alloc_zeroed(layout) };
            if array.is_null() {
                // SAFETY: allocated just above with this layout.
                unsafe { dealloc(slots, Self::layout(cap)) };
                return Err("seen sweep flat table ID array allocation failed".into());
            }
            array.cast()
        } else {
            std::ptr::null_mut()
        };
        Ok(Self {
            slots: slots.cast(),
            ids,
            cap,
            dense,
        })
    }

    pub(super) fn slots(&self) -> &[Slot] {
        // SAFETY: `cap` slots were allocated and written (or `cap` is 0).
        unsafe { std::slice::from_raw_parts(self.slots, self.cap) }
    }

    pub(super) fn slots_mut(&mut self) -> &mut [Slot] {
        // SAFETY: as in `slots`; `&mut self` is the one handle.
        unsafe { std::slice::from_raw_parts_mut(self.slots, self.cap) }
    }

    pub(super) fn probe(&self, slot: Slot) -> Result<usize, usize> {
        debug_assert!(slot != EMPTY && self.cap > 0);
        if self.dense {
            return self.probe_buckets(slot);
        }
        let slots = self.slots();
        let mask = self.cap - 1;
        let mut position = home(slot, self.cap);
        loop {
            let found = slots[position];
            if found == slot {
                return Ok(position);
            }
            if found == EMPTY {
                return Err(position);
            }
            position = (position + 1) & mask;
        }
    }

    pub(super) fn probe_buckets(&self, slot: Slot) -> Result<usize, usize> {
        let slots = self.slots();
        let buckets = self.cap / BUCKET_SLOTS;
        let mut position = bucket_home(slot, buckets) * BUCKET_SLOTS;
        loop {
            let bucket = slots[position..]
                .first_chunk::<BUCKET_SLOTS>()
                .expect("a whole bucket");
            for (offset, &found) in bucket.iter().enumerate() {
                if found == slot {
                    return Ok(position + offset);
                }
                if found == EMPTY {
                    return Err(position + offset);
                }
            }
            position += BUCKET_SLOTS;
            if position == self.cap {
                position = 0;
            }
        }
    }
}

impl Drop for Table {
    fn drop(&mut self) {
        if self.cap > 0 {
            // SAFETY: allocated in `empty` with this layout.
            unsafe { dealloc(self.slots.cast(), Self::layout(self.cap)) };
            if !self.ids.is_null() {
                // SAFETY: allocated in `empty_with_ids` with this layout.
                unsafe { dealloc(self.ids.cast(), Self::ids_layout(self.cap)) };
            }
        }
    }
}

pub(super) fn home(slot: Slot, cap: usize) -> usize {
    (mix_slot(slot) >> (64 - cap.trailing_zeros())) as usize
}

pub(super) fn mix_slot(slot: Slot) -> u64 {
    (slot[1] ^ slot[0].rotate_left(32)).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

pub(super) fn bucket_home(slot: Slot, buckets: usize) -> usize {
    ((u128::from(mix_slot(slot)) * buckets as u128) >> 64) as usize
}
