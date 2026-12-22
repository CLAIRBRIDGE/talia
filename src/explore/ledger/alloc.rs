use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicI64, AtomicU64, AtomicUsize, Ordering::Relaxed};

mod registry;
mod sites;
mod tag;

pub use registry::{FRAMES, block_snapshot, block_snapshot_with_frames};
pub use sites::{SMALL_EVERY, freed_sites, small_sites};
pub use tag::{NAMES, Scope, TAGS, Tag};

use registry::{reg_insert, reg_remove};
use sites::small_sample;
use tag::{ROLE, current};

#[allow(clippy::declare_interior_mutable_const)]
const ZERO: AtomicI64 = AtomicI64::new(0);
static LIVE: [AtomicI64; TAGS] = [ZERO; TAGS];
static PEAK: [AtomicI64; TAGS] = [ZERO; TAGS];
static BLOCKS: [AtomicI64; TAGS] = [ZERO; TAGS];
static TOTAL: AtomicI64 = AtomicI64::new(0);
static TOTAL_PEAK: AtomicI64 = AtomicI64::new(0);
static HEADER_BYTES: AtomicI64 = AtomicI64::new(0);
static HEADER_BLOCKS: AtomicI64 = AtomicI64::new(0);
static ALLOCS: AtomicU64 = AtomicU64::new(0);
static FREES: AtomicU64 = AtomicU64::new(0);
static REALLOCS: AtomicU64 = AtomicU64::new(0);
static REG_OVERFLOW: AtomicU64 = AtomicU64::new(0);
static REG_MISS: AtomicU64 = AtomicU64::new(0);
static RETAGGED: AtomicU64 = AtomicU64::new(0);
#[allow(clippy::declare_interior_mutable_const)]
const ZERO_U: AtomicU64 = AtomicU64::new(0);
static FREED_BYTES: [AtomicU64; TAGS] = [ZERO_U; TAGS];
static FREED_BLOCKS: [AtomicU64; TAGS] = [ZERO_U; TAGS];
static FREED_LARGE: [AtomicU64; TAGS] = [ZERO_U; TAGS];

pub const REG_MIN: usize = 32 * 1024;

const SLAB_BITS: u32 = 16;
static SLABS: [AtomicUsize; 1 << SLAB_BITS] = [const { AtomicUsize::new(0) }; 1 << SLAB_BITS];

pub fn slab_mapped(base: usize) {
    let key = base / super::super::row_slab::SLAB_BYTES + 1;
    let mut at = key.wrapping_mul(0x9E37_79B9) >> 3 & ((1 << SLAB_BITS) - 1);
    for _ in 0..(1 << SLAB_BITS) {
        if SLABS[at].compare_exchange(0, key, Relaxed, Relaxed).is_ok() {
            return;
        }
        at = (at + 1) & ((1 << SLAB_BITS) - 1);
    }
}

pub fn slab_unmapped(base: usize) {
    let key = base / super::super::row_slab::SLAB_BYTES + 1;
    let mut at = key.wrapping_mul(0x9E37_79B9) >> 3 & ((1 << SLAB_BITS) - 1);
    for _ in 0..(1 << SLAB_BITS) {
        let found = SLABS[at].load(Relaxed);
        if found == key {
            SLABS[at].store(usize::MAX, Relaxed);
            return;
        }
        if found == 0 {
            return;
        }
        at = (at + 1) & ((1 << SLAB_BITS) - 1);
    }
}

pub fn slab_bases() -> Vec<usize> {
    SLABS
        .iter()
        .map(|slot| slot.load(Relaxed))
        .filter(|&key| key != 0 && key != usize::MAX)
        .map(|key| (key - 1) * super::super::row_slab::SLAB_BYTES)
        .collect()
}

#[derive(Clone, Debug, Default)]
pub struct Snapshot {
    pub live: [i64; TAGS],
    pub peak: [i64; TAGS],
    pub blocks: [i64; TAGS],
    pub total: i64,
    pub total_peak: i64,
    pub header_bytes: i64,
    pub header_blocks: i64,
    pub allocs: u64,
    pub frees: u64,
    pub reallocs: u64,
    pub registry_overflow: u64,
    pub registry_miss: u64,
    pub retagged: u64,
    pub freed_bytes: [u64; TAGS],
    pub freed_blocks: [u64; TAGS],
    pub freed_large: [u64; TAGS],
}

pub fn snapshot() -> Snapshot {
    let mut s = Snapshot::default();
    for t in 0..TAGS {
        s.live[t] = LIVE[t].load(Relaxed);
        s.peak[t] = PEAK[t].load(Relaxed);
        s.blocks[t] = BLOCKS[t].load(Relaxed);
        s.freed_bytes[t] = FREED_BYTES[t].load(Relaxed);
        s.freed_blocks[t] = FREED_BLOCKS[t].load(Relaxed);
        s.freed_large[t] = FREED_LARGE[t].load(Relaxed);
    }
    s.total = TOTAL.load(Relaxed);
    s.total_peak = TOTAL_PEAK.load(Relaxed);
    s.header_bytes = HEADER_BYTES.load(Relaxed);
    s.header_blocks = HEADER_BLOCKS.load(Relaxed);
    s.allocs = ALLOCS.load(Relaxed);
    s.frees = FREES.load(Relaxed);
    s.reallocs = REALLOCS.load(Relaxed);
    s.registry_overflow = REG_OVERFLOW.load(Relaxed);
    s.registry_miss = REG_MISS.load(Relaxed);
    s.retagged = RETAGGED.load(Relaxed);
    s
}

fn pad(layout: &Layout) -> usize {
    layout.align().max(16)
}

fn overhead(pad: usize) -> i64 {
    if pad <= 64 { pad as i64 } else { 4096 }
}

fn add(tag: u8, size: usize, pad: usize) {
    let t = tag as usize;
    let n = size as i64;
    let live = LIVE[t].fetch_add(n, Relaxed) + n;
    PEAK[t].fetch_max(live, Relaxed);
    let total = TOTAL.fetch_add(n, Relaxed) + n;
    TOTAL_PEAK.fetch_max(total, Relaxed);
    BLOCKS[t].fetch_add(1, Relaxed);
    HEADER_BYTES.fetch_add(overhead(pad), Relaxed);
    HEADER_BLOCKS.fetch_add(1, Relaxed);
}

fn sub(tag: u8, size: usize, pad: usize) {
    let t = tag as usize;
    let n = size as i64;
    LIVE[t].fetch_sub(n, Relaxed);
    TOTAL.fetch_sub(n, Relaxed);
    BLOCKS[t].fetch_sub(1, Relaxed);
    FREED_BYTES[t].fetch_add(size as u64, Relaxed);
    FREED_BLOCKS[t].fetch_add(1, Relaxed);
    if size >= REG_MIN {
        FREED_LARGE[t].fetch_add(size as u64, Relaxed);
    }
    HEADER_BYTES.fetch_sub(overhead(pad), Relaxed);
    HEADER_BLOCKS.fetch_sub(1, Relaxed);
}

pub struct LedgerAllocator;

impl LedgerAllocator {
    /// # Safety
    /// As `GlobalAlloc::alloc` and `alloc_zeroed`.
    pub unsafe fn alloc(&self, layout: Layout, zeroed: bool) -> *mut u8 {
        let pad = pad(&layout);
        let Some(total) = layout.size().checked_add(pad) else {
            return std::ptr::null_mut();
        };
        let Ok(inner) = Layout::from_size_align(total, pad) else {
            return std::ptr::null_mut();
        };
        // SAFETY: `inner` is not zero sized.
        let base = unsafe {
            if zeroed {
                System.alloc_zeroed(inner)
            } else {
                System.alloc(inner)
            }
        };
        if base.is_null() {
            return base;
        }
        // SAFETY: `pad` bytes of the block are in front of the pointer that the caller gets.
        let ptr = unsafe { base.add(pad) };
        let tag = current();
        // SAFETY: inside the header.
        unsafe { ptr.sub(1).write(tag) };
        ALLOCS.fetch_add(1, Relaxed);
        add(tag, layout.size(), pad);
        if layout.size() >= REG_MIN {
            reg_insert(ptr as usize, layout.size(), tag);
        } else {
            small_sample(tag, layout.size());
        }
        ptr
    }

    /// # Safety
    /// As `GlobalAlloc::dealloc`.
    pub unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        let pad = pad(&layout);
        // SAFETY: the header and the pad were written by `alloc` or `realloc`.
        let (base, tag) = unsafe { (ptr.sub(pad), ptr.sub(1).read()) };
        FREES.fetch_add(1, Relaxed);
        sub(tag, layout.size(), pad);
        if layout.size() >= REG_MIN {
            reg_remove(ptr as usize);
        }
        // SAFETY: the same layout that `alloc` gave to `System`.
        unsafe {
            System.dealloc(
                base,
                Layout::from_size_align_unchecked(layout.size() + pad, pad),
            );
        }
    }

    /// # Safety
    /// As `GlobalAlloc::realloc`.
    pub unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let pad = pad(&layout);
        let Some(new_total) = new_size.checked_add(pad) else {
            return std::ptr::null_mut();
        };
        if Layout::from_size_align(new_total, pad).is_err() {
            return std::ptr::null_mut();
        }
        // SAFETY: as in `dealloc`.
        let (base, tag) = unsafe { (ptr.sub(pad), ptr.sub(1).read()) };
        // SAFETY: the old layout is the one given to `System`.
        let grown = unsafe {
            System.realloc(
                base,
                Layout::from_size_align_unchecked(layout.size() + pad, pad),
                new_total,
            )
        };
        if grown.is_null() {
            return grown;
        }
        // SAFETY: the header is copied with the block, at the same offset.
        let new_ptr = unsafe { grown.add(pad) };
        REALLOCS.fetch_add(1, Relaxed);
        let delta = new_size as i64 - layout.size() as i64;
        let scope = current();
        let tag = if scope != tag
            && scope != Tag::Other as u8
            && scope != ROLE.try_with(|r| r.get()).unwrap_or(0)
        {
            // SAFETY: the header of the new block.
            unsafe { new_ptr.sub(1).write(scope) };
            let (from, to) = (tag as usize, scope as usize);
            LIVE[from].fetch_sub(layout.size() as i64, Relaxed);
            BLOCKS[from].fetch_sub(1, Relaxed);
            let live = LIVE[to].fetch_add(layout.size() as i64, Relaxed) + layout.size() as i64;
            PEAK[to].fetch_max(live, Relaxed);
            BLOCKS[to].fetch_add(1, Relaxed);
            RETAGGED.fetch_add(1, Relaxed);
            scope
        } else {
            tag
        };
        let t = tag as usize;
        let live = LIVE[t].fetch_add(delta, Relaxed) + delta;
        PEAK[t].fetch_max(live, Relaxed);
        let total = TOTAL.fetch_add(delta, Relaxed) + delta;
        TOTAL_PEAK.fetch_max(total, Relaxed);
        if layout.size() >= REG_MIN {
            reg_remove(ptr as usize);
        } else {
            small_sample(tag, layout.size());
        }
        if new_size >= REG_MIN {
            reg_insert(new_ptr as usize, new_size, tag);
        }
        new_ptr
    }
}

// SAFETY: forwards to `System` with a header; see the methods above.
unsafe impl GlobalAlloc for LedgerAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded contract.
        unsafe { LedgerAllocator::alloc(self, layout, false) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded contract. calloc is kept: untouched pages stay not resident.
        unsafe { LedgerAllocator::alloc(self, layout, true) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: forwarded contract.
        unsafe { LedgerAllocator::dealloc(self, ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded contract.
        unsafe { LedgerAllocator::realloc(self, ptr, layout, new_size) }
    }
}
