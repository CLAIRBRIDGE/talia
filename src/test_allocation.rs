use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static ALLOCATED: Cell<u64> = const { Cell::new(0) };
    static LIVE: Cell<i64> = const { Cell::new(0) };
    static PEAK: Cell<i64> = const { Cell::new(0) };
}

fn note(allocated: u64, change: i64) {
    let _ = ALLOCATED.try_with(|total| total.set(total.get() + allocated));
    let _ = LIVE.try_with(|live| {
        live.set(live.get() + change);
        let _ = PEAK.try_with(|peak| peak.set(peak.get().max(live.get())));
    });
}

struct Counting;

// SAFETY: each call forwards to `System` unchanged; only thread-local counters are added, and
// they do not allocate.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        note(layout.size() as u64, layout.size() as i64);
        // SAFETY: forwarded from the caller's contract.
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        note(layout.size() as u64, layout.size() as i64);
        // SAFETY: forwarded from the caller's contract.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        note(0, -(layout.size() as i64));
        // SAFETY: forwarded from the caller's contract.
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        note(size as u64, size as i64 - layout.size() as i64);
        // SAFETY: forwarded from the caller's contract.
        unsafe { System.realloc(pointer, layout, size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

#[derive(Clone, Copy, Debug)]
pub(crate) struct Usage {
    pub(crate) allocated: u64,
    pub(crate) peak: u64,
}

pub(crate) fn measure<T>(operation: impl FnOnce() -> T) -> (T, Usage) {
    let allocated = ALLOCATED.with(Cell::get);
    let live = LIVE.with(Cell::get);
    PEAK.with(|peak| peak.set(live));
    let value = operation();
    let usage = Usage {
        allocated: ALLOCATED.with(Cell::get) - allocated,
        peak: (PEAK.with(Cell::get) - live).max(0) as u64,
    };
    (value, usage)
}

thread_local! {
    static TEMPORAL_VISITS: Cell<u64> = const { Cell::new(0) };
}

pub(crate) fn note_temporal_visit() {
    let _ = TEMPORAL_VISITS.try_with(|visits| visits.set(visits.get() + 1));
}

pub(crate) fn temporal_visits() -> u64 {
    TEMPORAL_VISITS.with(Cell::get)
}
