use super::sites::record_site;
use super::tag::current;
use super::{REG_MISS, REG_OVERFLOW};
use std::cell::Cell;
use std::sync::atomic::{
    AtomicU8, AtomicUsize,
    Ordering::{Acquire, Relaxed, Release},
};

const REG_BITS: u32 = 15;
const REG: usize = 1 << REG_BITS;
const FREE: usize = 0;
const TOMB: usize = 1;
const BUSY: usize = 2;
const PROBE: usize = 256;

pub const FRAMES: usize = 16;

struct Slot {
    ptr: AtomicUsize,
    size: AtomicUsize,
    tag: AtomicU8,
    frames: [AtomicUsize; FRAMES],
}

#[allow(clippy::declare_interior_mutable_const)]
const SLOT: Slot = Slot {
    ptr: AtomicUsize::new(0),
    size: AtomicUsize::new(0),
    tag: AtomicU8::new(0),
    frames: [const { AtomicUsize::new(0) }; FRAMES],
};

thread_local! {
    pub(super) static CAPTURING: Cell<bool> = const { Cell::new(false) };
}

#[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
pub(super) fn capture() -> [usize; FRAMES] {
    let mut out = [0usize; FRAMES];
    if CAPTURING.try_with(|c| c.replace(true)).unwrap_or(true) {
        return out;
    }
    // SAFETY: `backtrace` writes at most FRAMES pointers into the buffer.
    unsafe {
        libc::backtrace(out.as_mut_ptr().cast(), FRAMES as libc::c_int);
    }
    let _ = CAPTURING.try_with(|c| c.set(false));
    out
}

#[cfg(not(all(feature = "native", target_os = "linux", target_env = "gnu")))]
pub(super) fn capture() -> [usize; FRAMES] {
    [0; FRAMES]
}
static REGISTRY: [Slot; REG] = [SLOT; REG];

fn home(ptr: usize) -> usize {
    ((ptr >> 12) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) as usize >> (64 - REG_BITS)
}

pub(super) fn reg_insert(ptr: usize, size: usize, tag: u8) {
    let frames = capture();
    let mut at = home(ptr);
    for _ in 0..PROBE {
        let slot = &REGISTRY[at];
        let current = slot.ptr.load(Relaxed);
        if (current == FREE || current == TOMB)
            && slot
                .ptr
                .compare_exchange(current, BUSY, Acquire, Relaxed)
                .is_ok()
        {
            slot.size.store(size, Relaxed);
            slot.tag.store(tag, Relaxed);
            for (cell, frame) in slot.frames.iter().zip(frames) {
                cell.store(frame, Relaxed);
            }
            slot.ptr.store(ptr, Release);
            return;
        }
        at = (at + 1) & (REG - 1);
    }
    REG_OVERFLOW.fetch_add(1, Relaxed);
}

pub(super) fn reg_remove(ptr: usize) {
    let mut at = home(ptr);
    for _ in 0..PROBE {
        let slot = &REGISTRY[at];
        let current = slot.ptr.load(Acquire);
        if current == ptr {
            let (size, tag) = (slot.size.load(Relaxed), slot.tag.load(Relaxed));
            let mut frames = [0usize; FRAMES];
            for (f, cell) in frames.iter_mut().zip(slot.frames.iter()) {
                *f = cell.load(Relaxed);
            }
            slot.ptr.store(TOMB, Release);
            record_site(tag, size, frames);
            return;
        }
        if current == FREE {
            break;
        }
        at = (at + 1) & (REG - 1);
    }
    REG_MISS.fetch_add(1, Relaxed);
}

pub fn block_snapshot() -> Vec<(usize, usize, u8)> {
    block_snapshot_with_frames()
        .into_iter()
        .map(|(ptr, size, tag, _)| (ptr, size, tag))
        .collect()
}

pub fn block_snapshot_with_frames() -> Vec<(usize, usize, u8, [usize; FRAMES])> {
    let mut out = Vec::new();
    for slot in REGISTRY.iter() {
        let ptr = slot.ptr.load(Acquire);
        if ptr > BUSY {
            let size = slot.size.load(Relaxed);
            let tag = slot.tag.load(Relaxed);
            let mut frames = [0usize; FRAMES];
            for (frame, cell) in frames.iter_mut().zip(&slot.frames) {
                *frame = cell.load(Relaxed);
            }
            if slot.ptr.load(Acquire) == ptr {
                out.push((ptr, size, tag, frames));
            }
        }
    }
    out
}
