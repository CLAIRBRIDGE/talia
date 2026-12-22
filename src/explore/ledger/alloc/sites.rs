use super::registry::{CAPTURING, FRAMES, capture};
use super::tag::current;
use std::cell::Cell;
use std::sync::atomic::{
    AtomicU8, AtomicU64, AtomicUsize,
    Ordering::{Acquire, Relaxed},
};

const SITES: usize = 512;
struct Site {
    key: AtomicUsize,
    tag: AtomicU8,
    bytes: AtomicU64,
    blocks: AtomicU64,
    frames: [AtomicUsize; FRAMES],
}
#[allow(clippy::declare_interior_mutable_const)]
const SITE: Site = Site {
    key: AtomicUsize::new(0),
    tag: AtomicU8::new(0),
    bytes: AtomicU64::new(0),
    blocks: AtomicU64::new(0),
    frames: [const { AtomicUsize::new(0) }; FRAMES],
};
static SITE_TABLE: [Site; SITES] = [SITE; SITES];
pub const SMALL_EVERY: u64 = 32;
const SMALL_SITES: usize = 16384;
static SMALL_TABLE: [Site; SMALL_SITES] = [SITE; SMALL_SITES];
thread_local! { static SMALL_COUNT: Cell<u64> = const { Cell::new(0) }; }

pub(super) fn small_sample(tag: u8, size: usize) {
    let due = SMALL_COUNT
        .try_with(|c| {
            let n = c.get().wrapping_add(1);
            c.set(n);
            n % SMALL_EVERY == 0
        })
        .unwrap_or(false);
    if due && !CAPTURING.try_with(|c| c.get()).unwrap_or(true) {
        let frames = capture();
        record_in(&SMALL_TABLE, tag, size, frames);
    }
}

static SITES_LOST: AtomicU64 = AtomicU64::new(0);

pub(super) fn record_site(tag: u8, size: usize, frames: [usize; FRAMES]) {
    record_in(&SITE_TABLE, tag, size, frames);
}

fn record_in(table: &'static [Site], tag: u8, size: usize, frames: [usize; FRAMES]) {
    let sites = table.len();
    let key = frames.iter().fold(tag as usize + 1, |h, f| {
        (h ^ *f).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1
    });
    let mut at = key >> 3 & (sites - 1);
    for _ in 0..sites {
        let site = &table[at];
        let current = site.key.load(Relaxed);
        if current == 0 && site.key.compare_exchange(0, key, Acquire, Relaxed).is_ok() {
            site.tag.store(tag, Relaxed);
            for (cell, frame) in site.frames.iter().zip(frames) {
                cell.store(frame, Relaxed);
            }
        }
        if site.key.load(Relaxed) == key {
            site.bytes.fetch_add(size as u64, Relaxed);
            site.blocks.fetch_add(1, Relaxed);
            return;
        }
        at = (at + 1) & (sites - 1);
    }
    SITES_LOST.fetch_add(1, Relaxed);
}

pub fn freed_sites() -> (Vec<(u8, u64, u64, [usize; FRAMES])>, u64) {
    (table_sites(&SITE_TABLE), SITES_LOST.load(Relaxed))
}

pub fn small_sites() -> Vec<(u8, u64, u64, [usize; FRAMES])> {
    table_sites(&SMALL_TABLE)
}

fn table_sites(table: &'static [Site]) -> Vec<(u8, u64, u64, [usize; FRAMES])> {
    let mut out = Vec::new();
    for site in table.iter() {
        if site.key.load(Relaxed) != 0 {
            let mut frames = [0usize; FRAMES];
            for (f, cell) in frames.iter_mut().zip(site.frames.iter()) {
                *f = cell.load(Relaxed);
            }
            out.push((
                site.tag.load(Relaxed),
                site.bytes.load(Relaxed),
                site.blocks.load(Relaxed),
                frames,
            ));
        }
    }
    out.sort_by_key(|s| std::cmp::Reverse(s.1));
    out
}
