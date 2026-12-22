use super::alloc::{Scope, Tag};
use crate::clock::Instant;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

mod event;
mod malloc;
mod smaps;
mod watch;

pub(super) use event::build;
#[cfg(test)]
pub(super) use malloc::free_classes3_for_test;
#[cfg(test)]
pub(super) use smaps::{Vma, dedupe_vmas, sample_valid};
pub use watch::watch_sample;
use watch::{MAX_SAMPLED, WATCH_LOW};
#[cfg(test)]
pub(super) use watch::{Watch, raise_max_sampled_for_test, watch_decision};

const PAGE: usize = 4096;

struct Settings {
    at_states: Vec<u64>,
    every_ms: u64,
    high_step: u64,
}

fn settings() -> &'static Settings {
    static SETTINGS: OnceLock<Settings> = OnceLock::new();
    SETTINGS.get_or_init(|| Settings {
        at_states: std::env::var("TALIA_LEDGER_STATES")
            .ok()
            .map(|text| {
                text.split(',')
                    .filter_map(|n| n.trim().parse().ok())
                    .collect()
            })
            .unwrap_or_default(),
        every_ms: std::env::var("TALIA_LEDGER_EVERY_MS")
            .ok()
            .and_then(|text| text.parse().ok())
            .unwrap_or(2000),
        high_step: std::env::var("TALIA_LEDGER_HIGH_STEP_MIB")
            .ok()
            .and_then(|text| text.parse::<u64>().ok())
            .unwrap_or(8)
            << 20,
    })
}

pub fn join_sample(states: u64) {
    if !crate::observe::engine_counters_on() {
        return;
    }
    static STARTED: OnceLock<Instant> = OnceLock::new();
    static LAST_MS: AtomicU64 = AtomicU64::new(0);
    static DONE: AtomicU64 = AtomicU64::new(0);
    let settings = settings();
    let now = STARTED.get_or_init(Instant::now).elapsed().as_millis() as u64;
    static HIGH: AtomicU64 = AtomicU64::new(0);
    static LAST_PROBE_MS: AtomicU64 = AtomicU64::new(0);
    if settings.high_step > 0 {
        let rss = read_statm();
        let limit = (crate::memory::spill_point() as f64 / crate::memory::eviction_ratio()) as u64;
        let near = limit > 0 && rss.saturating_mul(10) > limit.saturating_mul(9);
        let high = HIGH.load(Ordering::Relaxed);
        let new_high = rss >= high.saturating_add(settings.high_step);
        let near_due = near && now >= LAST_PROBE_MS.load(Ordering::Relaxed) + settings.every_ms;
        if new_high || near_due {
            HIGH.fetch_max(rss, Ordering::Relaxed);
            LAST_PROBE_MS.store(now, Ordering::Relaxed);
            LAST_MS.store(now, Ordering::Relaxed);
            sample("high", states);
            return;
        }
    }
    let done = DONE.load(Ordering::Relaxed);
    let wanted = settings
        .at_states
        .iter()
        .enumerate()
        .any(|(i, at)| states >= *at && done & (1 << i) == 0);
    if wanted {
        for (i, at) in settings.at_states.iter().enumerate() {
            if states >= *at {
                DONE.fetch_or(1 << i, Ordering::Relaxed);
            }
        }
        sample("join_at_states", states);
        return;
    }
    if settings.every_ms > 0 && now >= LAST_MS.load(Ordering::Relaxed) + settings.every_ms {
        LAST_MS.store(now, Ordering::Relaxed);
        sample("join", states);
    }
}

pub fn stop_sample() {
    static ONCE: AtomicBool = AtomicBool::new(false);
    if !crate::observe::engine_counters_on() || ONCE.swap(true, Ordering::Relaxed) {
        return;
    }
    sample("stop", 0);
}

pub fn sample(point: &'static str, states: u64) {
    if !crate::observe::engine_counters_on() {
        return;
    }
    static BUSY: AtomicBool = AtomicBool::new(false);
    if BUSY.swap(true, Ordering::Acquire) && point != "stop" {
        return;
    }
    struct Release;
    impl Drop for Release {
        fn drop(&mut self) {
            BUSY.store(false, Ordering::Release);
        }
    }
    let _release = Release;
    let started = Instant::now();
    let _scope = Scope::new(Tag::Sampler);
    let probe = point != "join" && point != "level" && point != "watch"
        || std::env::var("TALIA_LEDGER_PROBE").is_ok_and(|v| v == "all");
    let event = build(point, states, started, probe);
    let now_rss = read_statm();
    WATCH_LOW.store(now_rss, Ordering::Relaxed);
    MAX_SAMPLED.fetch_max(now_rss, Ordering::Relaxed);
    crate::observe::engine_event("memory_ledger", || event);
}

fn read_statm() -> u64 {
    crate::memory::read_resident_bytes().unwrap_or(0)
}
