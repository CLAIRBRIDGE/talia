use super::sample;
use crate::clock::Instant;
use serde_json::json;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

pub(super) static WATCH_LOW: AtomicU64 = AtomicU64::new(u64::MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::explore::ledger) enum Watch {
    Quiet,
    Sample,
    Skipped,
}

pub(in crate::explore::ledger) fn watch_decision(
    low: u64,
    resident: u64,
    step: u64,
    over_cap: bool,
    gap_ok: bool,
    max_sampled: u64,
) -> (u64, Watch) {
    if resident < low {
        return (resident, Watch::Quiet);
    }
    if resident < low.saturating_add(step) {
        return (low, Watch::Quiet);
    }
    if over_cap {
        if resident >= max_sampled.saturating_add(step) {
            return (resident, Watch::Sample);
        }
        return (resident, Watch::Skipped);
    }
    if gap_ok {
        return (resident, Watch::Sample);
    }
    (low, Watch::Quiet)
}

pub(super) static WATCH_COUNT: AtomicU64 = AtomicU64::new(0);
pub(super) static WATCH_SKIPPED: AtomicU64 = AtomicU64::new(0);
pub(super) static MAX_SAMPLED: AtomicU64 = AtomicU64::new(0);

pub fn watch_sample(resident: u64) {
    static LAST_MS: AtomicU64 = AtomicU64::new(0);
    static STARTED: OnceLock<Instant> = OnceLock::new();
    if !crate::observe::engine_counters_on() {
        return;
    }
    static LIMITS: OnceLock<(u64, u64, u64)> = OnceLock::new();
    let (step, gap, max) = *LIMITS.get_or_init(|| {
        let var = |name: &str, default: u64| {
            std::env::var(name)
                .ok()
                .and_then(|t| t.parse::<u64>().ok())
                .unwrap_or(default)
        };
        (
            var("TALIA_LEDGER_WATCH_STEP_MIB", 8) << 20,
            var("TALIA_LEDGER_WATCH_GAP_MS", 250),
            var("TALIA_LEDGER_WATCH_MAX", 400),
        )
    });
    if step == 0 {
        return;
    }
    let now = STARTED.get_or_init(Instant::now).elapsed().as_millis() as u64;
    let last = LAST_MS.load(Ordering::Relaxed);
    let (low, action) = watch_decision(
        WATCH_LOW.load(Ordering::Relaxed),
        resident,
        step,
        WATCH_COUNT.load(Ordering::Relaxed) >= max,
        last == 0 || now >= last + gap,
        MAX_SAMPLED.load(Ordering::Relaxed),
    );
    WATCH_LOW.store(low, Ordering::Relaxed);
    match action {
        Watch::Quiet => {}
        Watch::Skipped => {
            let skipped = WATCH_SKIPPED.fetch_add(1, Ordering::Relaxed) + 1;
            if skipped % 100 == 0 {
                cap_event(max, skipped);
            }
        }
        Watch::Sample => {
            LAST_MS.store(now.max(1), Ordering::Relaxed);
            let count = WATCH_COUNT.fetch_add(1, Ordering::Relaxed) + 1;
            if count == max {
                cap_event(max, WATCH_SKIPPED.load(Ordering::Relaxed));
            }
            let spill = crate::memory::spill_point();
            sample(
                if spill != 0 && resident >= spill {
                    "high_watch"
                } else {
                    "watch"
                },
                0,
            );
        }
    }
}

fn cap_event(max: u64, skipped: u64) {
    crate::observe::engine_event("ledger_watch_cap", || {
        json!({
            "cap": max,
            "samples": WATCH_COUNT.load(Ordering::Relaxed),
            "skipped": skipped,
            "note": "after the cap only a new maximum of the run is sampled",
        })
    });
}

#[cfg(test)]
pub(in crate::explore::ledger) fn raise_max_sampled_for_test(bytes: u64) {
    MAX_SAMPLED.fetch_max(bytes, Ordering::Relaxed);
}
