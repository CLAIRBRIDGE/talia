use super::*;
use std::sync::atomic::{AtomicBool, AtomicUsize};

static EXPANDED: AtomicUsize = AtomicUsize::new(0);
static PULSED: AtomicBool = AtomicBool::new(false);

fn pulse_after() -> Option<usize> {
    static AFTER: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *AFTER.get_or_init(|| {
        crate::test_hook!("RESIDENT_AT_EXPANDED")
            .ok()
            .and_then(|value| value.parse().ok())
            .filter(|&count| count > 0)
    })
}

pub(super) fn sample(spill_at: u64) -> u64 {
    let Some(after) = pulse_after() else {
        return RESIDENT.load(Ordering::Relaxed);
    };
    if spill_at != 0
        && EXPANDED.load(Ordering::Relaxed) >= after
        && !PULSED.swap(true, Ordering::Relaxed)
    {
        spill_at.saturating_add(1)
    } else {
        0
    }
}

pub(crate) fn record_ram_expansion() {
    if pulse_after().is_some() {
        EXPANDED.fetch_add(1, Ordering::Relaxed);
    }
}

pub fn test_spill_states() -> Option<usize> {
    static STATES: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *STATES.get_or_init(|| {
        crate::test_hook!("SPILL_AT_STATES")
            .ok()
            .and_then(|value| value.parse().ok())
    })
}
