pub(super) const SLOTS: usize = 256;
pub(super) const NARROW_FIELD_BYTES: usize = 2048;
pub(super) const FIELD_BUDGET_BYTES: usize = 512 * 1024;
pub(super) const SLOT_BYTES: usize = 64 + 16;

static MAX_FIELD: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(usize::MAX);
static BUDGET: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(FIELD_BUDGET_BYTES);

pub(in crate::explore) fn set_field_cache(wide: bool) {
    let (cap, budget) = if wide {
        let budget = crate::test_hook!("FIELD_BUDGET")
            .ok()
            .and_then(|text| text.parse().ok())
            .unwrap_or(FIELD_BUDGET_BYTES);
        (usize::MAX, budget)
    } else {
        (NARROW_FIELD_BYTES, SLOTS * NARROW_FIELD_BYTES)
    };
    MAX_FIELD.store(cap, std::sync::atomic::Ordering::Relaxed);
    BUDGET.store(budget, std::sync::atomic::Ordering::Relaxed);
}

pub(super) fn max_field() -> usize {
    MAX_FIELD.load(std::sync::atomic::Ordering::Relaxed)
}

pub(super) fn budget() -> usize {
    BUDGET.load(std::sync::atomic::Ordering::Relaxed)
}
