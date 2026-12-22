pub(in crate::explore) fn hash_capacity_charge<T>(capacity: usize) -> usize {
    if capacity == 0 {
        return 0;
    }
    if RESIDENT_CHARGE.with(std::cell::Cell::get) {
        return hash_allocated_bytes::<T>(capacity);
    }
    let buckets = capacity.saturating_mul(2);
    buckets
        .saturating_mul(std::mem::size_of::<T>().saturating_add(1))
        .saturating_add(16)
        .saturating_add(std::mem::align_of::<T>().max(16))
}

thread_local! {
    static RESIDENT_CHARGE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(in crate::explore) fn resident_charge_on() -> bool {
    RESIDENT_CHARGE.with(std::cell::Cell::get)
}

pub(in crate::explore) fn with_resident_charge<R>(body: impl FnOnce() -> R) -> R {
    let before = RESIDENT_CHARGE.with(|flag| flag.replace(true));
    let result = body();
    RESIDENT_CHARGE.with(|flag| flag.set(before));
    result
}

pub(in crate::explore) fn hash_buckets(capacity: usize) -> usize {
    match capacity {
        0 => 0,
        1..=3 => 4,
        4..=7 => 8,
        _ => capacity / 7 * 8,
    }
}

pub(in crate::explore) fn hash_allocated_bytes<T>(capacity: usize) -> usize {
    let buckets = hash_buckets(capacity);
    if buckets == 0 {
        return 0;
    }
    buckets
        .saturating_mul(std::mem::size_of::<T>().saturating_add(1))
        .saturating_add(16)
        .saturating_add(std::mem::align_of::<T>().max(16))
}
