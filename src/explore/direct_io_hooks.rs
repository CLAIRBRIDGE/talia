use super::*;

pub(super) fn refused_for_test() -> bool {
    static REFUSE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *REFUSE.get_or_init(|| crate::test_hook!(os "REFUSE_DIRECT_IO").is_some())
}

pub(in crate::explore) fn fails_for_test() -> bool {
    static AT: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    static WRITES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let at = *AT.get_or_init(|| {
        crate::test_hook!("DIRECT_IO_FAIL_AT")
            .ok()
            .and_then(|value| value.parse().ok())
    });
    at.is_some_and(|at| WRITES.fetch_add(1, Ordering::Relaxed) + 1 == at)
}
