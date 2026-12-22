use std::sync::{Mutex, MutexGuard};

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore) use crate::panic_net::guarded;

pub(in crate::explore) trait LockAny<T: ?Sized> {
    fn lock_any(&self) -> MutexGuard<'_, T>;
}

impl<T: ?Sized> LockAny<T> for Mutex<T> {
    #[inline]
    fn lock_any(&self) -> MutexGuard<'_, T> {
        match self.lock() {
            Ok(guard) => guard,
            Err(poisoned) => {
                crate::panic_net::note_poison();
                poisoned.into_inner()
            }
        }
    }
}

pub(in crate::explore) fn test_panic_source() -> Option<usize> {
    static VALUE: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *VALUE.get_or_init(|| {
        crate::test_hook!("PANIC_AT_SOURCE")
            .ok()
            .and_then(|value| value.parse().ok())
    })
}
