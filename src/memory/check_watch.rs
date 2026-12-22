use super::*;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

pub struct CheckWatch {
    done: Arc<AtomicBool>,
    thread: Option<std::thread::JoinHandle<()>>,
}

pub fn watch_check(limit_mb: usize) -> CheckWatch {
    let start = read_resident_bytes().unwrap_or(0);
    let limit = (limit_mb as u64).saturating_mul(MIB);
    START_RESIDENT.store(start, Ordering::Relaxed);
    SPILL_AT.store(
        start.saturating_add(eviction_share(limit)),
        Ordering::Relaxed,
    );
    let done = Arc::new(AtomicBool::new(false));
    let seen = Arc::clone(&done);
    let thread = std::thread::Builder::new()
        .name("talia-check-memory-watch".into())
        .spawn(move || {
            while !seen.load(Ordering::Relaxed) {
                let Some(resident) = read_resident_bytes() else {
                    return;
                };
                RESIDENT.store(resident, Ordering::Relaxed);
                let added = resident.saturating_sub(start);
                if added > limit {
                    STOPPED_AT.store(added, Ordering::Relaxed);
                    let hint = over_limit_hint(true, false);
                    crate::trace::stop_for_memory(over_limit_message(added, limit_mb, hint));
                    return;
                }
                std::thread::sleep(WATCH_PERIOD);
            }
        })
        .ok();
    CheckWatch { done, thread }
}

impl Drop for CheckWatch {
    fn drop(&mut self) {
        self.done.store(true, Ordering::Relaxed);
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
        SPILL_AT.store(0, Ordering::Relaxed);
        STOPPED_AT.store(0, Ordering::Relaxed);
        crate::trace::clear_memory_stop();
    }
}
