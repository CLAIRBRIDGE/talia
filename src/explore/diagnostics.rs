use super::*;
use std::cell::RefCell;

thread_local! {
    static ENCODE_NS: RefCell<Option<Arc<AtomicU64>>> = const { RefCell::new(None) };
}

pub(super) struct Scope(Option<Arc<AtomicU64>>);

impl Scope {
    pub(super) fn enter(explorer: &Explorer<'_>) -> Self {
        Self(ENCODE_NS.with(|slot| slot.replace(explorer.diag_encode_ns.clone())))
    }
}

impl Drop for Scope {
    fn drop(&mut self) {
        ENCODE_NS.with(|slot| slot.replace(self.0.take()));
    }
}

pub(super) struct Timer {
    started: crate::clock::Instant,
    total: Arc<AtomicU64>,
}

impl Timer {
    pub(super) fn start() -> Option<Self> {
        ENCODE_NS.with(|slot| {
            slot.borrow().as_ref().map(|total| Self {
                total: Arc::clone(total),
                started: crate::clock::Instant::now(),
            })
        })
    }
}

impl Drop for Timer {
    fn drop(&mut self) {
        self.total
            .fetch_add(self.started.elapsed().as_nanos() as u64, Ordering::Relaxed);
    }
}

impl Drop for Explorer<'_> {
    fn drop(&mut self) {
        if self.diag_time_encode {
            let ns = self
                .diag_encode_ns
                .as_ref()
                .unwrap()
                .load(Ordering::Relaxed);
            crate::observe::engine_event(
                "encode",
                || serde_json::json!({ "ms": ns / 1_000_000, "ns": ns }),
            );
        }
    }
}
