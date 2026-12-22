use super::*;
use std::sync::{Arc, Mutex};

#[derive(Clone)]
pub(crate) struct SymbolicWatch {
    limit_mb: usize,
    hard_stop_enabled: bool,
    crossed: Arc<Mutex<Option<Instant>>>,
}

impl SymbolicWatch {
    pub(crate) fn new(limit_mb: usize, hard_stop_enabled: bool) -> Self {
        let watch = Self {
            limit_mb: test_watch::limit(limit_mb),
            hard_stop_enabled,
            crossed: Arc::new(Mutex::new(None)),
        };
        watch.sample(None);
        watch
    }

    pub(crate) fn limit_mb(&self) -> usize {
        self.limit_mb
    }

    pub(crate) fn exceeded(&self) -> bool {
        self.crossed.lock().unwrap().is_some()
    }

    pub(crate) fn sample(&self, phase: Option<&str>) -> bool {
        let Some(resident) = test_watch::symbolic_resident_bytes().or_else(resident_bytes) else {
            return self.exceeded();
        };
        let limit = (self.limit_mb as u64).saturating_mul(MIB);
        if self.hard_stop_enabled {
            RESIDENT.store(resident, Ordering::Relaxed);
            note_high(resident);
        }
        let mut crossed = self.crossed.lock().unwrap();
        let already_crossed = crossed.is_some();
        if resident > limit && !already_crossed {
            *crossed = Some(Instant::now());
            crate::observe::engine_event("symbolic_memory_stop", || {
                serde_json::json!({
                    "phase": phase.unwrap_or("between commands"),
                    "resident_bytes": resident,
                    "limit_bytes": limit,
                    "hard_stop_enabled": self.hard_stop_enabled,
                })
            });
        }
        let exceeded = crossed.is_some();
        drop(crossed);
        exceeded
    }
}

use super::read_resident_bytes as resident_bytes;
