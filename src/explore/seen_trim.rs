use super::*;
use std::sync::OnceLock;
use std::sync::atomic::AtomicBool;

static TRIMMED_AT_JOIN: AtomicBool = AtomicBool::new(false);

mod settings {
    use super::*;

    fn read(name: &str) -> Option<usize> {
        crate::test_hook::var(name)
            .ok()
            .and_then(|value| value.parse().ok())
    }

    pub(super) fn trim_step() -> Option<u64> {
        static VALUE: OnceLock<Option<usize>> = OnceLock::new();
        VALUE
            .get_or_init(|| read(crate::test_hook!(name "JOIN_TRIM_STEP")))
            .map(|step| step as u64)
    }

    pub(super) fn resident_move_at() -> Option<usize> {
        static VALUE: OnceLock<Option<usize>> = OnceLock::new();
        *VALUE.get_or_init(|| read(crate::test_hook!(name "RESIDENT_MOVE_AT_STATES")))
    }
}

fn trim_step_bytes(limit: u64) -> u64 {
    (limit / 16).max(4 << 20)
}

fn trim_cause(due: bool, after_move: bool, cause: &'static str) -> Option<&'static str> {
    if due {
        Some(cause)
    } else if after_move {
        Some("join-after-move")
    } else {
        None
    }
}

const FORCED_POOR_BYTES: u64 = 1 << 20;
const FORCED_POOR_LIMIT: u32 = 16;

fn forced_trim_outcome(poor: u32, released: u64) -> (u32, bool) {
    if released >= FORCED_POOR_BYTES {
        (0, false)
    } else {
        let poor = poor + 1;
        (poor, poor >= FORCED_POOR_LIMIT)
    }
}

fn trim_due(resident: u64, estimate: u64, last: u64, step: u64) -> bool {
    resident.saturating_sub(estimate) >= step && resident.saturating_sub(last) >= step
}

fn resident_move_due(bytes: u64, resident: u64, spill_at: u64, floor: u64) -> bool {
    spill_at != 0 && resident > spill_at && bytes >= floor.max(resident - spill_at)
}

const SPARE_MARGIN: u64 = 125;

fn spare_move_due(bytes: u64, resident: u64, growth: u64, limit: u64, floor: u64) -> bool {
    bytes >= floor && resident.saturating_add(growth / 100 * SPARE_MARGIN) > limit
}

const RESIDENT_MOVES: bool = cfg!(any(target_os = "linux", target_os = "macos"));

const TRIM: bool = cfg!(all(
    feature = "native",
    target_os = "linux",
    target_env = "gnu"
));

impl<'model> Search<'_, 'model> {
    pub(super) fn join_trim(&self, shared: &Shared<'model>, cause: &'static str) {
        crate::phase_span!(JOIN_TRIM);
        #[cfg(all(feature = "counters", target_os = "linux", target_env = "gnu"))]
        crate::explore::ledger::join_sample(shared.graph.states.len() as u64);
        if !TRIM || self.options.disabled_optimizations.join_trim {
            return;
        }
        let Some(limit) = self.memory_limit else {
            return;
        };
        let Some(resident) = crate::memory::read_resident_bytes() else {
            return;
        };
        let step = settings::trim_step().unwrap_or_else(|| trim_step_bytes(limit as u64));
        let estimate = estimated_graph_bytes(&shared.graph, self.seen, shared.frontier_bytes)
            .saturating_add(self.explorer.parked_worker_caches_bytes());
        let last = self.seen_disk.trimmed.load(Ordering::Relaxed);
        let due = trim_due(resident, estimate as u64, last, step);
        let after = self.seen_disk.trim_after_move.load(Ordering::Relaxed);
        if let Some(cause) = trim_cause(due, after, cause)
            && let Some(after) = return_freed_memory(cause)
        {
            TRIMMED_AT_JOIN.store(true, Ordering::Relaxed);
            self.seen_disk.trimmed.store(after, Ordering::Relaxed);
            if due {
                self.seen_disk
                    .trim_after_move
                    .store(false, Ordering::Relaxed);
            } else {
                let poor = self.seen_disk.forced_poor.load(Ordering::Relaxed);
                let (poor, stop) = forced_trim_outcome(poor, resident.saturating_sub(after));
                self.seen_disk.forced_poor.store(poor, Ordering::Relaxed);
                if stop {
                    self.seen_disk
                        .trim_after_move
                        .store(false, Ordering::Relaxed);
                    crate::observe::engine_event(
                        "trim_after_move_stop",
                        || serde_json::json!({ "poor_trims": poor, "resident": after }),
                    );
                }
            }
        }
    }

    pub(in crate::explore) fn level_end_trim(&self) {
        if !TRIM
            || self.options.disabled_optimizations.join_trim
            || !self.seen_disk.is_on()
            || self.memory_limit.is_none()
        {
            return;
        }
        if let Some(after) = return_freed_memory("level_end") {
            self.seen_disk.trimmed.store(after, Ordering::Relaxed);
        }
    }

    pub(super) fn join_resident(&self) -> Option<u64> {
        TRIMMED_AT_JOIN.store(false, Ordering::Relaxed);
        crate::memory::read_resident_bytes()
    }

    pub(super) fn spare_move(
        &self,
        resident: Option<u64>,
        growth: Option<u64>,
        bytes: usize,
        limit: usize,
    ) -> bool {
        if !RESIDENT_MOVES || self.options.disabled_optimizations.spare_move || self.stop_due() {
            return false;
        }
        let (Some(resident), Some(growth)) = (resident, growth) else {
            return false;
        };
        spare_move_due(
            bytes as u64,
            resident,
            growth,
            limit as u64,
            (1u64 << 20).max(limit as u64 / 16),
        )
    }

    pub(super) fn resident_move(
        &self,
        shared: &Shared<'model>,
        bytes: usize,
        limit: usize,
        resident: Option<u64>,
    ) -> bool {
        if !RESIDENT_MOVES || self.stop_due() {
            return false;
        }
        let spill_at = crate::memory::spill_point();
        let bytes = bytes as u64;
        let (resident, floor) = match settings::resident_move_at() {
            Some(states) if shared.graph.states.len() >= states => {
                let trimmed = TRIMMED_AT_JOIN.load(Ordering::Relaxed);
                (spill_at.saturating_add(if trimmed { 0 } else { bytes }), 0)
            }
            Some(_) => return false,
            None => match resident {
                Some(resident) => (resident, (1u64 << 20).max(limit as u64 / 16)),
                None => return false,
            },
        };
        resident_move_due(bytes, resident, spill_at, floor)
    }
}

#[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
pub(in super::super) fn return_freed_memory(cause: &'static str) -> Option<u64> {
    crate::memory::trim_watch::trim_now(cause, None)
}

#[cfg(not(all(feature = "native", target_os = "linux", target_env = "gnu")))]
pub(in super::super) fn return_freed_memory(_cause: &'static str) -> Option<u64> {
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sixteen_poor_forced_trims_in_a_row_end_the_forcing() {
        let mut poor = 0;
        for k in 1..=15 {
            let (next, stop) = forced_trim_outcome(poor, 100 << 10);
            assert_eq!((next, stop), (k, false));
            poor = next;
        }
        assert_eq!(forced_trim_outcome(poor, 0), (16, true));
        assert_eq!(forced_trim_outcome(poor, 1 << 20), (0, false));
        assert_eq!(forced_trim_outcome(0, (1 << 20) - 1), (1, false));
    }

    #[test]
    fn a_join_after_the_move_trims_until_the_rule_has_trimmed() {
        assert_eq!(trim_cause(false, false, "join"), None);
        assert_eq!(trim_cause(false, true, "join"), Some("join-after-move"));
        assert_eq!(trim_cause(true, true, "batch"), Some("batch"));
        assert_eq!(trim_cause(true, false, "join"), Some("join"));
    }

    #[test]
    fn the_trim_step_is_a_sixteenth_of_the_limit_with_a_floor() {
        assert_eq!(trim_step_bytes(256 << 20), 16 << 20);
        assert_eq!(trim_step_bytes(16 << 20), 4 << 20);
        assert_eq!(trim_step_bytes(1 << 30), 64 << 20);
        assert_eq!(trim_step_bytes(8 << 30), 512 << 20);
    }

    const MIB: u64 = 1 << 20;

    #[test]
    fn a_join_trims_only_after_a_step_of_growth() {
        let step = 64 * MIB;
        assert!(trim_due(400 * MIB, 200 * MIB, 0, step));
        assert!(
            !trim_due(400 * MIB, 350 * MIB, 0, step),
            "near the estimate"
        );
        assert!(
            !trim_due(400 * MIB, 100 * MIB, 340 * MIB, step),
            "holes after a trim"
        );
        assert!(trim_due(410 * MIB, 100 * MIB, 340 * MIB, step));
        assert!(trim_due(100 * MIB, 100 * MIB, 100 * MIB, 0));
    }

    #[test]
    fn spare_move_needs_both_a_large_table_and_projected_growth_over_the_limit() {
        let limit = 256 * MIB;
        let floor = limit / 16;
        let growth = 800_000;
        let at = limit - 1_000_000;
        assert!(!spare_move_due(floor, at, growth, limit, floor));
        assert!(!spare_move_due(floor - 1, at + 1, growth, limit, floor));
        assert!(spare_move_due(floor, at + 1, growth, limit, floor));
        assert!(!spare_move_due(floor, at + 1, 0, limit, floor));
    }

    #[test]
    fn the_move_on_resident_needs_the_table_to_hold_the_excess() {
        let (spill, floor) = (480 * MIB, 37 * MIB);
        assert!(
            !resident_move_due(100 * MIB, 470 * MIB, spill, floor),
            "under the spill point"
        );
        assert!(resident_move_due(100 * MIB, 560 * MIB, spill, floor));
        assert!(
            !resident_move_due(60 * MIB, 560 * MIB, spill, floor),
            "memory not of the table"
        );
        assert!(
            !resident_move_due(30 * MIB, 490 * MIB, spill, floor),
            "under the floor"
        );
        assert!(
            !resident_move_due(100 * MIB, 560 * MIB, 0, floor),
            "no watch"
        );
    }
}
