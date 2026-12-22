use super::runs::{PAGE, RunEntry};
use super::*;
use crate::explore::worker_panic::LockAny;
use visited::SweepShape;

#[path = "seen_flat_sweep.rs"]
pub(super) mod flat;

#[cfg(test)]
use super::runs::KIND_FP;
#[cfg(test)]
fn kind1_bytes(entries: u64) -> u64 {
    super::runs::kind1_bytes(entries).unwrap()
}

struct SweepReserve<'a>(&'a AtomicUsize);

impl Drop for SweepReserve<'_> {
    fn drop(&mut self) {
        self.0.store(0, Ordering::Release);
    }
}

fn check_sweep_reserve(
    current: usize,
    extra: usize,
    limit: Option<usize>,
) -> Result<(), SeenError> {
    if current == usize::MAX || extra == usize::MAX {
        return Err("seen sweep temporary reservation overflow".into());
    }
    let total = current
        .checked_add(extra)
        .ok_or("seen sweep temporary reservation overflow")?;
    if let Some(limit) = limit.filter(|&limit| total > limit) {
        return Err(SeenError::ConfiguredMemory {
            current,
            extra,
            limit,
        });
    }
    Ok(())
}

fn early_rule(estimate: usize, recent_bytes: usize, limit: Option<usize>, size: usize) -> bool {
    limit
        .filter(|&limit| limit != 0)
        .is_some_and(|limit| size > 0 && estimate.saturating_add(recent_bytes) > limit)
}

fn retained_bound(shape: SweepShape, cap: usize, bytes: bool) -> usize {
    let half = cap / 2;
    if !bytes {
        return half.min(shape.entries);
    }
    let per_entry = (shape.key_bytes / shape.entries.max(1)).saturating_add(16);
    (half / per_entry).saturating_add(1).min(shape.entries)
}

fn exact_sweep_extra(
    shape: SweepShape,
    folder_len: usize,
    run_growth: usize,
    retained: usize,
) -> usize {
    let fixed = std::mem::size_of::<usize>().saturating_mul(41);
    if shape.entries == 0 {
        return fixed;
    }
    let vector = shape.entries.saturating_add(16);
    let part_vectors = shape.part_entries.saturating_mul(2).saturating_add(16);
    let slabs = (shape.key_bytes / crate::explore::row_slab::SLAB_BYTES).saturating_add(1);
    let paths = PARTITIONS
        .saturating_mul(
            folder_len
                .saturating_add(std::mem::size_of::<PathBuf>())
                .saturating_add(64),
        )
        .saturating_mul(4);
    fixed
        .saturating_add(Visited::exact_rebuild_charge(shape.entries, retained))
        .saturating_add(vector.saturating_mul(std::mem::size_of::<(Fingerprint, EncodedState)>()))
        .saturating_add(part_vectors.saturating_mul(std::mem::size_of::<RunEntry>()))
        .saturating_add(
            slabs
                .saturating_mul(std::mem::size_of::<u64>())
                .saturating_mul(4),
        )
        .saturating_add(shape.part_key_bytes)
        .saturating_add(shape.longest.saturating_mul(4))
        .saturating_add(direct_io::WRITER_BYTES)
        .saturating_add(PAGE.saturating_mul(4))
        .saturating_add(paths)
        .saturating_add(run_growth)
        .saturating_add(
            PARTITIONS
                .saturating_mul(std::mem::size_of::<RunMeta>())
                .saturating_mul(4),
        )
}

impl<'model> Search<'_, 'model> {
    fn reserve_sweep_temp<'a>(
        &'a self,
        shared: &Shared<'model>,
    ) -> Result<SweepReserve<'a>, SeenError> {
        #[cfg(test)]
        if !self.seen.is_exact() {
            let files = self.seen_disk.files.lock_any();
            let counts = self.seen.flat_sweep_counts();
            let extra = self.flat_sweep_extra(
                shared,
                &files,
                &counts,
                self.seen_disk.is_on() && !self.options.disabled_optimizations.recent_cache,
            )?;
            return self.hold_sweep_reserve(
                self.sweep_current_bytes(shared, files.pending_memory_bytes()),
                extra,
            );
        }
        let shape = self.seen.recent_sweep_shape();
        let (run_growth, pending_bytes) = {
            let files = self.seen_disk.files.lock_any();
            (files.runs_growth_reserve(), files.pending_memory_bytes())
        };
        let folder_len = shared
            .graph
            .spill
            .as_ref()
            .map_or(0, |spill| spill.path.as_os_str().len());
        let cap = self.seen_disk.files.lock_any().cap;
        let retained = retained_bound(shape, cap, self.options.recent_states.is_none());
        let extra = exact_sweep_extra(shape, folder_len, run_growth, retained);
        crate::observe::engine_event("seen_sweep_reserve", || {
            serde_json::json!({
                "entries": shape.entries, "key_bytes": shape.key_bytes, "longest": shape.longest,
                "part_entries": shape.part_entries, "part_key_bytes": shape.part_key_bytes,
                "rebuild_charge": Visited::exact_rebuild_charge(shape.entries, retained),
                "retained_bound": retained, "sorted_vector": shape.entries.saturating_mul(
                    std::mem::size_of::<(Fingerprint, EncodedState)>()),
                "run_growth": run_growth, "extra": extra,
                "trigger_estimate": estimated_graph_bytes(&shared.graph, self.seen, shared.frontier_bytes),
                "recent_bytes": self.seen.recent_bytes(), "limit": self.memory_limit, "ceiling": self.sweep_ceiling,
                "current": self.sweep_current_bytes(shared, pending_bytes),
                "current_parts": self.sweep_current_parts(shared, pending_bytes).iter().map(|(name, bytes)| (name.to_string(), *bytes)).collect::<std::collections::BTreeMap<_, _>>(),
            })
        });
        self.hold_sweep_reserve(self.sweep_current_bytes(shared, pending_bytes), extra)
    }

    fn hold_sweep_reserve(
        &self,
        current: usize,
        extra: usize,
    ) -> Result<SweepReserve<'_>, SeenError> {
        if self.seen.phase_b_live_bytes() > 0 && fault_now("phase-b-reserve") {
            crate::observe::engine_event(
                "seen_phase_b_reserve_refused",
                || serde_json::json!({ "phase_b_bytes": self.seen.phase_b_live_bytes() }),
            );
            return Err("seen phase-B sweep temporary reservation refused (test fault)".into());
        }
        if self.seen_disk.is_on() && fault_now("sweep-reserve") {
            return Err("seen sweep temporary reservation refused (test fault)".into());
        }
        let limit = self.sweep_ceiling.filter(|&bytes| bytes != 0);
        check_sweep_reserve(current, extra, limit)?;
        if self
            .seen
            .recent_sweep_reservation()
            .compare_exchange(0, extra, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return Err("a seen sweep temporary reservation is already active".into());
        }
        Ok(SweepReserve(self.seen.recent_sweep_reservation()))
    }

    pub(super) fn sweep(&self, shared: &mut Shared<'model>) -> Result<usize, SeenError> {
        self.publish_sweep(shared, true)
    }

    pub(super) fn publish_sweep(
        &self,
        shared: &mut Shared<'model>,
        retain_survivors: bool,
    ) -> Result<usize, SeenError> {
        crate::phase_span!(SWEEP);
        crate::ledger_scope!(Graph);
        if !self.seen.is_exact() {
            let phase = if !self.seen_disk.is_on() {
                flat::Phase::Move
            } else if retain_survivors {
                flat::Phase::Retain
            } else {
                flat::Phase::Release
            };
            return self.publish_flat(shared, phase);
        }
        let _reserve = self.reserve_sweep_temp(shared)?;
        let made = self.sweep_exact(shared)?;
        let runs = self.list_runs(shared, made)?;
        if self.seen_disk.is_on() {
            if fault_now("sweep-rebuild") {
                return Err("seen sweep stopped before rebuilding R (test fault)".into());
            }
            if !retain_survivors {
                self.seen.release_recent();
            } else {
                let cap = self.seen_disk.files.lock_any().cap;
                self.seen.exact_retain_after_sweep(
                    cap,
                    self.options.recent_states.is_none(),
                    !self.options.disabled_optimizations.recent_cache,
                )?;
            }
            self.rebase_recent_age();
        }
        Ok(runs)
    }

    pub(super) fn list_runs(
        &self,
        shared: &mut Shared<'model>,
        made: Vec<(usize, RunMeta)>,
    ) -> Result<usize, String> {
        let mut files = self.seen_disk.files.lock_any();
        for (part, _) in &made {
            let additional = if fault_now("run-list-allocation") {
                usize::MAX
            } else {
                1
            };
            if let Err(error) = files.runs[*part].try_reserve(additional) {
                self.seen.set_recent_run_bytes(files.runs_memory_bytes());
                let mut message = format!("seen run list allocation failed: {error}");
                let spill = shared.graph.spill.as_mut().expect("a spill folder");
                for (_, meta) in made {
                    match fs::remove_file(&meta.path) {
                        Ok(()) => spill.release(meta.bytes),
                        Err(error) => message.push_str(&format!(
                            "; could not remove {}: {error}",
                            meta.path.display()
                        )),
                    }
                }
                return Err(message);
            }
        }
        let runs = made.len();
        for (part, meta) in made {
            if fault_now("run-damage") {
                damage_file(&meta.path, PAGE as u64 + 40);
            }
            if fault_now("run-cut") {
                let _ = OpenOptions::new()
                    .write(true)
                    .open(&meta.path)
                    .and_then(|file| file.set_len(meta.bytes - 2 * PAGE as u64));
            }
            files.runs[part].push(meta);
        }
        self.seen.set_recent_run_bytes(files.runs_memory_bytes());
        Ok(runs)
    }

    pub(super) fn recent_cap(&self, table: usize) -> usize {
        let cap = match self.options.recent_states {
            Some(entries) if self.seen.is_exact() => entries,
            Some(entries) => entries.min(table),
            None if self.seen.is_exact() && !self.options.disabled_optimizations.recent_budget => {
                table.min(self.memory_limit.map_or(usize::MAX, |limit| limit / 16))
            }
            None => table,
        };
        cap.max(1)
    }

    pub(super) fn recent_size(&self) -> usize {
        if !self.seen.is_exact() {
            self.seen.flat_load().0
        } else if self.options.recent_states.is_some() {
            self.seen.recent_len()
        } else {
            self.seen.recent_bytes()
        }
    }

    fn early_sweep_due(&self, shared: &Shared<'model>, size: usize) -> bool {
        if !self.options.seen_disk_possible() {
            return false;
        }
        if let Some(entries) = settings::early_entry().filter(|&entries| entries > 0) {
            let held = if self.seen.is_exact() {
                self.seen.recent_len()
            } else {
                size
            };
            return held >= entries;
        }
        if self.sweep_due_by_reserve(shared) {
            return true;
        }
        let bytes = if self.seen.is_exact() {
            self.seen.recent_bytes()
        } else {
            self.seen.flat_load().2
        };
        early_rule(
            estimated_graph_bytes(&shared.graph, self.seen, shared.frontier_bytes),
            bytes,
            self.memory_limit,
            size,
        )
    }

    fn recent_doubling_due(&self) -> bool {
        if self.seen.is_exact() {
            return false;
        }
        let (Some(_), Some((len, capacity, _, allocated))) =
            (self.memory_limit, self.seen.recent_scan())
        else {
            return false;
        };
        capacity > 0
            && len.saturating_add(capacity / 8) >= capacity
            && crate::memory::near_limit_with(allocated as u64)
    }

    pub(super) fn sweep_if_full(&self, shared: &mut Shared<'model>) -> Result<(), SeenError> {
        let (cap, headroom, early) = {
            let files = self.seen_disk.files.lock_any();
            (files.cap, files.headroom, files.early)
        };
        let size = self.recent_size();
        let doubling_due = early && self.recent_doubling_due();
        let early_due = doubling_due || (early && self.early_sweep_due(shared, size));
        if early_due {
            let mut files = self.seen_disk.files.lock_any();
            files.cap = size.max(1);
            files.headroom = (files.cap / 16).max(1);
            files.early = false;
        }
        if early_due
            || size > cap.saturating_sub(headroom)
            || (!early && self.sweep_due_by_reserve(shared))
        {
            let started = Instant::now();
            let (entries, bytes) = if self.seen.is_exact() {
                (self.seen.recent_len(), self.seen.recent_bytes())
            } else {
                let (len, _, bytes) = self.seen.flat_load();
                (len, bytes)
            };
            let slab_keys = self.seen.recent_slab_keys();
            let waits = self.seen.recent_waits();
            let runs = self.sweep(shared)?;
            let sweeps = {
                let mut files = self.seen_disk.files.lock_any();
                files.sweeps += 1;
                files.sweeps
            };
            crate::observe::engine_event("seen_sweep", || {
                serde_json::json!({
                    "runs": runs,
                    "recent_entries": entries,
                    "recent_bytes": bytes,
                    "recent_slab_keys": slab_keys,
                    "recent_waits": waits,
                    "cap": if early_due { size.max(1) } else { cap },
                    "early_entry": early_due,
                    "recent_doubling": doubling_due,
                    "sweeps": sweeps,
                    "states": shared.graph.states.len(),
                    "ms": crate::observe::ms(started.elapsed()),
                })
            });
        }
        Ok(())
    }
}

#[path = "seen_recent/trigger.rs"]
mod trigger;
#[cfg(test)]
use trigger::{reserve_due, reserve_margin};

#[cfg(test)]
#[path = "seen_recent_tests.rs"]
mod tests;
