use super::super::confirm::merge::{TIER_RUNS, write_merged};
use super::super::runs::{FP_PREFIX_SAMPLES, KIND_FP, KIND_FP_ID, NO_ID, RunWriter, fixed_bytes};
use super::*;
use crate::explore::visited::{FLAT_SORT_BYTES, flat_retention_reserve};
use crate::explore::worker_panic::LockAny;
use std::cell::Cell;
use std::mem::size_of;

#[path = "seen_flat_sweep/files.rs"]
mod files;
use files::{private_path, rollback, unlink};
#[path = "seen_flat_sweep/compact.rs"]
mod compaction;
use compaction::compact;

const RUN_LIMIT: usize = 22 * (TIER_RUNS - 1);
const PLAN_FIXED_BYTES: usize = 32 << 10;

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Move,
    Retain,
    Release,
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct SweepObservation {
    pub(super) current_bytes: usize,
    pub(super) reserved_extra_bytes: usize,
    pub(super) sort_bytes: usize,
    pub(super) transport_bytes: usize,
    pub(super) retention_scratch_bytes: usize,
    pub(super) retention_old_new_bytes: usize,
    pub(super) run_metadata_bytes: usize,
    pub(super) peak_extra_bytes: usize,
}

#[cfg(test)]
thread_local! {
    static SORT_LIMIT: Cell<usize> = const { Cell::new(0) };
    static OBSERVED: Cell<SweepObservation> = Cell::new(SweepObservation::default());
}

#[cfg(test)]
pub(super) fn set_sort_limit_bytes(bytes: usize) {
    SORT_LIMIT.set(bytes);
}

#[cfg(test)]
pub(super) fn sweep_observation() -> SweepObservation {
    OBSERVED.get()
}

fn fault(name: &str) -> bool {
    fault_now(name)
}

fn sort_limit() -> usize {
    #[cfg(test)]
    if SORT_LIMIT.get() != 0 {
        return SORT_LIMIT.get().clamp(16, FLAT_SORT_BYTES);
    }
    static BYTES: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *BYTES.get_or_init(|| {
        crate::test_hook!("FLAT_SORT_BYTES")
            .ok()
            .and_then(|text| text.parse::<usize>().ok())
            .unwrap_or(FLAT_SORT_BYTES)
            .clamp(16, FLAT_SORT_BYTES)
    })
}

impl SweepObservation {
    fn measure(
        &mut self,
        sort: usize,
        transport: usize,
        metadata: usize,
        scratch: usize,
        overlap: usize,
    ) {
        self.sort_bytes = self.sort_bytes.max(sort);
        self.transport_bytes = self.transport_bytes.max(transport);
        self.run_metadata_bytes = self.run_metadata_bytes.max(metadata);
        self.retention_scratch_bytes = self.retention_scratch_bytes.max(scratch);
        self.retention_old_new_bytes = self.retention_old_new_bytes.max(overlap);
        self.peak_extra_bytes = self.peak_extra_bytes.max(
            sort.saturating_add(transport)
                .saturating_add(metadata)
                .saturating_add(scratch)
                .saturating_add(overlap),
        );
    }
}

fn list_capacity(runs: &[RunMeta], capacity: usize) -> usize {
    if runs.len() == capacity && runs.len() < RUN_LIMIT {
        (capacity * 2).clamp(4, RUN_LIMIT)
    } else {
        0
    }
}

fn write_reserve(
    files: &Files,
    kind: u8,
    counts: &[u64; PARTITIONS],
    folder_len: usize,
    sort: usize,
    direct: bool,
    retain: bool,
) -> Option<usize> {
    let mut bytes = PLAN_FIXED_BYTES;
    if retain {
        bytes = bytes.checked_add(flat_retention_reserve())?;
    }
    if files.runs.is_empty() {
        bytes = bytes.checked_add(PARTITIONS * size_of::<Vec<RunMeta>>())?;
    }
    if counts.iter().all(|&n| n == 0) {
        return Some(bytes);
    }
    let path = folder_len.checked_add(32)?;
    let index = FP_PREFIX_SAMPLES * size_of::<u64>();
    let per_run = (size_of::<(usize, RunMeta)>() + size_of::<(PathBuf, u64)>() + index)
        .checked_add(path.checked_mul(2)?)?;
    bytes = bytes.checked_add(sort)?;
    bytes = bytes.checked_add(if direct {
        direct_io::WRITER_BYTES
    } else {
        super::super::blocks::CAND_BLOCK
    })?;
    bytes = bytes
        .checked_add(8 * PAGE)?
        .checked_add(path.checked_mul(16)?)?;
    let mut compact = false;
    for (part, &n) in counts.iter().enumerate() {
        if n == 0 {
            continue;
        }
        fixed_bytes(kind, n)?;
        let growth = files.runs.get(part).map_or(4, |runs| {
            compact |= runs.len() >= RUN_LIMIT;
            list_capacity(runs, runs.capacity())
        });
        bytes = bytes
            .checked_add(per_run)?
            .checked_add(growth.checked_mul(size_of::<RunMeta>())?)?;
    }
    if compact {
        bytes = bytes
            .checked_add(index)?
            .checked_add(TIER_RUNS * (2 * PAGE + 512 * size_of::<RunEntry>()))?;
    }
    Some(bytes)
}

fn fp_meta_bytes(meta: &RunMeta) -> usize {
    meta.path.capacity() + meta.prefixes.capacity() * size_of::<u64>()
}

impl<'model> Search<'_, 'model> {
    pub(super) fn flat_sweep_extra(
        &self,
        shared: &Shared<'model>,
        files: &Files,
        counts: &[u64; PARTITIONS],
        retain: bool,
    ) -> Result<usize, SeenError> {
        write_reserve(
            files,
            if files.ids { KIND_FP_ID } else { KIND_FP },
            counts,
            shared
                .graph
                .spill
                .as_ref()
                .map_or(0, |spill| spill.path.as_os_str().len()),
            sort_limit(),
            direct_io::wanted(self.options),
            retain,
        )
        .ok_or_else(|| {
            "seen sweep temporary reservation overflow or run page count overflow".into()
        })
    }

    pub(super) fn publish_flat(
        &self,
        shared: &mut Shared<'model>,
        phase: Phase,
    ) -> Result<usize, SeenError> {
        crate::ledger_scope!(Graph);
        let counts = self.seen.flat_sweep_counts();
        let pins = counts
            .iter()
            .try_fold(0u64, |sum, &n| sum.checked_add(n))
            .ok_or("seen sweep entry count overflow")?;
        let retain = matches!(phase, Phase::Retain);
        let (current, extra) = {
            let files = self.seen_disk.files.lock_any();
            (
                self.sweep_current_bytes(shared, files.pending_memory_bytes()),
                self.flat_sweep_extra(shared, &files, &counts, retain)?,
            )
        };
        let mut observed = SweepObservation {
            current_bytes: current,
            reserved_extra_bytes: extra,
            ..SweepObservation::default()
        };
        let result = (|| {
            let _reserve = self.hold_sweep_reserve(current, extra)?;
            if self.stop_due() {
                return Err(SeenError::Stopped);
            }
            let states = shared.graph.states.len();
            if matches!(phase, Phase::Move) && pins != states as u64 {
                return Err(format!("the seen set on disk lost a state: count 5: {pins} fingerprints for {states} stored states").into());
            }
            let spill = shared.graph.spill.as_mut().expect("a spill folder");
            let (runs, indexes) = self.write_flat_runs(spill, states, counts, &mut observed)?;
            if !matches!(phase, Phase::Move) && fault("sweep-rebuild") {
                return Err("seen sweep stopped before rebuilding R (test fault)".into());
            }
            if retain {
                let cap = self.seen_disk.files.lock_any().cap;
                self.seen.flat_retain_bounded(
                    cap,
                    !self.options.disabled_optimizations.recent_cache,
                    &mut |scratch, _, overlap| observed.measure(0, 0, indexes, scratch, overlap),
                )?;
            } else {
                self.seen.release_recent();
            }
            if !matches!(phase, Phase::Move) {
                self.rebase_recent_age();
            }
            Ok(runs)
        })();
        #[cfg(test)]
        OBSERVED.set(observed);
        crate::observe::engine_event("seen_flat_sweep_memory", || {
            serde_json::json!({
                "phase": match phase { Phase::Move => "move", Phase::Retain => "retain", Phase::Release => "release" },
                "pinned": pins,
                "admitted": !matches!(result, Err(SeenError::ConfiguredMemory { .. })),
                "success": result.is_ok(),
                "current_bytes": observed.current_bytes,
                "reserved_extra_bytes": observed.reserved_extra_bytes,
                "sort_bytes": observed.sort_bytes,
                "transport_bytes": observed.transport_bytes,
                "retention_scratch_bytes": observed.retention_scratch_bytes,
                "retention_old_new_bytes": observed.retention_old_new_bytes,
                "run_metadata_bytes": observed.run_metadata_bytes,
                "peak_extra_bytes": observed.peak_extra_bytes,
            })
        });
        result
    }

    fn write_flat_runs(
        &self,
        spill: &mut NativeSpill,
        states: usize,
        mut counts: [u64; PARTITIONS],
        observed: &mut SweepObservation,
    ) -> Result<(usize, usize), SeenError> {
        let mut files = self.seen_disk.files.lock_any();
        let before = files.runs_memory_bytes();
        let mut directory_growth = 0;
        if files.runs.is_empty() {
            files
                .runs
                .try_reserve_exact(PARTITIONS)
                .map_err(|e| format!("seen run directory allocation failed: {e}"))?;
            files.runs.resize_with(PARTITIONS, Vec::new);
            directory_growth = files.runs.capacity() * size_of::<Vec<RunMeta>>();
            observed.measure(0, 0, directory_growth, 0, 0);
        }
        if counts.iter().all(|&n| n == 0) {
            self.seen.set_recent_run_bytes(files.runs_memory_bytes());
            return Ok((0, files.runs_memory_bytes().saturating_sub(before)));
        }
        let direct = direct_io::wanted(self.options);
        for (part, &count) in counts.iter().enumerate() {
            if count > 0 && files.runs[part].len() >= RUN_LIMIT {
                let compacted = compact(&mut files, spill, states, part, direct, observed, || {
                    self.stop_due()
                });
                self.seen.set_recent_run_bytes(files.runs_memory_bytes());
                compacted?;
            }
        }

        let mut dropped = counts
            .iter()
            .position(|&n| n > 0)
            .filter(|_| fault("sweep-drop"));
        let skipped = dropped;
        if let Some(part) = dropped {
            counts[part] -= 1;
        }
        let active = counts.iter().filter(|&&n| n != 0).count();
        let mut made = Vec::<(usize, RunMeta)>::new();
        let mut cleanup = Vec::<(PathBuf, u64)>::new();
        made.try_reserve_exact(active)
            .map_err(|e| format!("seen sweep run metadata allocation failed: {e}"))?;
        cleanup
            .try_reserve_exact(active)
            .map_err(|e| format!("seen sweep path list allocation failed: {e}"))?;
        let staging = made.capacity() * size_of::<(usize, RunMeta)>()
            + cleanup.capacity() * size_of::<(PathBuf, u64)>();
        let mut owned = staging + directory_growth;
        let sort = Cell::new(0);
        let mut writer: Option<(usize, RunWriter)> = None;
        let stopped = Cell::new(false);
        let (ids, kind) = (files.ids, if files.ids { KIND_FP_ID } else { KIND_FP });
        let mut push = |fp: Fingerprint, id: u32| -> Result<(), String> {
            let fp = fp_word(fp);
            let id = if ids && id == NO_ID {
                files.initial_used += 1;
                if fp < files.initial_last {
                    files.initial_out_of_order += 1;
                }
                files.initial_last = fp;
                entry_id(&files.initial, fp).ok_or_else(|| {
                    format!(
                        "the seen set on disk lost an ID at its move: count 5: the table holds \
                         the fingerprint {fp:032x} and no initial state has it"
                    )
                })?
            } else {
                id
            };
            let part = partition(fp);
            if dropped == Some(part) {
                dropped = None;
                self.note_sweep_drop(part);
                return Ok(());
            }
            if writer.as_ref().is_none_or(|(at, _)| *at != part) {
                if let Some((at, old)) = writer.take() {
                    let meta = old.finish(0)?;
                    owned += fp_meta_bytes(&meta);
                    made.push((at, meta));
                }
                if self.seen_disk.is_on() && fault("sweep-write") {
                    return Err("seen sweep publication failed (test fault)".into());
                }
                let count = counts[part];
                let bytes =
                    fixed_bytes(kind, count).ok_or("seen run exceeds its u32 page count")?;
                let (path, keep) = private_path(&mut files, spill, states, part, bytes)?;
                owned += keep.capacity();
                cleanup.push((keep, bytes));
                let new = RunWriter::create(path, kind, part as u16, count, direct)?;
                let (transport, index) = new.fp_backing_bytes();
                observed.measure(sort.get(), transport, owned + index, 0, 0);
                if fault("flat-sweep-sort") {
                    drop(new);
                    return Err("seen sweep sort stopped (test fault)".into());
                }
                writer = Some((part, new));
            }
            writer
                .as_mut()
                .unwrap()
                .1
                .push(RunEntry { fp, key: None, id })
        };
        let sweep_bytes = sort_limit();
        let written = if ids {
            self.seen.flat_sweep_ids_bounded(
                sweep_bytes,
                &mut |bytes| sort.set(bytes),
                &mut || {
                    stopped.set(self.stop_due());
                    stopped.get()
                },
                &mut push,
            )
        } else {
            self.seen.flat_sweep_bounded(
                sweep_bytes,
                &mut |bytes| sort.set(bytes),
                &mut || {
                    stopped.set(self.stop_due());
                    stopped.get()
                },
                &mut |fp| push(fp, NO_ID),
            )
        }
        .and_then(|()| {
            if let Some((at, writer)) = writer.take() {
                let meta = writer.finish(0)?;
                owned += fp_meta_bytes(&meta);
                made.push((at, meta));
            }
            if skipped.is_some() {
                return Err("the seen set on disk lost a state: count 5: a sweep omitted a pinned fingerprint".into());
            }
            Ok(())
        });
        drop(writer);
        let listed = written.and_then(|()| {
            if self.stop_due() {
                stopped.set(true);
                return Err("seen sweep stopped before listing runs".into());
            }
            let mut growth = 0;
            for (part, _) in &made {
                let runs = &mut files.runs[*part];
                let capacity = list_capacity(runs, runs.capacity());
                let more = if fault("run-list-allocation") {
                    usize::MAX
                } else {
                    capacity.saturating_sub(runs.len())
                };
                if more > 0 {
                    runs.try_reserve_exact(more)
                        .map_err(|e| format!("seen run list allocation failed: {e}"))?;
                    growth += runs.capacity() * size_of::<RunMeta>();
                    observed.measure(0, 0, owned + growth, 0, 0);
                }
            }
            Ok(())
        });
        if let Err(error) = listed {
            self.seen.set_recent_run_bytes(files.runs_memory_bytes());
            let (message, left) = rollback(spill, &cleanup, error);
            return if stopped.get() && left == 0 {
                Err(SeenError::Stopped)
            } else {
                Err(message.into())
            };
        }
        observed.measure(0, 0, owned, 0, 0);
        let runs = made.len();
        for (part, meta) in made {
            if fault("run-damage") {
                damage_file(&meta.path, PAGE as u64 + 40);
            }
            if fault("run-cut") {
                let _ = OpenOptions::new()
                    .write(true)
                    .open(&meta.path)
                    .and_then(|file| file.set_len(meta.bytes - 2 * PAGE as u64));
            }
            files.runs[part].push(meta);
        }
        self.seen.set_recent_run_bytes(files.runs_memory_bytes());
        Ok((runs, files.runs_memory_bytes().saturating_sub(before)))
    }
}
