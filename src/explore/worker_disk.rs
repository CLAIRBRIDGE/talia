use super::*;
use crate::explore::storage::FixedColumn;
use crate::explore::worker_panic::LockAny;
use level_file::{ACTION_STOPPED, CONSTRAINT_STOPPED, LevelFile, LevelWriter, QUEUED};

#[path = "worker_disk_chunks.rs"]
mod chunks;

const PENDING_STATE_BYTES: usize = 96 + 56 + 24;

const MEASURE_FIRST: usize = 1000;
const MEASURE_EVERY: usize = 16_384;

#[derive(Default)]
pub(super) struct DiskLevels {
    on: AtomicBool,
    pending: AtomicUsize,
    budget: AtomicUsize,
    spare: AtomicUsize,
    chunk_resident: AtomicU64,
    counted: AtomicUsize,
    ram_states: AtomicUsize,
    merge_cost: AtomicUsize,
    ram_budget: AtomicUsize,
    ram_spare: AtomicUsize,
    ram_gate: AtomicBool,
    flags: Mutex<Option<FixedColumn<1>>>,
    times: Mutex<(Duration, Duration, usize)>,
    io_mark: AtomicU64,
    edge_push_ns: AtomicU64,
    state_hook_ns: AtomicU64,
    worker_times: times::LevelTimes,
}

#[path = "worker_times.rs"]
mod times;
pub(super) use times::{WorkerTimes, thread_cpu_ns, ticks};
#[path = "worker_level_parts.rs"]
mod parts;
pub(super) use parts::{HookTimer, LevelParts};

const DIRECT_MIN_STATES: usize = 4096;

impl DiskLevels {
    pub(super) fn worker_times(&self) -> &times::LevelTimes {
        &self.worker_times
    }

    pub(super) fn is_on(&self) -> bool {
        self.on.load(Ordering::Relaxed)
    }

    pub(super) fn flags_metadata_bytes(&self) -> usize {
        self.flags
            .lock()
            .unwrap()
            .as_ref()
            .map_or(0, FixedColumn::metadata_bytes)
    }

    pub(super) fn write_flags(
        &self,
        graph: &Graph<'_>,
        start: usize,
        end: usize,
    ) -> Result<(), String> {
        let mut flags = self.flags.lock_any();
        let Some(column) = flags.as_mut() else {
            return Ok(());
        };
        for id in start..end {
            column.push([record_flags(graph, id, false)])?;
        }
        Ok(())
    }

    #[inline]
    pub(super) fn chunk_full(&self) -> bool {
        if self.on.load(Ordering::Relaxed) {
            return self.pending.load(Ordering::Relaxed) > self.budget.load(Ordering::Relaxed);
        }
        let budget = self.ram_budget.load(Ordering::Relaxed);
        budget != 0
            && self.ram_states.load(Ordering::Relaxed) > budget
            && (!self.ram_gate.load(Ordering::Relaxed)
                || crate::memory::near_limit_with(self.ram_spare.load(Ordering::Relaxed) as u64))
    }

    #[inline]
    pub(super) fn count_bytes(&self, bytes: usize) {
        self.pending.fetch_add(bytes, Ordering::Relaxed);
    }

    #[inline]
    pub(super) fn count(&self, bytes: usize) {
        if self.on.load(Ordering::Relaxed) {
            self.pending
                .fetch_add(PENDING_STATE_BYTES + bytes, Ordering::Relaxed);
            let counted = self.counted.fetch_add(1, Ordering::Relaxed) + 1;
            if counted == MEASURE_FIRST || counted.is_multiple_of(MEASURE_EVERY) {
                self.measure_chunk();
            }
        } else {
            self.ram_states.fetch_add(1, Ordering::Relaxed);
        }
    }

    pub(super) fn predicted_merge_bytes(&self, first: usize) -> u64 {
        let cost = match self.merge_cost.load(Ordering::Relaxed) {
            0 => first,
            cost => cost,
        };
        (self.ram_states.load(Ordering::Relaxed) as u64).saturating_mul(cost as u64)
    }

    pub(super) fn note_merge(
        &self,
        merged: usize,
        before: Option<u64>,
        after: Option<u64>,
        limit: Option<usize>,
        first: usize,
    ) {
        self.ram_states.store(0, Ordering::Relaxed);
        if merged >= 1000
            && let (Some(before), Some(after)) = (before, after)
            && after > before
        {
            let cost = ((after - before) / merged as u64).clamp(16, 2048) as usize;
            self.merge_cost.store(cost, Ordering::Relaxed);
        }
        let cost = match self.merge_cost.load(Ordering::Relaxed) {
            0 => first,
            cost => cost,
        };
        let spare = limit.map_or(0, |limit| {
            limit.saturating_sub(crate::memory::eviction_share(limit as u64) as usize)
        });
        self.ram_spare.store(spare, Ordering::Relaxed);
        let budget = limit.map_or(0, |_| (spare / 2 / cost.max(1)).max(1024));
        self.ram_budget.store(budget, Ordering::Relaxed);
    }

    pub(super) fn set_ram_gate(&self, on: bool) {
        self.ram_gate.store(on, Ordering::Relaxed);
    }

    pub(super) fn start_chunk(&self, spare: usize) {
        self.spare.store(spare, Ordering::Relaxed);
        self.counted.store(0, Ordering::Relaxed);
        self.chunk_resident.store(
            crate::memory::read_resident_bytes().unwrap_or(0),
            Ordering::Relaxed,
        );
    }

    fn measure_chunk(&self) {
        let spare = self.spare.load(Ordering::Relaxed);
        let pending = self.pending.load(Ordering::Relaxed);
        if spare == 0 || pending == 0 {
            return;
        }
        let Some(resident) = crate::memory::read_resident_bytes() else {
            return;
        };
        let grown = resident.saturating_sub(self.chunk_resident.load(Ordering::Relaxed)) as u128;
        let factor_per_mille = (grown * 1000 / pending as u128).clamp(1000, 16_000) as usize;
        let budget = (spare as u128 * 1000 / factor_per_mille as u128) as usize;
        self.budget
            .fetch_min(budget.max(spare / 64), Ordering::Relaxed);
    }
}

fn test_chunk_budget() -> Option<usize> {
    static BUDGET: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *BUDGET.get_or_init(|| {
        crate::test_hook!("LEVEL_BUDGET")
            .ok()
            .and_then(|value| value.parse().ok())
    })
}

fn test_chunk_positions() -> Option<usize> {
    static POSITIONS: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *POSITIONS.get_or_init(|| {
        crate::test_hook!("LEVEL_CHUNK")
            .ok()
            .and_then(|value| value.parse().ok())
            .filter(|&positions| positions > 0)
    })
}

pub(super) fn record_flags(graph: &Graph<'_>, id: usize, queued: bool) -> u8 {
    let mut flags = if queued { QUEUED } else { 0 };
    if graph.constraint_stopped.contains(&id) {
        flags |= CONSTRAINT_STOPPED;
    }
    if graph.action_stopped.contains(&id) {
        flags |= ACTION_STOPPED;
    }
    flags
}

fn level_path(graph: &Graph<'_>, level: usize) -> PathBuf {
    let spill = graph
        .spill
        .as_ref()
        .expect("a level on disk has a spill folder");
    spill.path.join(format!("level-{level:06}.log"))
}

impl<'model> Search<'_, 'model> {
    pub(super) fn level_event(
        &self,
        shared: &Shared<'model>,
        level: usize,
        frontier: usize,
        (started, merge_started): (Option<Instant>, Option<Instant>),
        compares: (u64, u64),
        parts: LevelParts,
    ) {
        let Some(started) = started else {
            return;
        };
        let seen = self.seen;
        self.memory_events_at_level(shared);
        let disk = self.disk.on.load(Ordering::Relaxed);
        let (read, write, chunks) = std::mem::take(&mut *self.disk.times.lock_any());
        let io_now = direct_io::io_ns();
        let io = io_now - self.disk.io_mark.swap(io_now, Ordering::Relaxed);
        let edge_push_ns = self.disk.edge_push_ns.swap(0, Ordering::Relaxed);
        let state_hook_ns = self.disk.state_hook_ns.swap(0, Ordering::Relaxed);
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        super::codec_sites::log_field_sizes(shared.graph.states.len());
        crate::observe::engine_event("level", || {
            let named = parts.top + parts.expand + parts.edge_end + parts.lock;
            let mut event = serde_json::json!({
                "level": level,
                "frontier": frontier,
                "states": shared.graph.states.len(),
                "spilled": shared.graph.spill.is_some(),
                "ms": crate::observe::ms(started.elapsed()),
                "merge_ms": merge_started.map_or(0.0, |merge| crate::observe::ms(merge.elapsed())),
                "disk_compares": seen.disk_compares.load(Ordering::Relaxed) - compares.0,
                "disk_compare_ms": crate::observe::ms_of(
                    (seen.disk_compare_ns.load(Ordering::Relaxed) - compares.1) as f64 / 1e6
                ),
                "top_ms": crate::observe::ms(parts.top),
                "expand_ms": crate::observe::ms(parts.expand),
                "edge_end_ms": crate::observe::ms(parts.edge_end),
                "lock_ms": crate::observe::ms(parts.lock),
                "unnamed_ms": crate::observe::ms(started.elapsed().saturating_sub(named)),
                "state_hook_ms": crate::observe::ms_of(state_hook_ns as f64 / 1e6),
                "edge_push_cpu_ms": crate::observe::ms_of(edge_push_ns as f64 / 1e6),
            });
            self.add_worker_fields(&mut event, parts.expand);
            if let (Some(event), Some(cut)) =
                (event.as_object_mut(), shared.joined.cut.stats().as_object())
            {
                event.extend(cut.iter().map(|(key, value)| (key.clone(), value.clone())));
            }
            if disk {
                event["read_ms"] = crate::observe::ms(read).into();
                event["write_ms"] = crate::observe::ms(write).into();
                event["io_ms"] = crate::observe::ms_of(io as f64 / 1e6).into();
                event["direct"] = direct_io::wanted(self.options).into();
                event["chunks"] = chunks.into();
            }
            event
        });
    }

    pub(super) fn level_to_disk(
        &self,
        shared: &mut Shared<'model>,
        frontier: Vec<LevelEntry<'model>>,
        level: usize,
    ) -> Result<LevelFile, String> {
        crate::phase_span!(TO_DISK);
        self.keep_values.store(false, Ordering::Relaxed);
        self.disk.on.store(true, Ordering::Relaxed);
        self.disk
            .io_mark
            .store(direct_io::io_ns(), Ordering::Relaxed);
        let direct = direct_io::wanted(self.options);
        shared.frontier_bytes = memory::FrontierBytes {
            total: if direct {
                2 * direct_io::WRITER_BYTES + direct_io::READER_BYTES
            } else {
                0
            },
            shared: 0,
            ordered: None,
        };
        let graph = &mut shared.graph;
        let folder = graph.spill.as_ref().expect("a spill folder").path.clone();
        let stored = graph.states.len();
        graph
            .spill
            .as_mut()
            .expect("a spill folder")
            .reserve(9 * stored as u64, stored)?;
        graph
            .parents
            .move_to_disk(folder.join("parents.col"), direct)?;
        *self.disk.flags.lock_any() =
            Some(FixedColumn::create_for(folder.join("flags.col"), direct)?);
        self.disk.write_flags(graph, 0, stored)?;
        let writer = self.waiting_writer(shared, frontier, level, 0)?;
        let graph = &mut shared.graph;
        let held = graph.states.len();
        let spill = graph.spill.as_mut().expect("a spill folder");
        let file = writer.finish(&mut |bytes| spill.reserve(bytes, held))?;
        seen::return_freed_memory("level_move");
        Ok(file)
    }

    fn waiting_writer(
        &self,
        shared: &mut Shared<'model>,
        frontier: Vec<LevelEntry<'model>>,
        level: usize,
        end: usize,
    ) -> Result<LevelWriter, String> {
        let direct = direct_io::wanted(self.options);
        let graph = &mut shared.graph;
        let mut states: Vec<(usize, EncodedState)> = frontier
            .into_iter()
            .map(|mut entry| {
                let (id, encoded, _) =
                    std::mem::replace(entry.get(), (0, EncodedState::from_bytes(Vec::new()), None));
                (id, encoded)
            })
            .collect();
        states.sort_unstable_by_key(|(id, _)| *id);
        let first = states.first().map_or(graph.states.len(), |(id, _)| *id);
        let mut writer = LevelWriter::create(
            level_path(graph, level),
            first,
            direct && states.len() >= DIRECT_MIN_STATES,
        )?;
        writer.set_compression(!self.options.disabled_optimizations.level_block_compression);
        let held = graph.states.len();
        for (id, encoded) in states {
            for gap in writer.next_id()..id {
                let flags = record_flags(graph, gap, false);
                let spill = graph.spill.as_mut().expect("a spill folder");
                writer.push(gap, flags, &[], &mut |bytes| spill.reserve(bytes, held))?;
            }
            let flags = record_flags(graph, id, true);
            let spill = graph.spill.as_mut().expect("a spill folder");
            writer.push(id, flags, encoded.as_bytes(), &mut |bytes| {
                spill.reserve(bytes, held)
            })?;
        }
        for gap in writer.next_id()..end {
            let flags = record_flags(graph, gap, false);
            let spill = graph.spill.as_mut().expect("a spill folder");
            writer.push(gap, flags, &[], &mut |bytes| spill.reserve(bytes, held))?;
        }
        Ok(writer)
    }

    pub(super) fn expand_disk_level(
        &self,
        file: LevelFile,
        level: usize,
        expand_parallel: &mut dyn FnMut(LevelWork<'model>, usize) -> LevelWork<'model>,
    ) -> Option<LevelFile> {
        let next = self.expand_chunks(&file, level, expand_parallel);
        let released = file.remove();
        self.seen.set_level_live_bytes(match &next {
            Ok(Some(next)) => next.owned_bytes(),
            Ok(None) | Err(_) => 0,
        });
        self.level_end_trim();
        self.shared
            .lock()
            .unwrap()
            .graph
            .spill
            .as_mut()
            .expect("a spill folder")
            .release(released);
        match next {
            Ok(next) => next,
            Err(error) => {
                self.fail(engine_error(self.explorer, error));
                None
            }
        }
    }
}

fn level_work_sizes(
    limit: usize,
    entry: usize,
    floor: usize,
    seen_on_disk: bool,
) -> (usize, usize) {
    let divisor = if seen_on_disk { 32 } else { 16 };
    ((limit / divisor / entry).max(floor), limit / (divisor / 2))
}

#[cfg(test)]
#[path = "worker_disk_tests.rs"]
mod tests;
