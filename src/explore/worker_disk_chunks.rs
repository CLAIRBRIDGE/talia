use super::*;
use crate::explore::worker_panic::LockAny;
use level_file::{LevelRead, LevelReader};

const CHUNK_COST_FACTOR: usize = 3;

fn limit_spare(limit: Option<usize>) -> usize {
    limit.map_or(0, |limit| {
        limit.saturating_sub(crate::memory::eviction_share(limit as u64) as usize)
    })
}

impl<'model> Search<'_, 'model> {
    fn chunk_sizes(&self, file: &LevelFile) -> (usize, usize) {
        let limit = self.memory_limit.unwrap_or(usize::MAX / 2);
        let records = file.records().max(1) as u64;
        let record = (file.logical_bytes / records) as usize;
        let entry = std::mem::size_of::<LevelEntry<'_>>() + record + 24;
        let floor = 256 * self.options.workers.max(1);
        let (positions, budget) = level_work_sizes(limit, entry, floor, self.seen_disk.is_on());
        let spare = limit.saturating_sub(crate::memory::eviction_share(limit as u64) as usize);
        let budget = if self.seen_disk.is_on() {
            budget
        } else {
            budget.min((spare / CHUNK_COST_FACTOR).max(1))
        };
        (
            test_chunk_positions().unwrap_or(positions),
            test_chunk_budget().unwrap_or(budget),
        )
    }

    pub(super) fn expand_chunks(
        &self,
        file: &LevelFile,
        level: usize,
        expand_parallel: &mut dyn FnMut(LevelWork<'model>, usize) -> LevelWork<'model>,
    ) -> Result<Option<LevelFile>, String> {
        crate::ledger_scope!(Frontier);
        let mut reader = LevelReader::open(file)?;
        let mut writer = {
            let mut shared = self.shared.lock_any();
            let prefix = std::mem::take(&mut shared.next);
            debug_assert!(shared.next_parts.is_empty());
            let end = shared.graph.states.len();
            let writer = self.waiting_writer(&mut shared, prefix, level + 1, end)?;
            shared.frontier_bytes.total = if direct_io::wanted(self.options) {
                direct_io::WRITER_BYTES
            } else {
                0
            };
            writer
        };
        let mut chunk: Vec<LevelEntry<'model>> = Vec::new();
        let mut read = Vec::new().into_iter();
        let mut read_capacity = 0usize;
        self.seen.set_level_live_bytes(level_overlap_bytes(
            file,
            &reader,
            writer.owned_bytes(),
            &mut chunk,
            &read,
            read_capacity,
        ));
        let mut read_all = false;
        let mut pulled = 0;
        let mut level_start = None;
        let transitions_before = self.shared.lock_any().graph.transitions;
        let mut logged_seen_on_disk = None;
        let mut suffix_stop = false;
        loop {
            crate::phase_span!(CHUNK);
            let (positions, budget) = self.chunk_sizes(file);
            self.disk.budget.store(budget, Ordering::Relaxed);
            self.disk
                .start_chunk(if self.seen_disk.is_on() || self.memory_limit.is_none() {
                    0
                } else {
                    limit_spare(self.memory_limit)
                });
            let carried = chunk.len();
            while chunk.len() < positions {
                if let Some((id, encoded)) = read.next() {
                    level_start.get_or_insert(id);
                    chunk.push(LevelEntry::new((id, encoded, None)));
                    pulled += 1;
                    continue;
                }
                if read_all {
                    break;
                }
                let read_started = Instant::now();
                let block = reader.next_block(&|| self.stop_due())?;
                self.disk.times.lock_any().0 += read_started.elapsed();
                match block {
                    LevelRead::Block(states) => {
                        read_capacity = states.capacity();
                        read = states.into_iter();
                    }
                    LevelRead::End => read_all = true,
                    LevelRead::Stopped => {
                        self.stop_with_shared(&mut self.shared.lock_any());
                        break;
                    }
                }
            }
            if chunk.is_empty() || self.stopped.load(Ordering::Relaxed) {
                break;
            }
            let seen_on_disk = self.seen_disk.is_on();
            if logged_seen_on_disk != Some(seen_on_disk) {
                crate::observe::engine_event("level_work_budget", || {
                    serde_json::json!({
                        "level": level,
                        "seen_on_disk": seen_on_disk,
                        "positions": positions,
                        "bytes": budget,
                        "carried": carried,
                    })
                });
                logged_seen_on_disk = Some(seen_on_disk);
            }
            if seen_on_disk && carried > 0 {
                seen::stop_for_test('S');
                if self.stop_due() {
                    let mut shared = self.shared.lock_any();
                    self.stop_with_shared(&mut shared);
                    crate::observe::engine_event("seen_suffix_stop", || {
                        serde_json::json!({
                            "level": level, "carried": carried,
                            "states": shared.graph.states.len(),
                            "candidate_sequence": self.seen_disk.candidate_sequence(),
                            "pending_candidates": shared.candidate_guesses,
                            "pending_parts": shared.candidate_parts.len(),
                            "level_next_id": writer.next_id(),
                        })
                    });
                    suffix_stop = true;
                    break;
                }
            }
            self.disk.pending.store(0, Ordering::Relaxed);
            let count = self.options.workers.min(chunk.len());
            let base = pulled - chunk.len();
            let mut work = LevelWork::new(std::mem::take(&mut chunk));
            if seen_on_disk {
                match self.prepare_chunk_filter() {
                    Ok(filter) => work.filter = filter,
                    Err(error) => {
                        self.stop_seen(&mut self.shared.lock_any(), error);
                        break;
                    }
                }
            }
            work.base = base;
            if work.filter.is_some()
                && base == 0
                && count == 2
                && work.frontier.len() == 2
                && seen::fault_now("reverse-filter-parents")
            {
                work.reverse_parents = Some(Box::default());
            }
            if self.options.workers > 1 && count > 1 {
                work = expand_parallel(work, count);
            } else {
                self.expand_level(&work);
            }
            let taken = work.cursor.load(Ordering::Relaxed).min(work.frontier.len());
            chunk = work.frontier.split_off(taken);
            if let Some(filter) = work.filter.take() {
                self.seen_disk.return_chunk_filter(filter);
            }
            drop(work);
            if seen_on_disk
                && self.options.seen_filter_entries.is_some()
                && !self.stopped.load(Ordering::Relaxed)
                && let Err(error) = self.publish_pending_chunk(file, &mut writer, level)
            {
                self.stop_seen(&mut self.shared.lock_any(), error);
                break;
            }
            let mut shared = self.shared.lock_any();
            let writing = !self.stopped.load(Ordering::Relaxed);
            let write_started = Instant::now();
            if let Err(error) = self.merge_chunk(&mut shared, writing.then_some(&mut writer)) {
                shared.graph.error.get_or_insert(error);
                self.stopped.store(true, Ordering::Relaxed);
            }
            self.seen.set_level_live_bytes(level_overlap_bytes(
                file,
                &reader,
                writer.owned_bytes(),
                &mut chunk,
                &read,
                read_capacity,
            ));
            if let Err(error) = self.seen_join(&mut shared, level) {
                self.stop_seen(&mut shared, error);
            }
            {
                let mut times = self.disk.times.lock_any();
                times.1 += write_started.elapsed();
                times.2 += 1;
            }
            #[cfg(test)]
            frontier::assert_no_kept_entries();
            let fairness = self.fairness_roots();
            unsafe {
                search_lifecycle::collect_level_garbage_with_roots(
                    self.explorer,
                    &shared.graph,
                    &fairness,
                    &[],
                );
            }
            if self.stop_with_shared(&mut shared) || self.seen_disk.pending_stop() {
                break;
            }
        }
        let parked_level = level_overlap_bytes(file, &reader, 0, &mut chunk, &read, read_capacity);
        self.seen
            .set_level_live_bytes(parked_level.saturating_add(writer.owned_bytes()));
        self.parity_stop(level_start, transitions_before);
        self.seen_level_end(file, &mut writer, level, parked_level);
        self.seen
            .set_level_live_bytes(parked_level.saturating_add(writer.owned_bytes()));
        let unread = !chunk.is_empty() || !read_all || read.len() > 0;
        if unread && !self.stopped.load(Ordering::Relaxed) {
            self.fail(engine_error(
                self.explorer,
                format!("level {level} would end with positions not expanded"),
            ));
        }
        if self.stopped.load(Ordering::Relaxed) {
            let level_next_id = writer.next_id();
            let released = writer.abandon();
            let mut shared = self.shared.lock_any();
            shared
                .graph
                .spill
                .as_mut()
                .expect("a spill folder")
                .release(released);
            if suffix_stop {
                crate::observe::engine_event("seen_suffix_stop_end", || {
                    serde_json::json!({
                        "level": level, "states": shared.graph.states.len(),
                        "candidate_sequence": self.seen_disk.candidate_sequence(),
                        "pending_candidates": shared.candidate_guesses,
                        "pending_parts": shared.candidate_parts.len(),
                        "level_next_id": level_next_id, "abandoned": true,
                    })
                });
            }
            return Ok(None);
        }
        let mut shared = self.shared.lock_any();
        let held = shared.graph.states.len();
        let spill = shared.graph.spill.as_mut().expect("a spill folder");
        let next = writer.finish(&mut |bytes| spill.reserve(bytes, held))?;
        if seen::settings::suffix_probe() {
            crate::observe::engine_event(
                "seen_level_published",
                || serde_json::json!({ "level": level + 1, "records": next.records() }),
            );
        }
        self.seen.set_level_live_bytes(level_overlap_bytes(
            file,
            &reader,
            next.owned_bytes(),
            &mut chunk,
            &read,
            read_capacity,
        ));
        next.damage_for_test();
        Ok(Some(next))
    }
}

fn level_overlap_bytes(
    file: &LevelFile,
    reader: &LevelReader,
    writer_bytes: usize,
    chunk: &mut Vec<LevelEntry<'_>>,
    read: &std::vec::IntoIter<(usize, EncodedState)>,
    read_capacity: usize,
) -> usize {
    let chunk_payload = chunk.iter_mut().fold(0usize, |sum, entry| {
        sum.saturating_add(entry.get().1.parked_heap_bytes())
    });
    let read_payload = read.as_slice().iter().fold(0usize, |sum, (_, state)| {
        sum.saturating_add(state.parked_heap_bytes())
    });
    file.owned_bytes()
        .saturating_add(reader.owned_bytes())
        .saturating_add(writer_bytes)
        .saturating_add(std::mem::size_of_val(chunk))
        .saturating_add(std::mem::size_of_val(read))
        .saturating_add(
            chunk
                .capacity()
                .saturating_mul(std::mem::size_of::<LevelEntry<'_>>()),
        )
        .saturating_add(read_capacity.saturating_mul(std::mem::size_of::<(usize, EncodedState)>()))
        .saturating_add(chunk_payload)
        .saturating_add(read_payload)
}
