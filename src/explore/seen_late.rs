use super::blocks::SegmentReader;
use super::confirm::LateFile;
use super::records::{Kind, Record};
use super::*;
use crate::explore::worker_panic::LockAny;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

#[path = "seen_pending_publish.rs"]
mod pending_publish;

#[path = "seen_late_buffer.rs"]
mod buffer;
pub(super) use buffer::{LateBuffer, late_buffer};

struct Made<'a> {
    parent: usize,
    classified: successor::Classified<'a>,
    fingerprint: Fingerprint,
    checked: Result<checks::Checked, RuntimeError>,
}

pub(super) enum LateEnd {
    Finished(u64),
    Stopped,
}

fn phase_b_owned_bytes(
    streams: &Vec<SegmentReader<'_>>,
    heap: &BinaryHeap<Reverse<(u32, u32, usize)>>,
    held: &Vec<Option<Cand>>,
    batch: &Vec<Cand>,
) -> usize {
    let key = |cand: &Cand| cand.key.as_ref().map_or(0, EncodedState::parked_heap_bytes);
    std::mem::size_of_val(streams)
        .saturating_add(std::mem::size_of_val(heap))
        .saturating_add(std::mem::size_of_val(held))
        .saturating_add(std::mem::size_of_val(batch))
        .saturating_add(
            streams
                .capacity()
                .saturating_mul(std::mem::size_of::<SegmentReader<'_>>()),
        )
        .saturating_add(streams.iter().fold(0usize, |sum, stream| {
            sum.saturating_add(stream.owned_bytes())
        }))
        .saturating_add(
            heap.capacity()
                .saturating_mul(std::mem::size_of::<Reverse<(u32, u32, usize)>>()),
        )
        .saturating_add(
            held.capacity()
                .saturating_mul(std::mem::size_of::<Option<Cand>>()),
        )
        .saturating_add(
            held.iter()
                .flatten()
                .fold(0usize, |sum, cand| sum.saturating_add(key(cand))),
        )
        .saturating_add(batch.capacity().saturating_mul(std::mem::size_of::<Cand>()))
        .saturating_add(
            batch
                .iter()
                .fold(0usize, |sum, cand| sum.saturating_add(key(cand))),
        )
}

fn batch_size() -> usize {
    static SIZE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *SIZE.get_or_init(|| {
        crate::test_hook!("LEVEL_CHUNK")
            .ok()
            .and_then(|value| value.parse().ok())
            .filter(|&size| size > 0)
            .unwrap_or(1 << 14)
    })
}

impl<'model> Search<'_, 'model> {
    pub(super) fn phase_b(
        &self,
        file: &level_file::LevelFile,
        writer: &mut level_file::LevelWriter,
        late: &LateFile,
        parked_level: usize,
    ) -> Result<LateEnd, SeenError> {
        let phase_charge = self.seen.phase_b_live_charge();
        let input = File::open(&late.path).map_err(|error| {
            format!("cannot open the seen file {}: {error}", late.path.display())
        })?;
        let mut streams: Vec<SegmentReader> = late
            .segments
            .iter()
            .map(|segment| SegmentReader::new(&input, &late.path, self.seen.is_exact(), *segment))
            .collect();
        let mut heap = BinaryHeap::new();
        let mut held: Vec<Option<Cand>> = vec![None; streams.len()];
        for (stream, reader) in streams.iter_mut().enumerate() {
            if let Some(entry) = reader.next()? {
                heap.push(Reverse((entry.position, entry.t, stream)));
                held[stream] = Some(entry);
            }
        }
        let (mut read, mut stored) = (0u64, 0u64);
        let mut batch: Vec<Cand> = Vec::new();
        loop {
            batch.clear();
            let mut bytes = 0;
            while batch.len() < batch_size()
                && bytes < late_buffer()
                && let Some(Reverse((_, _, stream))) = heap.pop()
            {
                let entry = held[stream].take().expect("a held entry");
                bytes += LateBuffer::held(&entry);
                batch.push(entry);
                if let Some(entry) = streams[stream].next()? {
                    heap.push(Reverse((entry.position, entry.t, stream)));
                    held[stream] = Some(entry);
                }
            }
            if batch.is_empty() {
                break;
            }
            read += batch.len() as u64;
            stop_for_test('L');
            if self.stop_due() {
                return Ok(LateEnd::Stopped);
            }
            let live = phase_b_owned_bytes(&streams, &heap, &held, &batch);
            phase_charge.set(live);
            let made = self.make_late(file, &batch)?;
            let LateEnd::Finished(published) =
                self.publish_late(writer, &batch, made, parked_level)?
            else {
                return Ok(LateEnd::Stopped);
            };
            stored += published;
            self.join_trim(&self.shared.lock_any(), "batch");
        }
        if read != late.written || stored != read {
            return Err(format!(
                "the seen set on disk lost a late state: count 4: {} late entries written, {read} \
                 read, {stored} stored",
                late.written
            )
            .into());
        }
        Ok(LateEnd::Finished(stored))
    }

    fn make_late(
        &self,
        file: &level_file::LevelFile,
        batch: &[Cand],
    ) -> Result<Vec<Option<Made<'model>>>, SeenError> {
        let mut positions: Vec<u64> = batch.iter().map(|cand| u64::from(cand.position)).collect();
        positions.dedup();
        if fault_now("level-block") {
            damage_file(file.path(), 40);
        }
        let parents = file.read_positions(&positions)?;
        let parent_of = |position: u32| {
            let at = parents.partition_point(|(at, _, _)| *at < u64::from(position));
            parents
                .get(at)
                .filter(|(at, _, _)| *at == u64::from(position))
                .ok_or_else(|| {
                    format!(
                        "the level file {} gave no parent at position {position}",
                        file.path().display()
                    )
                })
        };
        let mut groups: Vec<std::ops::Range<usize>> = Vec::new();
        for (index, cand) in batch.iter().enumerate() {
            match groups.last_mut() {
                Some(group) if batch[group.start].position == cand.position => group.end += 1,
                _ => groups.push(index..index + 1),
            }
        }
        let made = self.pass_threads(groups.len(), true, &|index| -> Result<_, SeenError> {
            let cands = &batch[groups[index].clone()];
            let (_, parent, encoded) = parent_of(cands[0].position)?;
            self.make_group(*parent, encoded, cands)
                .map_err(SeenError::from)
        });
        let mut all = Vec::with_capacity(batch.len());
        for made in made {
            all.extend(made?.into_iter().map(Some));
        }
        if all.len() != batch.len() {
            return Err(format!(
                "phase B made {} late states for a batch of {}",
                all.len(),
                batch.len()
            )
            .into());
        }
        Ok(all)
    }

    fn make_group(
        &self,
        parent_id: usize,
        encoded: &EncodedState,
        cands: &[Cand],
    ) -> Result<Vec<Made<'model>>, RuntimeError> {
        let explorer = self.explorer;
        let parent = encoded.decode_in(explorer);
        let mut transitions = Vec::new();
        explorer.successors_into(self.scenario, &parent, None, &mut transitions)?;
        let mut transitions: Vec<Option<Transition<'model>>> =
            transitions.into_iter().map(Some).collect();
        let mut environment = explorer.scenario_environment(self.scenario)?;
        let mut made = Vec::with_capacity(cands.len());
        for cand in cands {
            let changed = || {
                engine_error(
                    explorer,
                    format!(
                        "a successor changed between two expansions: item {} of the state at \
                         position {} of its level",
                        cand.t, cand.position
                    ),
                )
            };
            let t = cand.t as usize + usize::from(fault_now("late-shift"));
            let transition = transitions
                .get_mut(t)
                .and_then(Option::take)
                .ok_or_else(changed)?;
            let classified =
                successor::classify(self, &parent, transition, &mut environment, &mut Vec::new())?;
            let fingerprint = self.seen.key_fingerprint(&classified.key);
            if fp_word(fingerprint) != cand.fp
                || cand
                    .key
                    .as_ref()
                    .is_some_and(|key| key.as_bytes() != classified.key.as_bytes())
            {
                return Err(changed());
            }
            let checked = checks::successor(self, &parent, &classified.transition);
            made.push(Made {
                parent: parent_id,
                classified,
                fingerprint,
                checked,
            });
        }
        Ok(made)
    }

    fn publish_late(
        &self,
        writer: &mut level_file::LevelWriter,
        batch: &[Cand],
        made: Vec<Option<Made<'model>>>,
        parked_level: usize,
    ) -> Result<LateEnd, SeenError> {
        crate::ledger_scope!(Graph);
        let mut shared = self.shared.lock_any();
        let mut published = 0;
        for (cand, made) in batch.iter().zip(made) {
            if self.stopped.load(Ordering::Relaxed) {
                break;
            }
            let key = made.as_ref().map_or(cand.position, |made| {
                self.record_position(made.parent, cand.position as usize) as u32
            });
            if self.past_publish_place(key as usize, cand.t) {
                self.stop_at_publish_place();
                break;
            }
            let stop_key = self.publish_stop_key();
            if stop_key.is_some_and(|stop| {
                (i64::from(key), i64::from(cand.t)) > (i64::from(stop.0), stop.1)
            }) {
                self.stopped.store(true, Ordering::Relaxed);
                break;
            }
            let Some(made) = made else { break };
            let states = shared.graph.states.len();
            let max_states = self.limit.map_or(usize::MAX - 2, |limit| limit.max_states);
            if states >= max_states
                || !search_lifecycle::take_state(self.options, self.limit, states)
            {
                self.note_limit_refusal(&mut shared, key, cand.t);
                shared.graph.incomplete = true;
                self.stopped.store(true, Ordering::Relaxed);
                break;
            }
            self.store_late(&mut shared, writer, cand, made, false)?;
            published += 1;
        }
        self.next_id
            .store(shared.graph.states.len(), Ordering::Relaxed);
        self.seen
            .set_level_live_bytes(parked_level.saturating_add(writer.owned_bytes()));
        let finished = published == batch.len() && !self.stopped.load(Ordering::Relaxed);
        if finished {
            self.sweep_if_full(&mut shared)?;
        }
        let fairness = self.fairness_roots();
        unsafe {
            search_lifecycle::collect_level_garbage_with_roots(
                self.explorer,
                &shared.graph,
                &fairness,
                &[],
            );
        }
        if finished {
            Ok(LateEnd::Finished(published as u64))
        } else {
            Ok(LateEnd::Stopped)
        }
    }

    fn store_late(
        &self,
        shared: &mut Shared<'model>,
        writer: &mut level_file::LevelWriter,
        cand: &Cand,
        made: Made<'model>,
        pending_new: bool,
    ) -> Result<(), SeenError> {
        let Made {
            parent,
            classified,
            fingerprint,
            checked,
        } = made;
        let key = self.record_position(parent, cand.position as usize) as u32;
        let Shared { graph, labels, .. } = shared;
        let id = graph.states.len();
        crate::explore::id_limit::state_id(id)?;
        let label = transitions::intern_label(&classified.transition, &mut graph.labels, labels);
        let pending = PendingState {
            captured: self.edge_data().then(|| classified.encoded.clone()),
            id,
            state: if self.options.fingerprint {
                Row::Fingerprint(self.seen.longest_key.row(&classified.encoded))
            } else {
                Row::new(&classified.encoded, false)
            },
            key: self.uses_keys.then(|| classified.key.clone()),
            parent: Parent::new(parent, label),
            claim: None,
            fingerprint,
            shared: 0,
            idx: cand.t,
        };
        if classified.action_stopped {
            graph.action_stopped.insert(id);
        }
        if classified.stopped {
            graph.constraint_stopped.insert(id);
        }
        let parent_fault = settings::parent_append_fault(id, pending_new);
        if let Err(error) = self.append_state_rows(graph, pending, parent_fault) {
            if !pending_new && parent_fault.is_some() {
                self.observe_confirmation_failure(graph, id, fingerprint);
            }
            return Err(error.into());
        }
        for constraint in &classified.failed_constraints {
            *graph
                .constraint_counts
                .get_mut(constraint)
                .expect("reported constraint belongs to spec") += 1;
        }
        let spill = graph.spill.as_mut().expect("a spill folder");
        spill.reserve(9, id)?;
        self.disk.write_flags(graph, id, id + 1)?;
        let queued = !classified.stopped;
        let flags = disk::record_flags(graph, id, queued);
        let bytes = if queued {
            classified.encoded.as_bytes()
        } else {
            &[]
        };
        let spill = graph.spill.as_mut().expect("a spill folder");
        writer.push(id, flags, bytes, &mut |bytes| spill.reserve(bytes, id))?;
        if pending_new {
            self.seen.commit_pending_id(
                fingerprint,
                cand.token,
                (cand.position, cand.t),
                id as u32,
            )?;
        } else {
            self.recent_insert_id(fingerprint, &classified.key, id as u32);
        }
        self.seen_disk.note_id(
            fp_word(fingerprint),
            self.seen.is_exact().then_some(&classified.key),
            id as u32,
        );
        settings::observe_published_state(
            id,
            fingerprint,
            if pending_new { "join" } else { "confirm" },
            classified.stopped,
        );
        match checked {
            Err(error) if error.stop.is_some() => {
                error.stop.expect("stop cause").record(graph);
                self.stopped.store(true, Ordering::Relaxed);
            }
            Err(error) if self.places_errors() => self.place_error(
                shared,
                error,
                (key, cand.t + 1),
                super::super::stop_trace::ErrorKind::CheckAtPublication,
            ),
            Err(error) => {
                let text = super::super::stop_trace::on(self).then(|| error.to_string());
                let kept = graph.error.is_none();
                graph.error.get_or_insert(error);
                let set_stop = !self.stopped.swap(true, Ordering::Relaxed);
                if let Some(text) = text {
                    super::super::stop_trace::error(
                        super::super::stop_trace::ErrorKind::CheckAtPublication,
                        Some((cand.position, cand.t)),
                        kept,
                        set_stop,
                        &text,
                    );
                }
                self.note_stop_applied(shared, (key, i64::from(cand.t)));
            }
            Ok(checked) if checked.structural && checked.properties.is_empty() => {}
            Ok(checked) => {
                let record = Record::new(key, Some(cand.t), id, Kind::State(checked));
                self.defer_record(record);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "seen_late_tests.rs"]
mod tests;
