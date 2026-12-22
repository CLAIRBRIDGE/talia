use super::blocks::encode_blocks;
use super::*;
use crate::explore::worker_panic::LockAny;

#[derive(Default)]
pub(in crate::explore) struct Buffers {
    parts: Vec<Vec<Cand>>,
    absent: Vec<Cand>,
    guesses: u64,
}

impl Buffers {
    pub(super) fn pending_new_count(&self) -> usize {
        self.absent.len()
    }
    pub(super) fn pending_claims(&self) -> &[Cand] {
        &self.absent
    }
    pub(in crate::explore) fn first_pending_ticket(&self) -> Option<(Fingerprint, u64)> {
        self.absent
            .first()
            .map(|c| (Fingerprint((c.fp >> 64) as u64, c.fp as u64), c.token))
    }
    pub(super) fn first_unresolved(&self) -> Option<(u32, u32)> {
        self.unresolved().map(|c| (c.position, c.t)).min()
    }

    pub(super) fn unresolved(&self) -> impl Iterator<Item = &Cand> {
        self.parts.iter().flatten()
    }

    pub(super) fn extract_prefix(
        &mut self,
        seen: &Visited,
        cutoff: Option<(u32, u32)>,
        batch: &mut Vec<Cand>,
    ) -> Result<(), String> {
        if self.guesses
            != (self.absent.len() + self.parts.iter().map(Vec::len).sum::<usize>()) as u64
        {
            return Err("pending publication lost a candidate record".into());
        }
        for cand in &mut self.absent {
            let fp = Fingerprint((cand.fp >> 64) as u64, cand.fp as u64);
            (cand.position, cand.t) = seen.pending_parent(fp, cand.token)?;
        }
        let before = batch.len();
        batch.extend(
            self.absent
                .extract_if(.., |c| cutoff.is_none_or(|at| (c.position, c.t) < at)),
        );
        self.guesses -= (batch.len() - before) as u64;
        Ok(())
    }

    pub(super) fn first_deferred_new(&self) -> Option<(u32, u32)> {
        self.absent.iter().map(|c| (c.position, c.t)).min()
    }
    pub(in crate::explore) fn push_absent(&mut self, cand: Cand) -> usize {
        crate::ledger_scope!(Candidates);
        self.guesses += 1;
        if !fault_now("drop-candidate") {
            let before = self.absent.capacity();
            self.absent.push(cand);
            return (self.absent.capacity() - before) * size_of::<Cand>();
        }
        0
    }
    pub(in crate::explore) fn push(&mut self, cand: Cand) -> usize {
        crate::ledger_scope!(Candidates);
        let mut allocated = 0;
        if self.parts.is_empty() {
            self.parts.resize_with(PARTITIONS, Vec::new);
            allocated += PARTITIONS * std::mem::size_of::<Vec<Cand>>();
        }
        self.guesses += 1;
        if fault_now("drop-candidate") {
            return allocated;
        }
        allocated += cand.key.as_ref().map_or(0, EncodedState::allocated_bytes);
        let part = &mut self.parts[partition(cand.fp)];
        let before = part.capacity();
        part.push(cand);
        allocated + (part.capacity() - before) * std::mem::size_of::<Cand>()
    }

    pub(in crate::explore) fn is_empty(&self) -> bool {
        self.guesses == 0
    }

    pub(in crate::explore) fn guesses(&self) -> u64 {
        self.guesses
    }
}

pub(super) fn cand_order(left: &Cand, right: &Cand) -> std::cmp::Ordering {
    let key = |cand: &Cand| cand.key.as_ref().map(|key| key.as_bytes().to_vec());
    left.fp
        .cmp(&right.fp)
        .then_with(|| key(left).cmp(&key(right)))
        .then_with(|| (left.position, left.t).cmp(&(right.position, right.t)))
}

pub(in crate::explore) struct LevelCands {
    pub(super) prefix_tokens: Vec<u64>,
    pub(super) inline: Vec<Option<Cand>>,
    pub(super) out: Option<Out>,
    pub(super) path: PathBuf,
    pub(super) blocks: u64,
    pub(super) bytes: u64,
    pub(super) segments: Vec<Vec<Segment>>,
    pub(super) taken: Vec<u64>,
    pub(super) written: Vec<u64>,
    pub(super) guesses: u64,
}

impl LevelCands {
    pub(super) fn owned_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            .saturating_add(self.prefix_tokens.capacity() * size_of::<u64>())
            .saturating_add(self.inline.capacity() * size_of::<Option<Cand>>())
            .saturating_add(self.path.capacity())
            .saturating_add(self.out.as_ref().map_or(0, Out::owned_bytes))
            .saturating_add(
                self.segments
                    .capacity()
                    .saturating_mul(std::mem::size_of::<Vec<Segment>>()),
            )
            .saturating_add(self.segments.iter().fold(0usize, |sum, part| {
                sum.saturating_add(
                    part.capacity()
                        .saturating_mul(std::mem::size_of::<Segment>()),
                )
            }))
            .saturating_add(
                self.taken
                    .capacity()
                    .saturating_mul(std::mem::size_of::<u64>()),
            )
            .saturating_add(
                self.written
                    .capacity()
                    .saturating_mul(std::mem::size_of::<u64>()),
            )
    }

    pub(super) fn entries(&self) -> u64 {
        self.written.iter().sum::<u64>() + self.inline.iter().flatten().count() as u64
    }
}

fn count_error(count: u32, what: &str, left: u64, right: u64) -> String {
    format!("the seen set on disk lost a candidate: count {count}: {left} {what} against {right}")
}

impl<'model> Search<'_, 'model> {
    pub(super) fn join_candidates(
        &self,
        shared: &mut Shared<'model>,
        level: usize,
    ) -> Result<(), String> {
        crate::phase_span!(JOIN_CAND);
        crate::ledger_scope!(Candidates);
        let mut parts = std::mem::take(&mut shared.candidate_parts);
        let guesses = std::mem::take(&mut shared.candidate_guesses);
        if guesses == 0 && parts.iter().all(Buffers::is_empty) {
            return Ok(());
        }
        let mut files = self.seen_disk.files.lock_any();
        let inline_bytes = PARTITIONS * size_of::<Option<Cand>>();
        let permit_inline = parts.iter().any(|part| !part.absent.is_empty())
            && self
                .memory_limit
                .filter(|&limit| limit > 0)
                .is_none_or(|limit| {
                    self.sweep_current_bytes(shared, files.pending_memory_bytes())
                        .saturating_add(inline_bytes)
                        <= limit
                });
        let graph = &mut shared.graph;
        let held = graph.states.len();
        let spill = graph.spill.as_mut().expect("a spill folder");
        if files.level.is_none() {
            let path = spill.path.join(format!("cand-{level:06}"));
            let direct = direct_io::wanted(self.options) && guesses >= blocks::DIRECT_MIN_ENTRIES;
            let out = Out::create(path.clone(), direct)?;
            files.level = Some(LevelCands {
                prefix_tokens: Vec::new(),
                inline: Vec::new(),
                out: Some(out),
                path,
                blocks: 0,
                bytes: 0,
                segments: vec![Vec::new(); PARTITIONS],
                taken: vec![0; PARTITIONS],
                written: vec![0; PARTITIONS],
                guesses: 0,
            });
        }
        let cands = files.level.as_mut().unwrap();
        if fault_now("skip-buffer")
            && let Some(part) = parts.iter_mut().find(|part| !part.is_empty())
            && let Some(lost) = part.parts.iter_mut().find(|lost| !lost.is_empty())
        {
            lost.clear();
        }
        let mut taken = 0;
        for part in &mut parts {
            for mut entry in std::mem::take(&mut part.absent) {
                let fp = Fingerprint((entry.fp >> 64) as u64, entry.fp as u64);
                (entry.position, entry.t) = self.seen.finish_pending_new(fp, entry.token)?;
                let q = partition(entry.fp);
                if permit_inline
                    && cands.inline.is_empty()
                    && cands.inline.try_reserve_exact(PARTITIONS).is_ok()
                {
                    cands.inline.resize_with(PARTITIONS, || None);
                }
                if let Some(slot) = cands.inline.get_mut(q)
                    && slot.is_none()
                {
                    *slot = Some(entry);
                    taken += 1;
                    cands.taken[q] += 1;
                } else {
                    if part.parts.is_empty() {
                        part.parts.resize_with(PARTITIONS, Vec::new);
                    }
                    part.parts[q].push(entry);
                }
            }
        }
        let mut bytes = Vec::new();
        for q in 0..PARTITIONS {
            let mut entries: Vec<Cand> = parts
                .iter_mut()
                .filter(|part| !part.parts.is_empty())
                .flat_map(|part| std::mem::take(&mut part.parts[q]))
                .collect();
            if entries.is_empty() {
                continue;
            }
            taken += entries.len() as u64;
            cands.taken[q] += entries.len() as u64;
            entries.sort_unstable_by(cand_order);
            bytes.clear();
            let blocks = encode_blocks(&entries, cands.blocks, &mut bytes);
            spill.reserve(bytes.len() as u64, held)?;
            let offset = cands.bytes;
            cands.bytes += bytes.len() as u64;
            let out = cands.out.as_mut().expect("an open candidate file");
            out.write(&bytes)?;
            let segment = Segment {
                offset,
                bytes: bytes.len() as u64,
                first_block: cands.blocks,
                entries: entries.len() as u64,
            };
            cands.blocks += blocks;
            cands.written[q] += entries.len() as u64;
            if settings::suffix_probe() {
                crate::observe::engine_event(
                    "seen_candidate_segment",
                    || serde_json::json!({ "level": level, "partition": q, "entries": entries.len() }),
                );
            }
            if !fault_now("drop-segment") {
                cands.segments[q].push(segment);
            }
        }
        cands.guesses += guesses;
        if taken != guesses {
            return Err(count_error(1, "entries taken at a join", taken, guesses));
        }
        for q in 0..PARTITIONS {
            let retained = u64::from(cands.inline.get(q).is_some_and(Option::is_some));
            if cands.taken[q] != cands.written[q] + retained {
                return Err(count_error(
                    2,
                    "entries written",
                    cands.written[q] + retained,
                    cands.taken[q],
                ));
            }
        }
        Ok(())
    }

    pub(super) fn drop_candidates(&self, shared: &mut Shared<'model>) {
        let level = self.seen_disk.files.lock_any().level.take();
        let Some(mut cands) = level else {
            return;
        };
        drop(cands.out.take());
        if fs::remove_file(&cands.path).is_ok() {
            shared
                .graph
                .spill
                .as_mut()
                .expect("a spill folder")
                .release(cands.bytes);
        }
    }
}
