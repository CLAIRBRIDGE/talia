use super::super::late::{LateBuffer, late_buffer};
use super::super::runs::{KIND_FP, RunEntry, RunReader};
use super::*;
use crate::explore::worker_panic::LockAny;
use std::{cmp::Reverse, collections::BinaryHeap};

const PAGE_READS: f64 = 278_075.0;
const READ_BYTES: f64 = 6_129e6;

#[path = "seen_confirm_decide/find_page.rs"]
mod find_page;
use find_page::find_fp_page;

impl<'model> Search<'_, 'model> {
    pub(super) fn phase_a(
        &self,
        cands: &LevelCands,
        late: &mut LateFile,
        decisions: &mut LateFile,
    ) -> Result<Option<Decided>, SeenError> {
        crate::phase_span!(CONFIRM_A);
        let file = File::open(&cands.path).map_err(|error| {
            format!(
                "cannot open the seen file {}: {error}",
                cands.path.display()
            )
        })?;
        let filter = self.prepare_parked_filter(cands.owned_bytes())?;
        let parts: Vec<_> = {
            let mut files = self.seen_disk.files.lock_any();
            (0..PARTITIONS)
                .filter(|q| {
                    cands.written[*q] > 0 || cands.inline.get(*q).is_some_and(Option::is_some)
                })
                .map(|q| (q, Mutex::new(std::mem::take(&mut files.runs[q]))))
                .collect()
        };
        let late_out = Mutex::new(&mut *late);
        let decision_out = Mutex::new(&mut *decisions);
        let (path, segments, written) = (&cands.path, &cands.segments, &cands.written);
        let inline = &cands.inline;
        let cap = self.decide_thread_cap(
            parts
                .iter()
                .map(|(_, runs)| runs.lock_any().len())
                .max()
                .unwrap_or(0),
        );
        let decided = self.pass_threads_capped(parts.len(), false, cap, &|index| {
            stop_for_test('P');
            if self.stop_due() {
                return Ok::<_, String>(None);
            }
            let (q, runs) = &parts[index];
            let q = *q;
            let mut runs = runs.lock_any();
            let mut decision_buffer = LateBuffer::new(late_buffer());
            let mut flush_decisions = |entries: &mut Vec<Cand>| -> Result<(), String> {
                if entries.is_empty() {
                    return Ok(());
                }
                if entries.len() > 1 && fault_now("decision-duplicate-token") {
                    entries[1].token = entries[0].token;
                }
                let mut bytes = Vec::new();
                let mut out = decision_out.lock_any();
                let blocks = encode_blocks(entries, out.blocks, &mut bytes);
                self.reserve_disk(bytes.len() as u64)?;
                let offset = out.bytes;
                out.bytes += bytes.len() as u64;
                out.out
                    .as_mut()
                    .expect("an open decision file")
                    .write(&bytes)?;
                let segment = Segment {
                    offset,
                    bytes: bytes.len() as u64,
                    first_block: out.blocks,
                    entries: entries.len() as u64,
                };
                out.blocks += blocks;
                out.written += entries.len() as u64;
                out.segments.push(segment);
                entries.clear();
                Ok(())
            };
            let mut flush = |entries: &mut Vec<Cand>| -> Result<(), String> {
                if entries.is_empty() {
                    return Ok(());
                }
                entries.sort_unstable_by_key(|cand| (cand.position, cand.t));
                let mut bytes = Vec::new();
                let mut late = late_out.lock_any();
                let blocks = encode_blocks(entries, late.blocks, &mut bytes);
                self.reserve_disk(bytes.len() as u64)?;
                let offset = late.bytes;
                late.bytes += bytes.len() as u64;
                late.out
                    .as_mut()
                    .expect("an open late file")
                    .write(&bytes)?;
                let segment = Segment {
                    offset,
                    bytes: bytes.len() as u64,
                    first_block: late.blocks,
                    entries: entries.len() as u64,
                };
                late.blocks += blocks;
                late.written += entries.len() as u64;
                if !entries.is_empty() {
                    late.segments.push(segment);
                }
                entries.clear();
                Ok(())
            };
            let decided = self.decide(
                (&file, path),
                (&segments[q], written[q]),
                inline.get(q).and_then(Option::as_ref),
                q,
                &runs,
                filter.as_ref().and_then(|f| f.cover(q, &runs)),
                &mut flush,
                &mut |entry, seen| {
                    let mut record = entry.clone();
                    record.position = u32::from(seen);
                    record.t = 0;
                    if decision_buffer.push(record) {
                        decision_buffer.flush(&mut flush_decisions)?;
                    }
                    Ok(())
                },
            )?;
            decision_buffer.flush(&mut flush_decisions)?;
            let (merges, merge_shared) = self.merge_tiers(q, &mut runs)?;
            Ok(Some(Decided {
                merges,
                merge_shared,
                ..decided
            }))
        });
        let mut files = self.seen_disk.files.lock_any();
        for (q, runs) in parts {
            files.runs[q] = runs.into_inner().unwrap();
        }
        files.confirm_filter = filter;
        self.seen.set_recent_run_bytes(files.runs_memory_bytes());
        drop(files);
        let mut total = Decided::default();
        let mut stopped = false;
        for decided in decided {
            let Some(decided) = decided? else {
                stopped = true;
                continue;
            };
            total.read += decided.read;
            total.filter_no += decided.filter_no;
            total.filter_maybe += decided.filter_maybe;
            total.lookup_run_opens += decided.lookup_run_opens;
            total.seen += decided.seen;
            total.merged_seen += decided.merged_seen;
            total.late += decided.late;
            total.pages += decided.pages;
            total.merges += decided.merges;
            total.shared_fp += decided.shared_fp;
            total.shared_parent += decided.shared_parent;
            total.merge_shared += decided.merge_shared;
        }
        Ok((!stopped).then_some(total))
    }

    pub(in super::super) fn prepare_parked_filter(
        &self,
        detached_bytes: usize,
    ) -> Result<Option<Box<super::super::filter::SeenFilter>>, SeenError> {
        use super::super::filter::{FilterSize, SeenFilter};
        let Some(max) = self.options.seen_filter_entries else {
            return Ok(None);
        };
        if self.seen.is_exact() {
            return Ok(None);
        }
        let size = FilterSize::for_listed_capacity(max as u64)
            .ok_or("seen filter size exceeds addressable memory")?;
        let shared = self.shared.lock_any();
        let mut files = self.seen_disk.files.lock_any();
        if files
            .confirm_filter
            .as_ref()
            .is_some_and(|f| f.covers_directory(&files))
        {
            return Ok(files.confirm_filter.take());
        }
        let current = self.sweep_current_bytes(
            &shared,
            files.pending_memory_bytes().saturating_add(detached_bytes),
        );
        let budget = self
            .memory_limit
            .filter(|n| *n != 0)
            .unwrap_or(usize::MAX)
            .saturating_sub(current)
            .saturating_sub(std::mem::size_of::<SeenFilter>());
        drop(shared);
        let next = match files.confirm_filter.take() {
            Some(old) => old.advance(&files, budget, || self.stop_due())?,
            None => SeenFilter::build(size, &files, budget, || self.stop_due())?,
        }
        .map(Box::new);
        let charge = next.as_ref().map_or(0, |f| {
            f.owned_bytes()
                .saturating_add(std::mem::size_of::<SeenFilter>())
        });
        self.seen
            .set_recent_run_bytes(files.runs_memory_bytes().saturating_add(charge));
        Ok(next)
    }

    fn decide_thread_cap(&self, max_runs: usize) -> usize {
        if self.options.disabled_optimizations.nofile_budget {
            return usize::MAX;
        }
        let Some(soft) = crate::memory::files::soft_limit() else {
            return usize::MAX;
        };
        let workers = self.options.workers.max(1);
        let threads =
            crate::memory::files::threads_under_limit(soft, 33, max_runs as u64 + 2, workers);
        if threads < workers {
            crate::observe::engine_event("confirm_threads_capped", || {
                serde_json::json!({
                    "soft_limit": soft, "max_runs": max_runs, "threads": threads, "workers": workers,
                })
            });
        }
        threads
    }

    fn decide(
        &self,
        (file, path): (&File, &Path),
        (segments, written): (&[Segment], u64),
        inline: Option<&Cand>,
        q: usize,
        runs: &[RunMeta],
        covered: Option<super::super::filter::Covered<'_>>,
        flush: &mut dyn FnMut(&mut Vec<Cand>) -> Result<(), String>,
        decision: &mut dyn FnMut(&Cand, bool) -> Result<(), String>,
    ) -> Result<Decided, String> {
        let mut decided = Decided::default();
        let exact = self.seen.is_exact();
        let mut streams: Vec<SegmentReader> = segments
            .iter()
            .map(|segment| SegmentReader::new(file, path, exact, *segment))
            .collect();
        type Head = Reverse<(u128, Vec<u8>, u32, u32, usize)>;
        let mut heap: BinaryHeap<Head> = BinaryHeap::new();
        let mut keys: Vec<Option<Cand>> = vec![None; streams.len() + usize::from(inline.is_some())];
        let push = |heap: &mut BinaryHeap<Head>,
                    keys: &mut Vec<Option<Cand>>,
                    stream: usize,
                    entry: Cand| {
            let bytes = entry
                .key
                .as_ref()
                .map_or(Vec::new(), |key| key.as_bytes().to_vec());
            heap.push(Reverse((entry.fp, bytes, entry.position, entry.t, stream)));
            keys[stream] = Some(entry);
        };
        for (stream, reader) in streams.iter_mut().enumerate() {
            if let Some(entry) = reader.next()? {
                push(&mut heap, &mut keys, stream, entry);
            }
        }
        if let Some(entry) = inline {
            push(&mut heap, &mut keys, streams.len(), entry.clone());
        }
        let expected = written + u64::from(inline.is_some());
        let pages = self.reads_by_pages(runs, expected);
        let mut readers = Vec::new();
        let mut current: Vec<Option<RunEntry>> = Vec::new();
        let mut opened = Vec::new();
        let mut cached = Vec::new();
        let mut initialized = false;
        let mut late = LateBuffer::new(late_buffer());
        let mut last: Option<(u128, Vec<u8>, u32)> = None;
        let mut last_seen = false;
        while let Some(Reverse((fp, key, position, t, stream))) = heap.pop() {
            decided.read += 1;
            let entry = keys[stream].take().expect("a candidate heap entry");
            if stream < streams.len()
                && let Some(next) = streams[stream].next()?
            {
                push(&mut heap, &mut keys, stream, next);
            }
            if let Some((l_fp, l_key, l_position)) = &last {
                if *l_fp == fp && *l_key == key {
                    decision(&entry, last_seen)?;
                    continue;
                }
                if *l_fp == fp {
                    decided.shared_fp += 1;
                    decided.shared_parent += u64::from(*l_position == position);
                }
            }
            last = Some((fp, key.clone(), position));
            if !exact
                && self.direct_filter_no()
                && self
                    .seen
                    .flat_recent_holds(Fingerprint((fp >> 64) as u64, fp as u64))
            {
                last_seen = true;
                decision(&entry, true)?;
                decided.seen += 1;
                continue;
            }
            let target = RunEntry {
                fp,
                key: entry.key.as_ref().map(|key| key.as_bytes().to_vec()),
                id: super::super::runs::NO_ID,
            };
            let mut matched_tier = None;
            let skip = match covered.as_ref().map(|f| f.query(fp)) {
                Some(super::super::filter::Answer::No) => {
                    decided.filter_no += 1;
                    true
                }
                Some(super::super::filter::Answer::Maybe) => {
                    decided.filter_maybe += 1;
                    false
                }
                None => false,
            };
            if !skip {
                if !initialized {
                    opened = if pages {
                        runs.iter()
                            .map(|run| {
                                if run.kind == KIND_FP {
                                    run.open_checked()
                                } else {
                                    run.open()
                                }
                            })
                            .collect::<Result<_, _>>()?
                    } else {
                        for run in runs {
                            let mut reader = RunReader::open(run)?;
                            current.push(reader.next()?);
                            readers.push(reader);
                        }
                        Vec::new()
                    };
                    cached.resize_with(opened.len(), || None);
                    decided.lookup_run_opens += runs.len() as u64;
                    initialized = true;
                }
                if pages {
                    for (index, run) in runs.iter().enumerate() {
                        if run.kind == KIND_FP {
                            if find_fp_page(
                                run,
                                &opened[index],
                                &mut cached[index],
                                &target,
                                &mut decided.pages,
                            )? {
                                matched_tier = Some(run.tier);
                                break;
                            }
                            continue;
                        }
                        for page in run.pages_of(fp) {
                            if cached[index].as_ref().is_none_or(|(at, _)| *at != page) {
                                cached[index] = Some((page, run.read_page(&opened[index], page)?));
                                decided.pages += 1;
                            }
                            let entries = &cached[index].as_ref().unwrap().1;
                            if entries.binary_search(&target).is_ok() {
                                matched_tier = Some(run.tier);
                            }
                        }
                        if matched_tier.is_some() {
                            break;
                        }
                    }
                } else {
                    for ((reader, current), run) in readers.iter_mut().zip(&mut current).zip(runs) {
                        while current.as_ref().is_some_and(|entry| *entry < target) {
                            *current = reader.next()?;
                        }
                        if current.as_ref() == Some(&target) {
                            matched_tier.get_or_insert(run.tier);
                        }
                    }
                }
            }
            let merged = matched_tier.filter(|tier| *tier > 0);
            if let Some(tier) = merged
                && fault_now("merged-lookup-miss")
            {
                crate::observe::engine_event(
                    "seen_merged_lookup_fault",
                    || serde_json::json!({ "partition": q, "tier": tier }),
                );
                matched_tier = None;
            }
            let found = matched_tier.is_some();
            last_seen = found;
            decision(&entry, found)?;
            if found {
                decided.seen += 1;
                decided.merged_seen += u64::from(merged.is_some());
            } else {
                decided.late += 1;
                let full = late.push(Cand {
                    fp,
                    position,
                    t,
                    token: entry.token,
                    key: entry.key,
                });
                if full {
                    late.flush(flush)?;
                }
            }
        }
        late.flush(flush)?;
        if decided.read != expected {
            return Err(format!(
                "the seen set on disk lost a candidate: count 3: {} entries read in partition {q} \
                 against {expected} candidates",
                decided.read
            ));
        }
        Ok(decided)
    }

    fn reads_by_pages(&self, runs: &[RunMeta], candidates: u64) -> bool {
        if let Some(pages) = settings::reads() {
            return pages;
        }
        let c = candidates as f64;
        let touched: f64 = runs
            .iter()
            .map(|run| {
                let pages = run.page_count().max(1) as f64;
                pages * (1.0 - (-c / pages).exp())
            })
            .sum();
        let bytes: u64 = runs.iter().map(|run| run.bytes).sum();
        touched / PAGE_READS < bytes as f64 / READ_BYTES && !merge::rotational(self)
    }
}
