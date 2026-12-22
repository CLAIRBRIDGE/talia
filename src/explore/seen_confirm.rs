use super::blocks::{SegmentReader, encode_blocks};
use super::candidates::LevelCands;
use super::*;
use crate::explore::worker_panic::LockAny;

#[path = "seen_confirm_decide.rs"]
mod decide;
#[path = "seen_merge.rs"]
pub(super) mod merge;

struct DecisionTickets<'a> {
    range: std::ops::Range<u64>,
    published: &'a [u64],
}

impl<'a> DecisionTickets<'a> {
    fn new(end: u64, deferred: u64, published: &'a [u64]) -> Result<Self, String> {
        let span = deferred
            .checked_add(published.len() as u64)
            .ok_or("seen decision interval overflow")?;
        let start = end
            .checked_sub(span)
            .ok_or("invalid seen decision token interval")?;
        let range = start..end;
        if published.windows(2).any(|w| w[0] >= w[1])
            || published.iter().any(|t| !range.contains(t))
        {
            return Err("invalid published prefix tickets".into());
        }
        Ok(Self { range, published })
    }

    fn index(&self, token: u64) -> Result<u64, String> {
        if self.range.contains(&token) && self.published.binary_search(&token).is_err() {
            Ok(token - self.range.start)
        } else {
            Err("the seen decision record has an invalid token".into())
        }
    }
}

#[test]
fn deferred_tickets_can_surround_a_published_ticket() {
    let tickets = DecisionTickets::new(21, 3, &[17, 19]).unwrap();
    for (token, index) in [(16, 0), (18, 2), (20, 4)] {
        assert_eq!(tickets.index(token).unwrap(), index);
    }
    for token in [15, 17, 19, 21] {
        assert!(tickets.index(token).is_err());
    }
    assert!(DecisionTickets::new(21, 3, &[17, 17]).is_err());
}

pub(super) struct LateFile {
    pub(super) path: PathBuf,
    out: Option<Out>,
    pub(super) segments: Vec<Segment>,
    pub(super) blocks: u64,
    pub(super) bytes: u64,
    pub(super) written: u64,
}

impl LateFile {
    fn owned_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            .saturating_add(self.path.capacity())
            .saturating_add(self.out.as_ref().map_or(0, Out::owned_bytes))
            .saturating_add(
                self.segments
                    .capacity()
                    .saturating_mul(std::mem::size_of::<Segment>()),
            )
    }
}

pub(super) enum PassEnd {
    Finished,
    Stopped,
}

#[derive(Default)]
struct Decided {
    read: u64,
    filter_no: u64,
    filter_maybe: u64,
    lookup_run_opens: u64,
    seen: u64,
    merged_seen: u64,
    late: u64,
    pages: u64,
    merges: u64,
    shared_fp: u64,
    shared_parent: u64,
    merge_shared: u64,
}

impl<'model> Search<'_, 'model> {
    pub(super) fn reserve_disk(&self, bytes: u64) -> Result<(), String> {
        let mut shared = self.shared.lock_any();
        let held = shared.graph.states.len();
        shared
            .graph
            .spill
            .as_mut()
            .expect("a spill folder")
            .reserve(bytes, held)
    }

    pub(super) fn release_disk(&self, bytes: u64) {
        let mut shared = self.shared.lock_any();
        shared
            .graph
            .spill
            .as_mut()
            .expect("a spill folder")
            .release(bytes);
    }

    pub(super) fn remove_seen_file(&self, path: &Path, bytes: u64) {
        if fs::remove_file(path).is_ok() {
            self.release_disk(bytes);
        }
    }

    pub(super) fn pass_threads<T: Send, E: Send>(
        &self,
        items: usize,
        caches: bool,
        work: &(dyn Fn(usize) -> Result<T, E> + Sync),
    ) -> Vec<Result<T, E>> {
        self.pass_threads_capped(items, caches, usize::MAX, work)
    }

    pub(super) fn pass_threads_capped<T: Send, E: Send>(
        &self,
        items: usize,
        caches: bool,
        cap: usize,
        work: &(dyn Fn(usize) -> Result<T, E> + Sync),
    ) -> Vec<Result<T, E>> {
        let cursor = AtomicUsize::new(0);
        let results: Vec<Mutex<Option<Result<T, E>>>> =
            (0..items).map(|_| Mutex::new(None)).collect();
        let run = || {
            let body = || {
                loop {
                    let index = cursor.fetch_add(1, Ordering::Relaxed);
                    if index >= items {
                        break;
                    }
                    *results[index].lock_any() = Some(work(index));
                }
            };
            if caches {
                self.explorer.with_worker_caches(body);
            } else {
                body();
            }
        };
        let threads = self.options.workers.min(items).min(cap).max(1);
        if threads == 1 {
            run();
        } else {
            thread::scope(|scope| {
                for _ in 0..threads {
                    scope.spawn(run);
                }
            });
        }
        results
            .into_iter()
            .map(|result| result.into_inner().unwrap().expect("each item ran"))
            .collect()
    }

    pub(super) fn confirm_pass(
        &self,
        file: &level_file::LevelFile,
        writer: &mut level_file::LevelWriter,
        level: usize,
        parked_level: usize,
    ) -> Result<PassEnd, SeenError> {
        crate::phase_span!(CONFIRM);
        let confirm_charge = self.seen.confirm_live_charge();
        let Some(mut cands) = self.seen_disk.files.lock_any().level.take() else {
            let waits = self.seen.recent_waits();
            if waits != 0 {
                return Err(
                    format!("the seen set retained {waits} waits without candidates").into(),
                );
            }
            return Ok(PassEnd::Finished);
        };
        let started = Instant::now();
        let finished = cands
            .out
            .take()
            .expect("an open candidate file")
            .finish()
            .map_err(SeenError::from);
        let mut late = None;
        let mut decisions = None;
        let mut stopped_in = "";
        let passed = finished.and_then(|()| {
            if fault_now("candidate-damage") {
                damage_file(&cands.path, 40);
            }
            stop_for_test('A');
            if self.stop_due() {
                stopped_in = "before_a";
                return Ok(None);
            }
            let direct = direct_io::wanted(self.options)
                && cands.entries() >= super::blocks::DIRECT_MIN_ENTRIES;
            let path = cands.path.with_file_name(format!("late-{level:06}"));
            let late = late.insert(LateFile {
                out: Some(Out::create(path.clone(), direct)?),
                path,
                segments: Vec::new(),
                blocks: 0,
                bytes: 0,
                written: 0,
            });
            let path = cands.path.with_file_name(format!("decisions-{level:06}"));
            let decisions = decisions.insert(LateFile {
                out: Some(Out::create(path.clone(), direct)?),
                path,
                segments: Vec::new(),
                blocks: 0,
                bytes: 0,
                written: 0,
            });
            let Some(decided) = self.phase_a(&cands, late, decisions)? else {
                stopped_in = "a";
                return Ok(None);
            };
            let a_ms = crate::observe::ms(started.elapsed());
            late.out.take().expect("an open late file").finish()?;
            decisions
                .out
                .take()
                .expect("an open decision file")
                .finish()?;
            if fault_now("late-cut") && late.bytes >= blocks::BLOCK_UNIT as u64 {
                let _ = OpenOptions::new()
                    .write(true)
                    .open(&late.path)
                    .and_then(|out| out.set_len(late.bytes - blocks::BLOCK_UNIT as u64));
            }
            if fault_now("late-drop-segment") {
                late.segments.pop();
            }
            confirm_charge.set(
                cands
                    .owned_bytes()
                    .saturating_add(late.owned_bytes())
                    .saturating_add(decisions.owned_bytes()),
            );
            stop_for_test('B');
            if self.stop_due() {
                stopped_in = "before_b";
                return Ok(None);
            }
            let super::late::LateEnd::Finished(stored) =
                self.phase_b(file, writer, late, parked_level)?
            else {
                stopped_in = "b";
                return Ok(None);
            };
            if self.options.disabled_optimizations.recent_cache {
                let mut shared = self.shared.lock_any();
                self.publish_sweep(&mut shared, false)?;
            }
            self.read_decisions(decisions, cands.entries(), &cands.prefix_tokens)?;
            if self.seen.recent_age_due() {
                self.rebase_recent_age();
            }
            self.reset_recent_headroom();
            stop_for_test('C');
            Ok(Some((decided, stored, a_ms)))
        });
        self.remove_seen_file(&cands.path, cands.bytes);
        let late_segments = late.as_ref().map_or(0, |late| late.segments.len());
        if let Some(late) = late {
            drop(late.out);
            self.remove_seen_file(&late.path, late.bytes);
        }
        if let Some(decisions) = decisions {
            drop(decisions.out);
            self.remove_seen_file(&decisions.path, decisions.bytes);
        }
        let Some((decided, stored, a_ms)) = passed? else {
            crate::observe::engine_event(
                "confirm_stopped",
                || serde_json::json!({ "level": level, "phase": stopped_in }),
            );
            return Ok(PassEnd::Stopped);
        };
        crate::observe::engine_event("confirm", || {
            serde_json::json!({
                "level": level,
                "candidates": cands.entries(),
                "candidate_records_inline": cands.inline.iter().flatten().count(),
                "read": decided.read,
                "filter_no": decided.filter_no,
                "filter_maybe": decided.filter_maybe,
                "lookup_run_opens": decided.lookup_run_opens,
                "seen": decided.seen,
                "merged_seen": decided.merged_seen,
                "late": decided.late,
                "stored": stored,
                "pages": decided.pages,
                "merges": decided.merges,
                "shared_fp": decided.shared_fp,
                "late_segments": late_segments,
                "merge_shared": decided.merge_shared,
                "shared_parent": decided.shared_parent,
                "a_ms": a_ms,
                "ms": crate::observe::ms(started.elapsed()),
            })
        });
        Ok(PassEnd::Finished)
    }

    fn read_decisions(
        &self,
        decisions: &LateFile,
        expected: u64,
        published: &[u64],
    ) -> Result<(), String> {
        let file = File::open(&decisions.path).map_err(|error| {
            format!(
                "cannot open decision file {}: {error}",
                decisions.path.display()
            )
        })?;
        let end = self.seen_disk.next_candidate.load(Ordering::Relaxed);
        let tickets = DecisionTickets::new(end, expected, published)?;
        let bytes = (end - tickets.range.start).div_ceil(8);
        let bitmap_path = decisions.path.with_extension("tokens");
        let mut bitmap = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&bitmap_path)
            .map_err(|error| {
                format!(
                    "cannot create decision bitmap {}: {error}",
                    bitmap_path.display()
                )
            })?;
        if let Err(error) = self.reserve_disk(bytes) {
            drop(bitmap);
            let _ = fs::remove_file(&bitmap_path);
            return Err(error);
        }
        let validated = (|| -> Result<(), String> {
            use std::io::{Read, Seek, SeekFrom, Write};
            bitmap
                .set_len(bytes)
                .map_err(|error| format!("cannot size decision bitmap: {error}"))?;
            const PAGE: u64 = 64 * 1024;
            const CACHED_PAGES: usize = 8;
            let mut pages: Vec<(u64, Vec<u8>, bool)> = Vec::new();
            let mut read = 0u64;
            for segment in &decisions.segments {
                let mut reader =
                    SegmentReader::new(&file, &decisions.path, self.seen.is_exact(), *segment);
                while let Some(record) = reader.next()? {
                    if record.position > 1 || record.t != 0 {
                        return Err("the seen decision record has an invalid decision".into());
                    }
                    let index = tickets.index(record.token)?;
                    let offset = index / 8;
                    let bit = 1u8 << (index % 8);
                    let page = offset / PAGE;
                    let at =
                        if let Some(at) = pages.iter().position(|(number, _, _)| *number == page) {
                            at
                        } else {
                            if pages.len() == CACHED_PAGES {
                                let (number, data, dirty) = pages.remove(0);
                                if dirty {
                                    bitmap
                                        .seek(SeekFrom::Start(number * PAGE))
                                        .and_then(|_| {
                                            super::io_sites::count_write(
                                                super::io_sites::WSite::Bitmap,
                                                data.len(),
                                            );
                                            bitmap.write_all(&data)
                                        })
                                        .map_err(|error| {
                                            format!("cannot write decision bitmap: {error}")
                                        })?;
                                }
                            }
                            let start = page * PAGE;
                            let mut data = vec![0u8; (bytes - start).min(PAGE) as usize];
                            bitmap
                                .seek(SeekFrom::Start(start))
                                .and_then(|_| bitmap.read_exact(&mut data))
                                .map_err(|error| format!("cannot read decision bitmap: {error}"))?;
                            pages.push((page, data, false));
                            pages.len() - 1
                        };
                    let (number, mut data, _) = pages.remove(at);
                    let byte = &mut data[(offset % PAGE) as usize];
                    if *byte & bit != 0 {
                        return Err("the seen decision file repeats a token".into());
                    }
                    *byte |= bit;
                    pages.push((number, data, true));
                    read += 1;
                }
            }
            if read != expected || decisions.written != expected {
                return Err(format!(
                    "the seen set on disk lost a decision: {read} read, {} written, {expected} candidates",
                    decisions.written
                ));
            }
            Ok(())
        })();
        drop(bitmap);
        fs::remove_file(&bitmap_path).map_err(|error| {
            format!(
                "cannot remove decision bitmap {}: {error}",
                bitmap_path.display()
            )
        })?;
        self.release_disk(bytes);
        validated?;
        for segment in &decisions.segments {
            let mut reader =
                SegmentReader::new(&file, &decisions.path, self.seen.is_exact(), *segment);
            while let Some(record) = reader.next()? {
                let fp = Fingerprint((record.fp >> 64) as u64, record.fp as u64);
                self.seen.recent_decide(
                    fp,
                    record.key.as_ref(),
                    record.token,
                    record.position == 1,
                );
            }
        }
        let waits = self.seen.recent_waits();
        if waits != 0 {
            return Err(format!("the seen set retained {waits} undecided waits"));
        }
        Ok(())
    }
}
