use super::*;
use crate::explore::worker_panic::LockAny;
use std::path::Path;

#[path = "seen_blocks.rs"]
mod blocks;
#[path = "seen_candidates.rs"]
mod candidates;
#[path = "seen_confirm.rs"]
mod confirm;
#[path = "seen_edges.rs"]
mod edges;
pub(super) use edges::{
    EdgeBuffers, EdgeEnd, EdgeResolved, EdgeRow, IdLookup, IdQuery, StateId, trace_at_once,
    trace_enabled,
};

pub(super) enum EntryIds {
    No,
    Fingerprints(Vec<(Fingerprint, StateId)>),
    Rows,
}
#[path = "seen_error.rs"]
mod error;
#[path = "seen_ids.rs"]
mod ids;
pub(in crate::explore) use error::SeenError;
#[path = "seen_exact.rs"]
mod exact;
#[path = "seen_filter.rs"]
mod filter;
pub(super) use filter::ChunkFilter;
#[path = "seen_late.rs"]
mod late;
#[path = "seen_paths.rs"]
mod paths;
pub(super) use paths::try_clone_path;
#[path = "seen_disk/moves.rs"]
mod moves;
#[path = "seen_recent.rs"]
mod recent;
#[path = "seen_disk/recent_access.rs"]
mod recent_access;
#[path = "seen_records.rs"]
pub(super) mod records;
#[path = "seen_runs.rs"]
mod runs;
#[path = "seen_test_settings.rs"]
pub(super) mod settings;
#[path = "seen_trim.rs"]
mod trim;

pub(super) use blocks::Cand;
use blocks::{Out, Segment};
pub(super) use candidates::Buffers;
use runs::RunMeta;
pub(super) use settings::{damage_file, fault_now, stop_for_test};
pub(super) use trim::return_freed_memory;

const EARLY_CAP: usize = usize::MAX / 4;

pub(super) const PARTITIONS: usize = 256;

pub(super) fn partition(fp: u128) -> usize {
    (fp >> 120) as usize
}

pub(super) fn fp_word(fp: Fingerprint) -> u128 {
    (u128::from(fp.0) << 64) | u128::from(fp.1)
}

#[derive(Default)]
pub(super) struct SeenDisk {
    on: AtomicBool,
    pending_stop: AtomicBool,
    pub(super) stop_key: std::sync::atomic::AtomicU64,
    pub(super) ram_left: AtomicBool,
    pub(super) ram_stay: AtomicBool,
    ram_ids: Mutex<HashMap<u128, Vec<(Box<[u8]>, u32)>>>,
    files: Mutex<Files>,
    trimmed: std::sync::atomic::AtomicU64,
    previous_join: std::sync::atomic::AtomicU64,
    trim_after_move: AtomicBool,
    forced_poor: std::sync::atomic::AtomicU32,
    next_candidate: AtomicU64,
    recent_allowance: AtomicUsize,
    edges: Mutex<edges::EdgeState>,
    published: Mutex<ids::Published>,
}

#[derive(Default)]
struct Files {
    runs: Vec<Vec<RunMeta>>,
    confirm_filter: Option<Box<filter::SeenFilter>>,
    next_file: u64,
    level: Option<candidates::LevelCands>,
    records: Vec<records::Record>,
    cap: usize,
    headroom: usize,
    sweeps: usize,
    moved_at: usize,
    early: bool,
    ids: bool,
    initial: Vec<(Fingerprint, StateId)>,
    initial_out_of_order: usize,
    initial_last: u128,
    initial_used: usize,
}

impl Files {
    fn pending_memory_bytes(&self) -> usize {
        self.records
            .capacity()
            .saturating_mul(std::mem::size_of::<records::Record>())
            .saturating_add(self.records.iter().fold(0usize, |sum, record| {
                sum.saturating_add(record.owned_bytes())
            }))
            .saturating_add(
                self.level
                    .as_ref()
                    .map_or(0, candidates::LevelCands::owned_bytes),
            )
    }

    fn runs_growth_reserve(&self) -> usize {
        self.runs
            .iter()
            .map(|partition| {
                partition
                    .capacity()
                    .saturating_mul(2)
                    .max(4)
                    .saturating_mul(std::mem::size_of::<RunMeta>())
            })
            .fold(0usize, usize::saturating_add)
    }

    fn runs_memory_bytes(&self) -> usize {
        let mut bytes = self
            .runs
            .capacity()
            .saturating_mul(std::mem::size_of::<Vec<RunMeta>>());
        for partition in &self.runs {
            bytes = bytes.saturating_add(
                partition
                    .capacity()
                    .saturating_mul(std::mem::size_of::<RunMeta>()),
            );
            for run in partition {
                bytes = bytes
                    .saturating_add(run.path.capacity())
                    .saturating_add(
                        run.prefixes
                            .capacity()
                            .saturating_mul(std::mem::size_of::<u64>()),
                    )
                    .saturating_add(
                        run.offsets
                            .capacity()
                            .saturating_mul(std::mem::size_of::<u64>()),
                    );
            }
        }
        bytes.saturating_add(self.confirm_filter.as_ref().map_or(0, |f| {
            std::mem::size_of_val(&**f).saturating_add(f.owned_bytes())
        }))
    }
}

impl SeenDisk {
    pub(super) fn candidate_token(&self) -> Result<u64, String> {
        self.next_candidate
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .map_err(|_| "the seen candidate token space is exhausted".to_string())
    }

    pub(super) fn candidate_sequence(&self) -> u64 {
        self.next_candidate.load(Ordering::Relaxed)
    }
    #[inline]
    pub(super) fn is_on(&self) -> bool {
        self.on.load(Ordering::Relaxed)
    }

    #[inline]
    pub(super) fn pending_stop(&self) -> bool {
        self.pending_stop.load(Ordering::Relaxed)
    }
}

fn entry_list(
    mut list: Vec<(Fingerprint, StateId)>,
    states: usize,
) -> Result<Vec<(Fingerprint, StateId)>, String> {
    crate::ledger_scope!(InitialIds);
    if list.is_empty() && states > 0 {
        return Err(format!(
            "the entry of the seen set on disk got no initial IDs for {states} stored states \
             (an empty list is a wrong list: ask for no IDs with EntryIds::No)"
        ));
    }
    if list.len() != states {
        return Err(format!(
            "the entry of the seen set on disk got {} initial IDs for {states} stored states",
            list.len()
        ));
    }
    for (at, (_, id)) in list.iter().enumerate() {
        if *id as usize != at {
            return Err(format!(
                "the initial IDs of the seen set on disk are not in ID order: entry {at} has ID {id}"
            ));
        }
    }
    list.sort_unstable_by_key(|&(fp, _)| fp_word(fp));
    if let Some(pair) = list.windows(2).find(|pair| pair[0].0 == pair[1].0) {
        return Err(format!(
            "the initial IDs of the seen set on disk name the fingerprint {:032x} twice",
            fp_word(pair[0].0)
        ));
    }
    Ok(list)
}

fn entry_id(table: &[(Fingerprint, StateId)], fp: u128) -> Option<StateId> {
    table
        .binary_search_by(|&(entry, _)| fp_word(entry).cmp(&fp))
        .ok()
        .map(|at| table[at].1)
}

impl<'model> Search<'_, 'model> {
    pub(super) fn prepare_chunk_filter(&self) -> Result<Option<ChunkFilter>, SeenError> {
        crate::phase_span!(PREP_FILTER);
        let Some(filter) = self.prepare_parked_filter(0)? else {
            return Ok(None);
        };
        let files = self.seen_disk.files.lock_any();
        Ok(Some(ChunkFilter::new(filter, &files)))
    }
    pub(super) fn note_sweep_drop(&self, partition: usize) {
        crate::observe::engine_event("seen_sweep_drop", || {
            serde_json::json!({
                "partition": partition,
                "exact": self.seen.is_exact(),
                "after_move": self.seen_disk.is_on(),
            })
        });
    }

    pub(super) fn seen_join(
        &self,
        shared: &mut Shared<'model>,
        level: usize,
    ) -> Result<(), SeenError> {
        crate::phase_span!(SEEN_JOIN);
        if self.stopped.load(Ordering::Relaxed) {
            shared.candidate_parts.clear();
            shared.candidate_guesses = 0;
            self.seen_disk.drop_pending_edges();
            return Ok(());
        }
        self.join_edges(shared, level)?;
        if self.seen_disk.is_on() {
            stop_for_test('K');
            self.join_candidates(shared, level)?;
            self.sweep_if_full(shared)?;
            if self.seen.recent_age_due() {
                self.rebase_recent_age();
            }
            self.reset_recent_headroom();
            self.join_trim(shared, "join");
            Ok(())
        } else {
            stop_for_test('J');
            let resident = self.join_resident();
            let rule = self.move_rule(shared, resident);
            self.join_trim(shared, "join");
            match rule {
                Some("test") if settings::early_entry().is_some() => {
                    if settings::ids_test().is_none() {
                        self.enter_candidate_mode(shared, "test", EntryIds::No)
                    } else if self.seen.is_exact() {
                        self.enter_candidate_mode(shared, "test", EntryIds::Rows)
                    } else {
                        let list = self.initial_ids_from_rows(shared)?;
                        self.enter_candidate_mode(shared, "test", EntryIds::Fingerprints(list))
                    }
                }
                Some(rule) => self.move_seen(shared, rule),
                None => Ok(()),
            }
        }
    }

    pub(super) fn seen_level_end(
        &self,
        file: &level_file::LevelFile,
        writer: &mut level_file::LevelWriter,
        level: usize,
        parked_level: usize,
    ) {
        crate::phase_span!(LEVEL_END);
        if !self.seen_disk.is_on() {
            return;
        }
        if !self.stopped.load(Ordering::Relaxed) {
            match self.confirm_pass(file, writer, level, parked_level) {
                Ok(confirm::PassEnd::Finished) => {
                    let checked = self.check_stored(&self.shared.lock_any());
                    if let Err(error) = checked {
                        self.fail(engine_error(self.explorer, error));
                    }
                }
                Ok(confirm::PassEnd::Stopped) => self.stop_search(),
                Err(error) => self.stop_seen(&mut self.shared.lock_any(), error),
            }
        }
        let mut shared = self.shared.lock_any();
        if let Err(error) = self.cut_published_level(&mut shared) {
            shared.graph.error.get_or_insert(error);
            self.stopped.store(true, Ordering::Relaxed);
        }
        self.drop_candidates(&mut shared);
        self.apply_records(&mut shared);
        drop(shared);
        if let Err(error) = self.check_ids(&format!("end of level {level}")) {
            self.fail(engine_error(self.explorer, error));
        }
    }

    pub(super) fn stop_search(&self) {
        let mut shared = self.shared.lock_any();
        if !self.stop_with_shared(&mut shared) {
            shared.graph.incomplete = true;
            self.stopped.store(true, Ordering::Relaxed);
        }
    }

    pub(super) fn check_stored(&self, shared: &Shared<'model>) -> Result<(), String> {
        let runs = self
            .seen_disk
            .files
            .lock()
            .unwrap()
            .runs
            .iter()
            .flatten()
            .try_fold(0u64, |sum, run| sum.checked_add(run.entries))
            .ok_or("the seen run entry count overflows u64")?;
        let recent = self.seen.recent_pinned() as u64;
        let stored = shared.graph.states.len() as u64;
        if runs.checked_add(recent) != Some(stored) {
            return Err(format!(
                "the seen set on disk lost a state: count 5: {runs} entries in the runs and \
                 {recent} in R against {stored} stored states"
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
static MOVES: AtomicUsize = AtomicUsize::new(0);

#[cfg(test)]
#[path = "seen_disk_tests.rs"]
mod tests;
