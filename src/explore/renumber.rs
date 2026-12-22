use super::*;
use std::sync::OnceLock;
use std::sync::atomic::AtomicU64;

const CHUNK_BITS: u32 = 16;
const CHUNK: usize = 1 << CHUNK_BITS;
const NO_KEY: u64 = u64::MAX;

#[inline]
pub(super) fn key_of(source: usize, t: u32) -> u64 {
    debug_assert!(source < u32::MAX as usize);
    ((source as u64) << 32) | u64::from(t)
}

#[inline]
pub(super) fn split_key(key: u64) -> (usize, u32) {
    ((key >> 32) as usize, key as u32)
}

pub(super) struct LevelKeys {
    start: AtomicUsize,
    pub(super) widths: [AtomicUsize; 2],
    pub(super) sample_states: AtomicUsize,
    pub(super) sample_resident: AtomicU64,
    pub(super) growth: AtomicUsize,
    chunks: Box<[OnceLock<Box<[AtomicU64]>>]>,
}

impl LevelKeys {
    pub(super) fn new() -> Self {
        Self {
            start: AtomicUsize::new(0),
            widths: [AtomicUsize::new(0), AtomicUsize::new(0)],
            sample_states: AtomicUsize::new(0),
            sample_resident: AtomicU64::new(0),
            growth: AtomicUsize::new(0),
            chunks: (0..1usize << (32 - CHUNK_BITS))
                .map(|_| OnceLock::new())
                .collect(),
        }
    }

    pub(super) fn begin_level(&self, start: usize) {
        self.start.store(start, Ordering::Release);
    }

    pub(super) fn start(&self) -> usize {
        self.start.load(Ordering::Acquire)
    }

    fn cell(&self, id: usize) -> Option<&AtomicU64> {
        let at = id.checked_sub(self.start())?;
        let chunk = self.chunks.get(at >> CHUNK_BITS)?.get_or_init(|| {
            crate::ledger_scope!(RenumberKeys);
            std::iter::repeat_with(|| AtomicU64::new(NO_KEY))
                .take(CHUNK)
                .collect()
        });
        Some(&chunk[at & (CHUNK - 1)])
    }

    #[inline]
    pub(super) fn offer(&self, id: usize, key: u64) -> bool {
        self.cell(id).is_some_and(|cell| {
            cell.load(Ordering::Relaxed) > key && cell.fetch_min(key, Ordering::Relaxed) > key
        })
    }

    fn take(&self, id: usize) -> Option<u64> {
        let key = self.cell(id)?.swap(NO_KEY, Ordering::Relaxed);
        (key != NO_KEY).then_some(key)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Better {
    pub(super) target: usize,
    pub(super) key: u64,
    pub(super) label: u32,
}

pub(super) struct Perm {
    start: usize,
    new_of: Vec<u32>,
}

impl Perm {
    #[inline]
    pub(super) fn map(&self, id: usize) -> usize {
        match id.checked_sub(self.start) {
            Some(at) if at < self.new_of.len() => self.start + self.new_of[at] as usize,
            _ => id,
        }
    }
}

pub(super) fn plan(
    keys: &LevelKeys,
    start: usize,
    count: usize,
) -> Result<(Perm, Vec<u64>), String> {
    debug_assert_eq!(keys.start(), start);
    let mut by_old = Vec::with_capacity(count);
    for old in 0..count {
        let Some(key) = keys.take(start + old) else {
            return Err(format!(
                "renumber: the state {} of the level that starts at {start} has no key",
                start + old
            ));
        };
        by_old.push(key);
    }
    let perm = perm_of(start, &by_old)?;
    Ok((perm, by_old))
}

pub(super) fn perm_of(start: usize, keys: &[u64]) -> Result<Perm, String> {
    let mut order: Vec<u32> = (0..keys.len() as u32).collect();
    order.sort_unstable_by_key(|&old| keys[old as usize]);
    if let Some(pair) = order
        .windows(2)
        .find(|pair| keys[pair[0] as usize] == keys[pair[1] as usize])
    {
        let (source, t) = split_key(keys[pair[0] as usize]);
        return Err(format!(
            "renumber: the states {} and {} of one level have the key (source {source}, t {t})",
            start + pair[0] as usize,
            start + pair[1] as usize
        ));
    }
    let mut new_of = vec![0u32; keys.len()];
    for (rank, &old) in order.iter().enumerate() {
        new_of[old as usize] = rank as u32;
    }
    Ok(Perm { start, new_of })
}

pub(super) fn best_by_target(better: Vec<Better>) -> HashMap<usize, Better> {
    let mut best: HashMap<usize, Better> = HashMap::default();
    for one in better {
        best.entry(one.target)
            .and_modify(|held| {
                if one.key < held.key {
                    *held = one;
                }
            })
            .or_insert(one);
    }
    best
}

pub(super) fn parent_of(
    stored: (Parent, u32),
    stored_key: u64,
    key: u64,
    best: Option<&Better>,
) -> Result<(Parent, u32), String> {
    if stored_key == key {
        return Ok(stored);
    }
    match best {
        Some(better) if better.key == key => {
            let (source, t) = split_key(key);
            Ok((Parent::new(source, better.label), t))
        }
        _ => Err(format!(
            "renumber: the smallest key {key:#x} of a state has no claimant that kept its label"
        )),
    }
}

#[derive(Default)]
pub(super) struct Joined {
    pub(super) better: Vec<Better>,
    pub(super) action_stopped: Vec<usize>,
    pub(super) constraint_stopped: Vec<usize>,
    pub(super) constraint_failures: Vec<(usize, String)>,
    pub(super) perm: Option<Perm>,
    pub(super) view_better: Vec<super::renumber_view::ViewBetter>,
    pub(super) cut: renumber_cut::CutState,
}

pub(super) fn route(options: &Options, claim_ids: bool, view_keep: bool) -> bool {
    claim_ids && (super::discovery::discovery_modes(options) || view_keep)
}

pub(super) fn stagger(source: usize) {
    static MICROS: OnceLock<u64> = OnceLock::new();
    let micros = *MICROS.get_or_init(|| {
        crate::test_hook!("CLAIM_STAGGER_US")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(0)
    });
    if micros > 0 && source.is_multiple_of(2) {
        std::thread::sleep(std::time::Duration::from_micros(micros));
    }
}

impl<'model> Search<'_, 'model> {
    #[inline]
    pub(super) fn offer_key(
        &self,
        source: usize,
        t: usize,
        successor: &successor::Prepared<'model>,
        winner: bool,
        store: &mut WorkerStore<'model>,
    ) -> bool {
        let Some(keys) = &self.renum else {
            return false;
        };
        let Some(target) = (match &successor.claim {
            successor::Claim::Entry(claim) => claim.id(),
            successor::Claim::Flat { id, .. } => id.map(|id| id as usize),
            _ => None,
        }) else {
            return false;
        };
        let key = key_of(source, t as u32);
        let lowered = keys.offer(target, key);
        if lowered && !winner {
            crate::ledger_scope!(RenumberLabel);
            let label = transitions::intern_label_memo(
                &successor.transition,
                &mut store.labels,
                &mut store.label_ids,
                &mut store.label_memo,
            );
            {
                crate::ledger_scope!(Renumber);
                store.better.push(Better { target, key, label });
            }
        }
        lowered
    }

    #[inline]
    pub(super) fn record_position(&self, id: usize, position: usize) -> usize {
        if self.renum.is_some() { id } else { position }
    }

    pub(super) fn renumber_level(
        &self,
        shared: &mut Shared<'model>,
        pending: &mut [Vec<PendingState>],
        parts: &mut [Vec<FrontierEntry<'model>>],
        start: usize,
        count: usize,
    ) -> Result<(), RuntimeError> {
        crate::ledger_scope!(RenumberRest);
        let Some(perm) = self.renumber_tables(shared, pending, parts, start, count)? else {
            return Ok(());
        };
        let joined = &mut shared.joined;
        let (action, constraint) = (
            std::mem::take(&mut joined.action_stopped),
            std::mem::take(&mut joined.constraint_stopped),
        );
        joined.perm = Some(perm);
        let perm = joined.perm.as_ref().expect("just set");
        shared
            .graph
            .action_stopped
            .extend(action.into_iter().map(|id| perm.map(id)));
        shared
            .graph
            .constraint_stopped
            .extend(constraint.into_iter().map(|id| perm.map(id)));
        let failures = std::mem::take(&mut shared.joined.constraint_failures);
        super::storage::count_failures(&mut shared.graph, failures);
        Ok(())
    }

    fn renumber_tables(
        &self,
        shared: &mut Shared<'model>,
        pending: &mut [Vec<PendingState>],
        parts: &mut [Vec<FrontierEntry<'model>>],
        start: usize,
        count: usize,
    ) -> Result<Option<Perm>, RuntimeError> {
        let Some(keys) = &self.renum else {
            return Ok(None);
        };
        crate::ledger_scope!(Renumber);
        let fail = |message: String| engine_error(self.explorer, message);
        let (perm, by_old) = plan(keys, start, count).map_err(fail)?;
        keys.note_width(start, count);
        let better_count = shared.joined.better.len();
        let best = best_by_target(std::mem::take(&mut shared.joined.better));
        self.replace_view_states(shared, pending, parts, start, &by_old)?;
        crate::observe::engine_event("renumber", || {
            let moved = (0..count)
                .filter(|&at| perm.map(start + at) != start + at)
                .count();
            serde_json::json!({
                "start": start, "states": count, "moved": moved,
                "better_offers": better_count, "better_states": best.len(),
            })
        });
        for stored in pending.iter_mut().flatten() {
            let old = stored.id;
            let source = stored.parent.state.get() as usize - 1;
            let (parent, idx) = parent_of(
                (stored.parent, stored.idx),
                key_of(source, stored.idx),
                by_old[old - start],
                best.get(&old),
            )
            .map_err(fail)?;
            stored.parent = parent;
            stored.idx = idx;
            let new = perm.map(old);
            if let Some(claim) = &stored.claim {
                claim.assign(new);
            } else if self.seen.is_flat() {
                self.seen.flat_set_id(stored.fingerprint, new as u32);
            }
            stored.id = new;
        }
        for entry in parts.iter_mut().flatten() {
            entry.0 = perm.map(entry.0);
        }
        self.map_records(&mut |record| {
            if let seen::records::Kind::State(_) = record.kind {
                let key = by_old[record.id - start];
                let (source, t) = split_key(key);
                record.key = (source as u32, i64::from(t), 1);
                record.id = perm.map(record.id);
            }
        });
        self.cut_level(shared, pending, parts, start, &by_old, &perm)?;
        Ok(Some(perm))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_perm_sorts_by_key_and_leaves_earlier_ids() {
        let keys = [key_of(5, 2), key_of(3, 7), key_of(3, 1)];
        let perm = perm_of(10, &keys).unwrap();
        assert_eq!([perm.map(10), perm.map(11), perm.map(12)], [12, 11, 10]);
        assert_eq!(perm.map(4), 4);
        assert_eq!(perm.map(13), 13);
    }

    #[test]
    fn two_states_with_one_key_are_a_fault() {
        assert!(perm_of(0, &[key_of(1, 1), key_of(1, 1)]).is_err());
    }

    #[test]
    fn the_smallest_offer_is_kept_and_the_cells_reset() {
        let keys = LevelKeys::new();
        keys.begin_level(100);
        assert!(keys.offer(100, key_of(9, 1)));
        assert!(!keys.offer(100, key_of(9, 2)));
        assert!(keys.offer(100, key_of(4, 0)));
        assert!(!keys.offer(99, key_of(0, 0)));
        assert_eq!(keys.take(100), Some(key_of(4, 0)));
        assert_eq!(keys.take(100), None);
    }

    #[test]
    fn the_best_claimant_is_the_smallest_key() {
        let best = best_by_target(vec![
            Better {
                target: 7,
                key: key_of(5, 0),
                label: 1,
            },
            Better {
                target: 7,
                key: key_of(2, 3),
                label: 2,
            },
            Better {
                target: 8,
                key: key_of(1, 1),
                label: 3,
            },
        ]);
        assert_eq!(best[&7].label, 2);
        assert_eq!(best[&8].label, 3);
    }
}
