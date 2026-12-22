use super::*;
use crate::explore::worker_panic::LockAny;
use std::sync::{OnceLock, atomic::AtomicUsize};

mod charge;
mod claims;
mod clock;
mod flat;
pub(super) use charge::{
    hash_allocated_bytes, hash_capacity_charge, resident_charge_on, with_resident_charge,
};
mod recent;
use clock::{RecentClock, rebased_epoch};
pub(in crate::explore) use recent::SweepShape;
pub(super) use recent::{FLAT_SORT_BYTES, flat_retention_reserve};

const DEFAULT_SHARD_BITS: u32 = 10;
pub const MAX_VISITED_SHARDS: usize = 1 << 16;

pub(super) struct SeenEntry {
    id: AtomicUsize,
}

pub(in crate::explore) const UNRESERVED: usize = 1 << (usize::BITS - 2);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(UNRESERVED == 1 << 62);
const _: () = assert!(super::id_limit::MAX_IDS <= UNRESERVED);

impl SeenEntry {
    pub(super) fn with_id(id: usize) -> Self {
        debug_assert!(id < UNRESERVED);
        Self {
            id: AtomicUsize::new(id | UNRESERVED),
        }
    }

    pub fn id(&self) -> Option<usize> {
        let id = self.id.load(Ordering::Relaxed);
        (id < usize::MAX - 1).then_some(id & !UNRESERVED)
    }
    pub fn reserve(&self) -> bool {
        let seen = self.id.load(Ordering::Relaxed);
        if seen != usize::MAX && seen < usize::MAX - 1 && seen & UNRESERVED != 0 {
            return self
                .id
                .compare_exchange(
                    seen,
                    seen & !UNRESERVED,
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                )
                .is_ok();
        }
        self.id
            .compare_exchange(
                usize::MAX,
                usize::MAX - 1,
                Ordering::Relaxed,
                Ordering::Relaxed,
            )
            .is_ok()
    }

    pub fn assign(&self, id: usize) {
        self.id.store(id, Ordering::Relaxed);
    }
}

struct Slot {
    key: Option<EncodedState>,
    claim: Option<Arc<SeenEntry>>,
    recent: RecentKind,
    epoch: u8,
}

pub(super) const NO_ID: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RecentKind {
    Pinned(u32),
    Cached,
    Wait { token: u64, position: u32, t: u32 },
    PendingNew { token: u64, position: u32, t: u32 },
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum RecentAdmission {
    Seen,
    Duplicate,
    Candidate(u64),
    PendingNew(u64),
}

impl Slot {
    fn claim(&self) -> &Arc<SeenEntry> {
        self.claim.as_ref().expect("a pre-move slot has a claim")
    }
}

pub(super) struct Visited {
    exact: bool,
    entry_lookup: bool,
    spill_io: AtomicBool,
    pub(super) diag: bool,
    pub(super) disk_compares: AtomicU64,
    pub(super) disk_compare_ns: AtomicU64,
    shard_bits: u32,
    shards: Vec<Mutex<VisitedShard>>,
    shard_bytes: Vec<AtomicUsize>,
    shard_bytes_total: AtomicUsize,
    recent_slab_bytes: AtomicUsize,
    recent_slab_keys: AtomicUsize,
    recent_slabs: Mutex<std::collections::HashSet<usize>>,
    recent_growth_entries: AtomicUsize,
    recent_growth_bytes: AtomicUsize,
    recent_sweep_reserved: AtomicUsize,
    recent_run_bytes: AtomicUsize,
    confirm_live_bytes: AtomicUsize,
    phase_b_live_bytes: AtomicUsize,
    pool_live_bytes: AtomicUsize,
    level_live_bytes: AtomicUsize,
    recent_clock: RecentClock,
    disk: OnceLock<StateTable>,
    flat: Option<flat::FlatSeen>,
    pub(super) longest_key: Arc<LongestKey>,
    pub(super) sweep_history: SweepHistory,
}

#[derive(Default)]
pub(super) struct SweepHistory(Mutex<Option<usize>>);

impl SweepHistory {
    pub(super) fn swap(&self, total: usize) -> Option<usize> {
        self.0.lock_any().replace(total)
    }
}

#[derive(Default)]
struct VisitedShard {
    primary: HashMap<Fingerprint, Slot>,
    collisions: HashMap<Fingerprint, Vec<Slot>>,
    key_bytes: usize,
    collision_entries: usize,
    collision_capacity: usize,
    claimless: usize,
}

impl VisitedShard {
    fn estimated_bytes(&self) -> usize {
        let claim_block = std::mem::size_of::<SeenEntry>() + 2 * std::mem::size_of::<usize>();
        self.key_bytes
            .saturating_add(
                self.primary
                    .len()
                    .saturating_add(self.collision_entries)
                    .saturating_sub(self.claimless)
                    .saturating_mul(claim_block),
            )
            .saturating_add(hash_capacity_charge::<(Fingerprint, Slot)>(
                self.primary.capacity(),
            ))
            .saturating_add(hash_capacity_charge::<(Fingerprint, Vec<Slot>)>(
                self.collisions.capacity(),
            ))
            .saturating_add(
                self.collision_capacity
                    .saturating_mul(std::mem::size_of::<Slot>()),
            )
    }
}

impl Visited {
    #[cfg(test)]
    pub(super) fn new(_workers: usize, exact: bool) -> Self {
        Self::with_shards(None, exact)
    }

    pub(super) fn with_shards(shards: Option<usize>, exact: bool) -> Self {
        Self::build(shards, exact, None)
    }

    #[cfg(test)]
    pub(super) fn flat(shards: Option<usize>) -> Self {
        Self::flat_layout(shards, true)
    }

    pub(super) fn flat_layout(shards: Option<usize>, dense: bool) -> Self {
        Self::build(shards, false, Some(dense))
    }

    fn build(shards: Option<usize>, exact: bool, flat: Option<bool>) -> Self {
        let shard_bits = shards.map_or(DEFAULT_SHARD_BITS, |count| {
            assert!(count.is_power_of_two() && count <= MAX_VISITED_SHARDS);
            count.trailing_zeros()
        });
        let count = if flat.is_some() {
            0
        } else {
            1usize << shard_bits
        };
        Self {
            exact,
            entry_lookup: true,
            spill_io: AtomicBool::new(true),
            diag: crate::observe::engine_log_on(),
            disk_compares: AtomicU64::new(0),
            disk_compare_ns: AtomicU64::new(0),
            shard_bits,
            shards: (0..count)
                .map(|_| Mutex::new(VisitedShard::default()))
                .collect(),
            shard_bytes: (0..count).map(|_| AtomicUsize::new(0)).collect(),
            shard_bytes_total: AtomicUsize::new(0),
            recent_slab_bytes: AtomicUsize::new(0),
            recent_slab_keys: AtomicUsize::new(0),
            recent_slabs: Mutex::new(std::collections::HashSet::new()),
            recent_growth_entries: AtomicUsize::new(0),
            recent_growth_bytes: AtomicUsize::new(0),
            recent_sweep_reserved: AtomicUsize::new(0),
            recent_run_bytes: AtomicUsize::new(0),
            confirm_live_bytes: AtomicUsize::new(0),
            phase_b_live_bytes: AtomicUsize::new(0),
            pool_live_bytes: AtomicUsize::new(0),
            level_live_bytes: AtomicUsize::new(0),
            recent_clock: RecentClock::new(),
            disk: OnceLock::new(),
            flat: flat.map(|dense| flat::FlatSeen::with_layout(shard_bits, dense)),
            longest_key: Arc::default(),
            sweep_history: SweepHistory::default(),
        }
    }

    pub(super) fn is_flat(&self) -> bool {
        self.flat.is_some()
    }

    pub(super) fn insert_flat(
        &self,
        key: &EncodedState,
        known: Option<Fingerprint>,
    ) -> (Fingerprint, bool) {
        let fp = known.unwrap_or_else(|| self.key_fingerprint(key));
        self.longest_key.note(key);
        let flat = self.flat.as_ref().expect("a flat seen set");
        (fp, flat.insert(fp))
    }

    pub(super) fn enable_flat_ids(&mut self) {
        self.flat = self.flat.take().map(flat::FlatSeen::with_ids);
    }

    pub(super) fn insert_flat_with_id(
        &self,
        key: &EncodedState,
        known: Option<Fingerprint>,
        take_id: &dyn Fn() -> Option<usize>,
    ) -> (Fingerprint, Option<(bool, u32)>) {
        let fp = known.unwrap_or_else(|| self.key_fingerprint(key));
        self.longest_key.note(key);
        (fp, self.flat_insert_with_id(fp, take_id))
    }

    pub(super) fn flat_ids_list(&self) -> Vec<(Fingerprint, u32)> {
        self.flat.as_ref().expect("a flat seen set").ids_list()
    }

    fn shard_index(&self, fp: Fingerprint) -> usize {
        fp.0.checked_shr(64 - self.shard_bits).unwrap_or(0) as usize
    }

    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    pub(super) fn close_disk(&mut self) {
        self.disk.take();
    }

    pub(super) fn set_entry_lookup(&mut self, enabled: bool) {
        self.entry_lookup = enabled;
    }

    pub(super) fn set_spill_io(&self, enabled: bool) {
        self.spill_io.store(enabled, Ordering::Relaxed);
    }

    #[cfg(test)]
    pub(super) fn spill(&self, states: &StateTable) {
        self.spill_until(states, &|| false);
    }

    pub(super) fn spill_until(&self, states: &StateTable, stop: &dyn Fn() -> bool) {
        if self.is_flat() {
            return;
        }
        self.disk.get_or_init(|| states.disk_reader());
        let stored_count = states.len();
        for (index, shard) in self.shards.iter().enumerate() {
            if stop() {
                break;
            }
            let mut shard = shard.lock_any();
            let VisitedShard {
                primary,
                collisions,
                key_bytes,
                ..
            } = &mut *shard;
            for slot in primary
                .values_mut()
                .chain(collisions.values_mut().flatten())
            {
                if slot.claim().id().is_some_and(|id| id < stored_count) {
                    *key_bytes -= slot.key.take().map_or(0, |key| key.allocated_bytes());
                }
            }
            self.set_shard_bytes(index, shard.estimated_bytes());
        }
    }

    pub(super) fn estimated_parts(&self) -> Vec<(&'static str, usize)> {
        let mut parts = vec![
            ("old_table", self.old_table_bytes()),
            (
                "recent_slabs",
                hash_capacity_charge::<usize>(self.recent_slabs.lock_any().capacity()),
            ),
            (
                "recent_sweep_reserved",
                self.recent_sweep_reserved.load(Ordering::Relaxed),
            ),
            ("recent_runs", self.recent_run_bytes.load(Ordering::Relaxed)),
            (
                "confirm_live",
                self.confirm_live_bytes.load(Ordering::Relaxed),
            ),
            (
                "phase_b_live",
                self.phase_b_live_bytes.load(Ordering::Relaxed),
            ),
            ("pool_live", self.pool_live_bytes.load(Ordering::Relaxed)),
            ("level_live", self.level_live_bytes.load(Ordering::Relaxed)),
            (
                "key_cache",
                self.longest_key
                    .parts()
                    .map_or(0, |parts| parts.cache_bytes()),
            ),
        ];
        if let Some(flat) = &self.flat {
            parts.extend(flat.estimated_parts());
        }
        parts
    }

    pub(super) fn old_table_allocated_bytes(&self) -> usize {
        with_resident_charge(|| {
            self.shards
                .iter()
                .map(|shard| shard.lock_any().estimated_bytes())
                .fold(0usize, usize::saturating_add)
        })
    }

    pub(super) fn recent_scan(&self) -> Option<(usize, usize, usize, usize)> {
        self.flat.as_ref().map(flat::FlatSeen::recent_scan)
    }

    pub(super) fn estimated_bytes(&self) -> usize {
        self.old_table_bytes()
            .saturating_add(hash_capacity_charge::<usize>(
                self.recent_slabs.lock_any().capacity(),
            ))
            .saturating_add(self.recent_sweep_reserved.load(Ordering::Relaxed))
            .saturating_add(self.recent_run_bytes.load(Ordering::Relaxed))
            .saturating_add(self.confirm_live_bytes.load(Ordering::Relaxed))
            .saturating_add(self.phase_b_live_bytes.load(Ordering::Relaxed))
            .saturating_add(self.pool_live_bytes.load(Ordering::Relaxed))
            .saturating_add(self.level_live_bytes.load(Ordering::Relaxed))
            .saturating_add(
                self.longest_key
                    .parts()
                    .map_or(0, |parts| parts.cache_bytes()),
            )
            .saturating_add(
                self.flat
                    .as_ref()
                    .map_or(0, flat::FlatSeen::estimated_bytes),
            )
    }

    pub(super) fn old_table_bytes(&self) -> usize {
        self.shard_bytes_total.load(Ordering::Relaxed)
    }

    fn set_shard_bytes(&self, index: usize, bytes: usize) {
        let before = self.shard_bytes[index].swap(bytes, Ordering::Relaxed);
        if bytes >= before {
            self.shard_bytes_total
                .fetch_add(bytes - before, Ordering::Relaxed);
        } else {
            self.shard_bytes_total
                .fetch_sub(before - bytes, Ordering::Relaxed);
        }
    }

    pub(super) fn fixed_memory_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            .saturating_add(
                self.shards
                    .capacity()
                    .saturating_mul(std::mem::size_of::<Mutex<VisitedShard>>()),
            )
            .saturating_add(
                self.shard_bytes
                    .capacity()
                    .saturating_mul(std::mem::size_of::<AtomicUsize>()),
            )
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod reservation_tests;
