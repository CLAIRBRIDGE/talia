use super::*;
use crate::explore::worker_panic::LockAny;

mod grow;
mod ids;
mod pending;
mod retention;
pub(in crate::explore) use retention::{FLAT_SORT_BYTES, flat_retention_reserve};

mod table;
#[cfg(test)]
use table::BUCKET_SLOTS;
use table::{DENSE_GROWTH_DIVISOR, EMPTY, MIN_SLOTS, Slot, Table, load_limit, next_cap, seed_cap};

struct Shard {
    table: Table,
    len: usize,
    seed: usize,
    zero: bool,
    zero_id: u32,
    recent: HashMap<Fingerprint, (RecentKind, u8)>,
}

#[repr(align(64))]
struct Padded(Mutex<Shard>);

pub(super) const SHARD_BYTES: usize = std::mem::size_of::<Padded>();

pub(super) struct FlatSeen {
    shard_bits: u32,
    dense: bool,
    ids: bool,
    shards: Box<[Padded]>,
    table_bytes: AtomicUsize,
    members: AtomicUsize,
    waits: AtomicUsize,
    cached: AtomicUsize,
    recent_charge: AtomicUsize,
    recent_growth: AtomicUsize,
}

fn class(kind: RecentKind) -> (usize, usize) {
    match kind {
        RecentKind::Wait { .. } | RecentKind::PendingNew { .. } => (1, 0),
        RecentKind::Cached => (0, 1),
        RecentKind::Pinned(_) => (0, 0),
    }
}

fn bump(counter: &AtomicUsize, from: usize, to: usize) {
    if to >= from {
        counter.fetch_add(to - from, Ordering::Relaxed);
    } else {
        counter.fetch_sub(from - to, Ordering::Relaxed);
    }
}

fn recent_map_charge(capacity: usize) -> usize {
    hash_capacity_charge::<(Fingerprint, (RecentKind, u8))>(capacity)
}

impl FlatSeen {
    #[cfg(test)]
    pub(super) fn new(shard_bits: u32) -> Self {
        Self::with_layout(shard_bits, true)
    }

    pub(super) fn with_layout(shard_bits: u32, dense: bool) -> Self {
        Self {
            shard_bits,
            dense,
            ids: false,
            shards: (0..1usize << shard_bits)
                .map(|index| {
                    Padded(Mutex::new(Shard {
                        table: Table::NONE,
                        len: 0,
                        seed: seed_cap(index, dense),
                        zero: false,
                        zero_id: 0,
                        recent: HashMap::default(),
                    }))
                })
                .collect(),
            table_bytes: AtomicUsize::new(0),
            members: AtomicUsize::new(0),
            waits: AtomicUsize::new(0),
            cached: AtomicUsize::new(0),
            recent_charge: AtomicUsize::new(0),
            recent_growth: AtomicUsize::new(0),
        }
    }

    fn shard(&self, fp: Fingerprint) -> &Mutex<Shard> {
        &self.shards[fp.0.checked_shr(64 - self.shard_bits).unwrap_or(0) as usize].0
    }

    pub(super) fn insert(&self, fp: Fingerprint) -> bool {
        let mut shard = self.shard(fp).lock_any();
        let slot = [fp.0, fp.1];
        if slot == EMPTY {
            let added = !std::mem::replace(&mut shard.zero, true);
            self.members
                .fetch_add(usize::from(added), Ordering::Relaxed);
            return added;
        }
        if shard.table.cap == 0 {
            self.grow(&mut shard);
        }
        let Err(mut position) = shard.table.probe(slot) else {
            return false;
        };
        if shard.len >= load_limit(shard.table.cap, self.dense) {
            self.grow(&mut shard);
            position = shard.table.probe(slot).unwrap_err();
        }
        shard.table.slots_mut()[position] = slot;
        shard.len += 1;
        self.members.fetch_add(1, Ordering::Relaxed);
        true
    }

    fn recent_set(&self, shard: &mut Shard, fp: Fingerprint, value: (RecentKind, u8)) {
        let before = shard.recent.capacity();
        let old = shard.recent.insert(fp, value);
        let (old_waits, old_cached) = old.map_or((0, 0), |(kind, _)| class(kind));
        let (waits, cached) = class(value.0);
        bump(&self.waits, old_waits, waits);
        bump(&self.cached, old_cached, cached);
        let after = shard.recent.capacity();
        if after != before {
            bump(
                &self.recent_charge,
                recent_map_charge(before),
                recent_map_charge(after),
            );
        }
    }

    #[cfg(test)]
    pub(super) fn contains(&self, fp: Fingerprint) -> bool {
        let shard = self.shard(fp).lock_any();
        let slot = [fp.0, fp.1];
        if slot == EMPTY {
            return shard.zero;
        }
        shard.table.cap > 0 && shard.table.probe(slot).is_ok()
    }

    pub(super) fn recent_holds(&self, fp: Fingerprint, clock: &RecentClock) -> bool {
        let mut shard = self.shard(fp).lock_any();
        if let Some((kind, stamp)) = shard.recent.get_mut(&fp) {
            *stamp = clock.epoch();
            if matches!(
                kind,
                RecentKind::Wait { .. } | RecentKind::PendingNew { .. }
            ) {
                return false;
            }
        }
        let slot = [fp.0, fp.1];
        if slot == EMPTY {
            shard.zero
        } else {
            shard.table.cap > 0 && shard.table.probe(slot).is_ok()
        }
    }

    pub(super) fn recent_admit(
        &self,
        fp: Fingerprint,
        position: u32,
        t: u32,
        token: &dyn Fn() -> Result<u64, String>,
        clock: &RecentClock,
        pending: Option<&mut u64>,
    ) -> Result<RecentAdmission, String> {
        self.admit_claim(fp, (position, t), token, clock, pending, false)
    }

    pub(super) fn admit_claim(
        &self,
        fp: Fingerprint,
        (position, t): (u32, u32),
        token: &dyn Fn() -> Result<u64, String>,
        clock: &RecentClock,
        pending: Option<&mut u64>,
        absent: bool,
    ) -> Result<RecentAdmission, String> {
        let mut shard = self.shard(fp).lock_any();
        if let Some((kind, stamp)) = shard.recent.get_mut(&fp) {
            *stamp = clock.epoch();
            match *kind {
                RecentKind::Pinned(_) | RecentKind::Cached => return Ok(RecentAdmission::Seen),
                RecentKind::PendingNew {
                    token,
                    position: p,
                    t: old_t,
                } => {
                    if token != u64::MAX && (position, t) < (p, old_t) {
                        *kind = RecentKind::PendingNew { token, position, t };
                    }
                    return Ok(RecentAdmission::Duplicate);
                }
                RecentKind::Wait {
                    position: p,
                    t: old_t,
                    ..
                } if (p, old_t) <= (position, t) => return Ok(RecentAdmission::Duplicate),
                RecentKind::Wait { .. } => {}
            }
        } else {
            let slot = [fp.0, fp.1];
            let exists = if slot == EMPTY {
                shard.zero
            } else {
                shard.table.cap > 0 && shard.table.probe(slot).is_ok()
            };
            if exists {
                return Ok(RecentAdmission::Seen);
            }
        }
        let replacing = shard.recent.contains_key(&fp);
        let token = token()?;
        let slot = [fp.0, fp.1];
        if slot == EMPTY {
            let added = !std::mem::replace(&mut shard.zero, true);
            self.members
                .fetch_add(usize::from(added), Ordering::Relaxed);
        } else {
            if shard.table.cap == 0 {
                self.grow(&mut shard);
            }
            if let Err(mut at) = shard.table.probe(slot) {
                if shard.len >= load_limit(shard.table.cap, self.dense) {
                    self.grow(&mut shard);
                    at = shard.table.probe(slot).unwrap_err();
                }
                shard.table.slots_mut()[at] = slot;
                shard.len += 1;
                self.members.fetch_add(1, Ordering::Relaxed);
            }
        }
        if !replacing {
            if let Some(pending) = pending {
                clock.note_buffered(pending);
            } else {
                clock.note();
            }
        }
        let (kind, admission) = if absent {
            (
                RecentKind::PendingNew { token, position, t },
                RecentAdmission::PendingNew(token),
            )
        } else {
            (
                RecentKind::Wait { token, position, t },
                RecentAdmission::Candidate(token),
            )
        };
        self.recent_set(&mut shard, fp, (kind, clock.epoch()));
        if !replacing {
            self.recent_growth.fetch_add(1, Ordering::Relaxed);
        }
        Ok(admission)
    }

    pub(super) fn finish_pending_new(
        &self,
        fp: Fingerprint,
        ticket: u64,
    ) -> Result<(u32, u32), String> {
        let mut shard = self.shard(fp).lock_any();
        if let Some((kind, _)) = shard.recent.get_mut(&fp)
            && let RecentKind::PendingNew { token, position, t } = *kind
            && ticket == token
        {
            *kind = RecentKind::Wait { token, position, t };
            return Ok((position, t));
        }
        Err("pending new fingerprint has no matching publication ticket".into())
    }

    pub(super) fn recent_growth(&self) -> usize {
        self.recent_growth.load(Ordering::Relaxed)
    }

    pub(super) fn reset_recent_growth(&self) {
        self.recent_growth.store(0, Ordering::Relaxed);
    }

    pub(super) fn recent_rebase(&self, now: u8) {
        for shard in &self.shards {
            let mut shard = shard.0.lock_any();
            for (_, stamp) in shard.recent.values_mut() {
                *stamp = rebased_epoch(now, *stamp);
            }
        }
    }

    pub(super) fn recent_issue(
        &self,
        fp: Fingerprint,
        token: &dyn Fn() -> Result<u64, String>,
    ) -> Result<u64, String> {
        let _shard = self.shard(fp).lock_any();
        token()
    }

    #[cfg(test)]
    pub(super) fn recent_pin(&self, fp: Fingerprint, clock: &RecentClock) {
        self.recent_pin_id(fp, clock, NO_ID);
    }

    pub(super) fn recent_pin_id(&self, fp: Fingerprint, clock: &RecentClock, id: u32) {
        let inserted = self.insert(fp);
        if inserted {
            clock.note();
        }
        let mut shard = self.shard(fp).lock_any();
        self.recent_set(&mut shard, fp, (RecentKind::Pinned(id), clock.epoch()));
    }

    pub(super) fn recent_decide(&self, fp: Fingerprint, token: u64, seen: bool) {
        let mut shard = self.shard(fp).lock_any();
        if let Some((kind, _)) = shard.recent.get_mut(&fp)
            && matches!(*kind, RecentKind::Wait { token: current, .. } if current == token)
            && seen
        {
            *kind = RecentKind::Cached;
            self.waits.fetch_sub(1, Ordering::Relaxed);
            self.cached.fetch_add(1, Ordering::Relaxed);
        }
    }

    pub(super) fn recent_waits(&self) -> usize {
        self.waits.load(Ordering::Relaxed)
    }

    pub(super) fn recent_pinned(&self) -> usize {
        self.members
            .load(Ordering::Relaxed)
            .saturating_sub(self.waits.load(Ordering::Relaxed))
            .saturating_sub(self.cached.load(Ordering::Relaxed))
    }

    pub(super) fn load(&self) -> (usize, usize, usize) {
        let bytes = self.table_bytes.load(Ordering::Relaxed);
        (
            self.members.load(Ordering::Relaxed),
            bytes / std::mem::size_of::<Slot>(),
            bytes,
        )
    }

    pub(super) fn growth_bytes(&self, table_bytes: usize) -> usize {
        if self.dense {
            table_bytes.div_ceil(DENSE_GROWTH_DIVISOR)
        } else {
            table_bytes
        }
    }

    pub(super) fn estimated_parts(&self) -> [(&'static str, usize); 3] {
        [
            ("flat_tables", self.table_bytes.load(Ordering::Relaxed)),
            ("flat_shards", self.shards.len().saturating_mul(SHARD_BYTES)),
            ("flat_recent", self.recent_charge.load(Ordering::Relaxed)),
        ]
    }

    pub(super) fn recent_scan(&self) -> (usize, usize, usize, usize) {
        let (mut len, mut capacity, mut charge, mut allocated) = (0, 0, 0, 0);
        for shard in &self.shards {
            let shard = shard.0.lock_any();
            len += shard.recent.len();
            capacity += shard.recent.capacity();
            charge += recent_map_charge(shard.recent.capacity());
            allocated +=
                hash_allocated_bytes::<(Fingerprint, (RecentKind, u8))>(shard.recent.capacity());
        }
        (len, capacity, charge, allocated)
    }

    pub(super) fn estimated_bytes(&self) -> usize {
        self.table_bytes
            .load(Ordering::Relaxed)
            .saturating_add(self.shards.len().saturating_mul(SHARD_BYTES))
            .saturating_add(self.recent_charge.load(Ordering::Relaxed))
    }
}

#[cfg(test)]
mod test_support;

#[cfg(test)]
#[path = "flat_ids_tests.rs"]
mod ids_tests;

#[cfg(test)]
#[path = "flat_tests.rs"]
mod tests;
