use super::*;
use crate::explore::worker_panic::LockAny;

pub(in crate::explore) const FLAT_SORT_BYTES: usize = 1 << 20;
const RETAIN_PER_SHARD: usize = 4096;
type Survivor = (Fingerprint, RecentKind, u8);

pub(in crate::explore) fn flat_retention_reserve() -> usize {
    RETAIN_PER_SHARD * std::mem::size_of::<Survivor>()
        + (2 * RETAIN_PER_SHARD) * std::mem::size_of::<Slot>()
        + hash_capacity_charge::<(Fingerprint, (RecentKind, u8))>(2 * RETAIN_PER_SHARD)
}

impl FlatSeen {
    #[cfg(test)]
    pub(in crate::explore::visited) fn retain_after_sweep(
        &self,
        now: u8,
        cap: usize,
        cache: bool,
    ) -> Result<(), String> {
        self.retain_bounded(now, cap, cache, &mut |_, _, _| {})
    }

    pub(in crate::explore::visited) fn retain_bounded(
        &self,
        now: u8,
        cap: usize,
        cache: bool,
        observe: &mut dyn FnMut(usize, usize, usize),
    ) -> Result<(), String> {
        let eligible = |kind| cache || matches!(kind, RecentKind::Wait { .. });
        let age_of = |stamp| now.saturating_sub(stamp).min(40) as usize;
        let mut counts = [0usize; 41];
        for shard in &self.shards {
            let shard = shard.0.lock_any();
            for (kind, stamp) in shard.recent.values() {
                if eligible(*kind) {
                    counts[age_of(*stamp)] += 1;
                }
            }
        }
        let target = (cap / 2).min(counts.iter().copied().sum());
        let (threshold, mut ties) = cutoff(&counts, target);
        let mut keep = Vec::new();
        let per_shard = target.min(RETAIN_PER_SHARD);
        keep.try_reserve_exact(per_shard)
            .map_err(|e| format!("seen sweep survivor buffer allocation failed: {e}"))?;
        let scratch = keep.capacity() * std::mem::size_of::<Survivor>();
        for shard in &self.shards {
            let mut shard = shard.0.lock_any();
            keep.clear();
            let mut selected = [0usize; 41];
            let visit = |each: &mut dyn FnMut(Fingerprint)| {
                if shard.zero {
                    each(Fingerprint(0, 0));
                }
                for &[hi, lo] in shard.table.slots() {
                    if [hi, lo] != EMPTY {
                        each(Fingerprint(hi, lo));
                    }
                }
            };
            for (kind, stamp) in shard.recent.values() {
                if eligible(*kind) {
                    let a = age_of(*stamp);
                    if a <= threshold {
                        selected[a] += 1;
                    }
                }
            }
            selected[threshold] = selected[threshold].min(ties);
            ties -= selected[threshold];
            let (local_age, mut local_ties) =
                cutoff(&selected, per_shard.min(selected.iter().sum()));
            let mut choose = |fp: Fingerprint| {
                if let Some((kind, stamp)) = shard.recent.get(&fp).copied() {
                    if !eligible(kind) {
                        return;
                    }
                    let a = age_of(stamp);
                    let selected = a < local_age || (a == local_age && local_ties > 0);
                    if selected {
                        if a == local_age {
                            local_ties -= 1;
                        }
                        let kind = if matches!(kind, RecentKind::Pinned(_)) {
                            RecentKind::Cached
                        } else {
                            kind
                        };
                        keep.push((fp, kind, stamp));
                    }
                }
            };
            visit(&mut choose);
            let nonzero = keep
                .iter()
                .filter(|(fp, _, _)| *fp != Fingerprint(0, 0))
                .count();
            let mut capacity = MIN_SLOTS;
            while nonzero > load_limit(capacity, self.dense) {
                capacity = next_cap(capacity, shard.seed, self.dense)
                    .ok_or_else(|| "seen sweep flat table capacity overflow".to_string())?;
            }
            let mut table = if nonzero == 0 {
                Table::NONE
            } else {
                Table::try_empty(capacity, self.dense, self.ids)?
            };
            let mut metadata = HashMap::default();
            metadata
                .try_reserve(keep.len())
                .map_err(|e| format!("seen sweep metadata allocation failed: {e}"))?;
            let mut zero = false;
            for &(fp, kind, stamp) in &keep {
                let slot = [fp.0, fp.1];
                if slot == EMPTY {
                    zero = true;
                } else {
                    let at = table.probe(slot).unwrap_err();
                    table.slots_mut()[at] = slot;
                    if self.ids {
                        let from = shard.table.probe(slot).expect(
                            "a survivor of the sweep is a member of the table it was chosen from",
                        );
                        table.set_id(at, shard.table.id_at(from));
                    }
                }
                metadata.insert(fp, (kind, stamp));
            }
            let per_slot = std::mem::size_of::<Slot>()
                + if self.ids {
                    std::mem::size_of::<u32>()
                } else {
                    0
                };
            let old = shard.table.cap * per_slot;
            let new = table.cap * per_slot;
            let meta_bytes = |capacity: usize| {
                if capacity == 0 {
                    return 0;
                }
                type Entry = (Fingerprint, (RecentKind, u8));
                let buckets = (capacity + 1).next_power_of_two();
                (buckets * std::mem::size_of::<Entry>()).next_multiple_of(16) + buckets + 16
            };
            observe(
                scratch,
                old + meta_bytes(shard.recent.capacity()),
                new + meta_bytes(metadata.capacity()),
            );
            if new >= old {
                self.table_bytes.fetch_add(new - old, Ordering::Relaxed);
            } else {
                self.table_bytes.fetch_sub(old - new, Ordering::Relaxed);
            }
            let (mut old_waits, mut old_cached) = (0, 0);
            for (kind, _) in shard.recent.values() {
                let (w, c) = class(*kind);
                old_waits += w;
                old_cached += c;
            }
            let (mut new_waits, mut new_cached) = (0, 0);
            for (kind, _) in metadata.values() {
                let (w, c) = class(*kind);
                new_waits += w;
                new_cached += c;
            }
            bump(&self.waits, old_waits, new_waits);
            bump(&self.cached, old_cached, new_cached);
            bump(
                &self.recent_charge,
                recent_map_charge(shard.recent.capacity()),
                recent_map_charge(metadata.capacity()),
            );
            bump(
                &self.members,
                shard.len + usize::from(shard.zero),
                nonzero + usize::from(zero),
            );
            shard.table = table;
            shard.len = nonzero;
            if !zero {
                shard.zero_id = 0;
            }
            shard.zero = zero;
            shard.recent = metadata;
        }
        Ok(())
    }

    pub(in crate::explore::visited) fn sweep_sort(&self, partitions: &mut [u64; 256]) {
        for shard in &self.shards {
            let shard = shard.0.lock_any();
            if shard.zero
                && !matches!(
                    shard.recent.get(&Fingerprint(0, 0)),
                    Some((RecentKind::Cached | RecentKind::Wait { .. }, _))
                )
            {
                partitions[0] += 1;
            }
            for slot in shard.table.slots() {
                if *slot != EMPTY
                    && !matches!(
                        shard.recent.get(&Fingerprint(slot[0], slot[1])),
                        Some((RecentKind::Cached | RecentKind::Wait { .. }, _))
                    )
                {
                    partitions[(slot[0] >> 56) as usize] += 1;
                }
            }
        }
    }

    #[cfg(test)]
    pub(in crate::explore::visited) fn sweep_each(
        &self,
        each: &mut dyn FnMut(Fingerprint) -> Result<(), String>,
    ) -> Result<(), String> {
        self.sweep_bounded(FLAT_SORT_BYTES, &mut |_| {}, &mut || false, each)
    }

    pub(in crate::explore::visited) fn sweep_bounded(
        &self,
        bytes: usize,
        observe: &mut dyn FnMut(usize),
        stopped: &mut dyn FnMut() -> bool,
        each: &mut dyn FnMut(Fingerprint) -> Result<(), String>,
    ) -> Result<(), String> {
        let mut chunk = Vec::new();
        let limit = bytes / std::mem::size_of::<u128>();
        if limit == 0 {
            return Err("seen sweep sort buffer cannot hold a fingerprint".into());
        }
        chunk
            .try_reserve_exact(limit)
            .map_err(|e| format!("seen sweep sort buffer allocation failed: {e}"))?;
        observe(chunk.capacity() * std::mem::size_of::<u128>());
        for shard in &self.shards {
            let shard = shard.0.lock_any();
            if shard.zero
                && !matches!(
                    shard.recent.get(&Fingerprint(0, 0)),
                    Some((RecentKind::Cached | RecentKind::Wait { .. }, _))
                )
            {
                each(Fingerprint(0, 0))?;
            }
            sweep_ranges(&shard, &mut chunk, limit, stopped, each)?;
        }
        Ok(())
    }

    pub(in crate::explore::visited) fn release_recent(&self) {
        for shard in &self.shards {
            let mut shard = shard.0.lock_any();
            *shard = Shard {
                table: Table::NONE,
                len: 0,
                seed: shard.seed,
                zero: false,
                zero_id: 0,
                recent: HashMap::default(),
            };
        }
        self.table_bytes.store(0, Ordering::Relaxed);
        for counter in [
            &self.members,
            &self.waits,
            &self.cached,
            &self.recent_charge,
        ] {
            counter.store(0, Ordering::Relaxed);
        }
    }
}

fn cutoff(counts: &[usize; 41], mut left: usize) -> (usize, usize) {
    for (age, &count) in counts.iter().enumerate() {
        if left <= count {
            return (age, left);
        }
        left -= count;
    }
    unreachable!("the requested population exceeds the histogram")
}

fn sweep_ranges(
    shard: &Shard,
    chunk: &mut Vec<u128>,
    limit: usize,
    stopped: &mut dyn FnMut() -> bool,
    each: &mut dyn FnMut(Fingerprint) -> Result<(), String>,
) -> Result<(), String> {
    let mut pending = [(0, 0); u128::BITS as usize];
    let mut depth = 0;
    let (mut lower, mut upper) = (0, u128::MAX);
    loop {
        chunk.clear();
        let (mut min, mut max) = (u128::MAX, 0);
        let mut overflow = false;
        for (at, &[hi, lo]) in shard.table.slots().iter().enumerate() {
            if at.is_multiple_of(1 << 16) && stopped() {
                return Err("seen sweep stopped".into());
            }
            if [hi, lo] == EMPTY {
                continue;
            }
            let word = (u128::from(hi) << 64) | u128::from(lo);
            if word < lower
                || word > upper
                || matches!(
                    shard.recent.get(&Fingerprint(hi, lo)),
                    Some((RecentKind::Cached | RecentKind::Wait { .. }, _))
                )
            {
                continue;
            }
            min = min.min(word);
            max = max.max(word);
            if chunk.len() < limit {
                chunk.push(word);
            } else {
                overflow = true;
            }
        }
        if overflow {
            let bit = (min ^ max).leading_zeros();
            if bit == u128::BITS || depth == pending.len() {
                return Err("seen sweep found duplicate flat fingerprints".into());
            }
            let mask = (u128::MAX >> 1) >> bit;
            let split = max & !mask;
            pending[depth] = (split, max);
            depth += 1;
            lower = min;
            upper = split - 1;
            continue;
        }
        chunk.sort_unstable();
        for &word in chunk.iter() {
            each(Fingerprint((word >> 64) as u64, word as u64))?;
        }
        if depth == 0 {
            return Ok(());
        }
        depth -= 1;
        (lower, upper) = pending[depth];
    }
}

impl FlatSeen {
    pub(in crate::explore::visited) fn sweep_ids_bounded(
        &self,
        bytes: usize,
        observe: &mut dyn FnMut(usize),
        stopped: &mut dyn FnMut() -> bool,
        each: &mut dyn FnMut(Fingerprint, u32) -> Result<(), String>,
    ) -> Result<(), String> {
        let mut chunk = Vec::new();
        let limit = bytes / std::mem::size_of::<(u128, u32)>();
        if limit == 0 {
            return Err("seen sweep sort buffer cannot hold a fingerprint".into());
        }
        chunk
            .try_reserve_exact(limit)
            .map_err(|e| format!("seen sweep sort buffer allocation failed: {e}"))?;
        observe(chunk.capacity() * std::mem::size_of::<(u128, u32)>());
        for shard in &self.shards {
            let shard = shard.0.lock_any();
            if shard.zero
                && !matches!(
                    shard.recent.get(&Fingerprint(0, 0)),
                    Some((RecentKind::Cached | RecentKind::Wait { .. }, _))
                )
            {
                each(Fingerprint(0, 0), pinned_or_none(&shard, Fingerprint(0, 0)))?;
            }
            sweep_ranges_ids(&shard, &mut chunk, limit, stopped, each)?;
        }
        Ok(())
    }
}

fn pinned_or_none(shard: &Shard, fp: Fingerprint) -> u32 {
    match shard.recent.get(&fp) {
        Some((RecentKind::Pinned(id), _)) => *id,
        _ => NO_ID,
    }
}

fn sweep_ranges_ids(
    shard: &Shard,
    chunk: &mut Vec<(u128, u32)>,
    limit: usize,
    stopped: &mut dyn FnMut() -> bool,
    each: &mut dyn FnMut(Fingerprint, u32) -> Result<(), String>,
) -> Result<(), String> {
    let mut pending = [(0, 0); u128::BITS as usize];
    let mut depth = 0;
    let (mut lower, mut upper) = (0, u128::MAX);
    loop {
        chunk.clear();
        let (mut min, mut max) = (u128::MAX, 0);
        let mut overflow = false;
        for (at, &[hi, lo]) in shard.table.slots().iter().enumerate() {
            if at.is_multiple_of(1 << 16) && stopped() {
                return Err("seen sweep stopped".into());
            }
            if [hi, lo] == EMPTY {
                continue;
            }
            let word = (u128::from(hi) << 64) | u128::from(lo);
            if word < lower
                || word > upper
                || matches!(
                    shard.recent.get(&Fingerprint(hi, lo)),
                    Some((RecentKind::Cached | RecentKind::Wait { .. }, _))
                )
            {
                continue;
            }
            min = min.min(word);
            max = max.max(word);
            if chunk.len() < limit {
                chunk.push((word, pinned_or_none(shard, Fingerprint(hi, lo))));
            } else {
                overflow = true;
            }
        }
        if overflow {
            let bit = (min ^ max).leading_zeros();
            if bit == u128::BITS || depth == pending.len() {
                return Err("seen sweep found duplicate flat fingerprints".into());
            }
            let mask = (u128::MAX >> 1) >> bit;
            let split = max & !mask;
            pending[depth] = (split, max);
            depth += 1;
            lower = min;
            upper = split - 1;
            continue;
        }
        chunk.sort_unstable();
        for &(word, id) in chunk.iter() {
            each(Fingerprint((word >> 64) as u64, word as u64), id)?;
        }
        if depth == 0 {
            return Ok(());
        }
        depth -= 1;
        (lower, upper) = pending[depth];
    }
}
