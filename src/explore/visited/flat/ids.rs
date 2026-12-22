use super::*;
use crate::explore::worker_panic::LockAny;

impl FlatSeen {
    pub(in crate::explore::visited) fn with_ids(mut self) -> Self {
        self.ids = true;
        self
    }

    pub(in crate::explore::visited) fn insert_with_id(
        &self,
        fp: Fingerprint,
        take_id: &dyn Fn() -> Option<usize>,
    ) -> Option<(bool, u32)> {
        debug_assert!(self.ids);
        let mut shard = self.shard(fp).lock_any();
        let slot = [fp.0, fp.1];
        if slot == EMPTY {
            if shard.zero {
                return Some((false, shard.zero_id));
            }
            let id = take_id()? as u32;
            shard.zero = true;
            shard.zero_id = id;
            self.members.fetch_add(1, Ordering::Relaxed);
            return Some((true, id));
        }
        if shard.table.cap == 0 {
            self.grow(&mut shard);
        }
        let Err(mut position) = shard.table.probe(slot) else {
            let found = shard.table.probe(slot).unwrap();
            return Some((false, shard.table.id_at(found)));
        };
        let id = take_id()? as u32;
        if shard.len >= load_limit(shard.table.cap, self.dense) {
            self.grow(&mut shard);
            position = shard.table.probe(slot).unwrap_err();
        }
        shard.table.slots_mut()[position] = slot;
        shard.table.set_id(position, id);
        shard.len += 1;
        self.members.fetch_add(1, Ordering::Relaxed);
        Some((true, id))
    }

    pub(in crate::explore::visited) fn set_id(&self, fp: Fingerprint, id: u32) {
        let mut shard = self.shard(fp).lock_any();
        let slot = [fp.0, fp.1];
        if slot == EMPTY {
            assert!(shard.zero, "set_id of a state that is not in the table");
            shard.zero_id = id;
            return;
        }
        let position = shard
            .table
            .probe(slot)
            .expect("set_id of a state that is not in the table");
        shard.table.set_id(position, id);
    }

    pub(in crate::explore::visited) fn ids_list(&self) -> Vec<(Fingerprint, u32)> {
        let count: usize = self
            .shards
            .iter()
            .map(|shard| {
                let shard = shard.0.lock_any();
                let stored = if shard.table.has_ids() {
                    shard
                        .table
                        .slots()
                        .iter()
                        .filter(|&&slot| slot != EMPTY)
                        .count()
                } else {
                    0
                };
                usize::from(shard.zero) + stored
            })
            .sum();
        let mut list = Vec::with_capacity(count);
        for shard in self.shards.iter() {
            let shard = shard.0.lock_any();
            if shard.zero {
                list.push((Fingerprint(0, 0), shard.zero_id));
            }
            if shard.table.has_ids() {
                for (at, &[hi, lo]) in shard.table.slots().iter().enumerate() {
                    if [hi, lo] != EMPTY {
                        list.push((Fingerprint(hi, lo), shard.table.id_at(at)));
                    }
                }
            }
        }
        list.sort_unstable_by_key(|&(_, id)| id);
        list
    }
}
