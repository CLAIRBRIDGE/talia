use super::*;

impl FlatSeen {
    pub(super) fn grow(&self, shard: &mut Shard) {
        let cap = if shard.table.cap == 0 {
            MIN_SLOTS
        } else {
            next_cap(shard.table.cap, shard.seed, self.dense).expect("flat seen growth capacity")
        };
        let mut table = Table::empty_with_ids(cap, self.dense, self.ids);
        for (from, &slot) in shard.table.slots().iter().enumerate() {
            if slot != EMPTY {
                let position = table.probe(slot).unwrap_err();
                table.slots_mut()[position] = slot;
                if self.ids {
                    table.set_id(position, shard.table.id_at(from));
                }
            }
        }
        let size = std::mem::size_of::<Slot>()
            + if self.ids {
                std::mem::size_of::<u32>()
            } else {
                0
            };
        self.table_bytes
            .fetch_add((cap - shard.table.cap) * size, Ordering::Relaxed);
        shard.table = table;
    }
}
