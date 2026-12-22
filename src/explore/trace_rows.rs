use super::*;
use crate::explore::worker_panic::LockAny;
use std::path::Path;

pub(in crate::explore) const NO_INDEX: u32 = u32::MAX;

pub(in crate::explore) struct TraceRows {
    idx: FixedColumn<4>,
    chk: FixedColumn<8>,
}

pub(in crate::explore) fn row_check(row: &[u8; 16]) -> [u8; 8] {
    let mut check = [0; 8];
    check.copy_from_slice(&row[8..]);
    check
}

impl TraceRows {
    fn create(folder: &Path, direct: bool) -> Result<Self, String> {
        Ok(Self {
            idx: FixedColumn::create_for(folder.join("idx.col"), direct)?,
            chk: FixedColumn::create_for(folder.join("chk.col"), direct)?,
        })
    }

    pub(in crate::explore) fn len(&self) -> usize {
        self.chk.len().min(self.idx.len())
    }

    pub(in crate::explore) fn push(&mut self, row: &[u8; 16], index: u32) -> Result<(), String> {
        self.chk.push(row_check(row))?;
        self.idx.push(index.to_le_bytes())
    }

    pub(in crate::explore) fn index(&self, id: usize) -> Result<Option<u32>, String> {
        let row = self
            .idx
            .get(id)?
            .ok_or_else(|| format!("native state table has no state {id}"))?;
        let index = u32::from_le_bytes(row);
        Ok((index != NO_INDEX).then_some(index))
    }

    pub(in crate::explore) fn matches(&self, id: usize, row: &[u8; 16]) -> bool {
        self.chk
            .get(id)
            .is_ok_and(|check| check == Some(row_check(row)))
    }

    pub(in crate::explore) fn memory_bytes(&self) -> usize {
        self.idx
            .memory_bytes()
            .saturating_add(self.chk.memory_bytes())
    }
}

impl StateTable {
    pub(in crate::explore) fn spill_trace_until(
        &mut self,
        folder: &Path,
        stop: &dyn Fn() -> bool,
        options: &Options,
    ) -> Result<bool, String> {
        let Self::Fingerprints(rows) = &*self else {
            return Ok(true);
        };
        if stop() {
            return Ok(false);
        }
        let mut trace = TraceRows::create(folder, direct_io::wanted(options))?;
        for (index, row) in rows.iter().enumerate() {
            if index % 4096 == 0 && stop() {
                return Ok(false);
            }
            trace.push(row, NO_INDEX)?;
        }
        if stop() {
            return Ok(false);
        }
        let count = trace.len();
        *self = Self::Trace(Box::new(Mutex::new(trace)), count);
        Ok(true)
    }

    pub(in crate::explore) fn trace_index(&self, id: usize) -> Result<Option<u32>, String> {
        match self {
            Self::Trace(rows, count) if id < *count => rows.lock_any().index(id),
            Self::Trace(..) => Err(format!("native state table has no state {id}")),
            _ => Ok(None),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trace_rows_keep_the_index_and_the_low_64_bits() {
        let folder = std::env::temp_dir().join(format!(
            "talia-trace-rows-{}-{}",
            std::process::id(),
            SPILL_ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&folder).unwrap();
        let mut table = StateTable::fingerprints();
        let encoded = |n: i64| EncodedState::encode(&State(vec![Value::Int(n)]));
        for n in 0..3 {
            table.push(Row::new(&encoded(n), true)).unwrap();
        }
        let options = Options {
            disabled_optimizations: DisabledOptimizations {
                direct_io: true,
                ..Default::default()
            },
            ..Default::default()
        };
        assert!(
            table
                .spill_trace_until(&folder, &|| false, &options)
                .unwrap()
        );
        table.push_indexed(Row::new(&encoded(3), true), 7).unwrap();
        assert_eq!(table.len(), 4);
        assert_eq!(table.trace_index(1).unwrap(), None);
        assert_eq!(table.trace_index(3).unwrap(), Some(7));
        assert!(table.matches_fingerprint(2, &encoded(2)));
        assert!(!table.matches_fingerprint(2, &encoded(3)));
        assert!(table.matches_fingerprint(3, &encoded(3)));
        table.keep_prefix(2);
        assert_eq!(table.len(), 2);
        assert!(table.trace_index(3).is_err());
        assert_eq!(fs::metadata(folder.join("fp.col")).ok().map(|_| ()), None);
        drop(table);
        fs::remove_dir_all(folder).unwrap();
    }
}
