use super::*;

const DOMAIN: &[u8] = b"talia-offset-v1";
pub(super) const OFFSET_ROW_BYTES: usize = 28;

#[derive(Clone, Copy)]
pub(super) enum OffsetTable {
    States,
    Keys,
}

pub(in crate::explore) struct OffsetIndex {
    column: FixedColumn<OFFSET_ROW_BYTES>,
    table: OffsetTable,
    visible: usize,
    committed_bytes: u64,
}

impl OffsetIndex {
    pub(super) fn create(path: PathBuf, table: OffsetTable, direct: bool) -> Result<Self, String> {
        Ok(Self {
            column: FixedColumn::create_for(path, direct)?,
            table,
            visible: 0,
            committed_bytes: 0,
        })
    }

    pub(super) fn len(&self) -> usize {
        self.visible
    }

    pub(super) fn committed_bytes(&self) -> u64 {
        self.committed_bytes
    }

    pub(super) fn memory_bytes(&self) -> usize {
        self.column.memory_bytes()
    }

    pub(super) fn keep_prefix(&mut self, len: usize) {
        self.visible = self.visible.min(len);
    }

    pub(super) fn push(&mut self, start: u64, length: u32) -> Result<(), String> {
        if self.visible != self.column.len() || start != self.committed_bytes {
            return Err("native spill offset append is not contiguous".into());
        }
        let end = start
            .checked_add(u64::from(length))
            .ok_or_else(|| "native spill offset overflow".to_string())?;
        let id = u64::try_from(self.visible)
            .map_err(|_| "native spill offset ID overflow".to_string())?;
        self.column
            .push(encode_offset(self.table, id, start, length))?;
        self.visible += 1;
        self.committed_bytes = end;
        Ok(())
    }

    pub(super) fn get(&self, id: usize) -> Result<(u64, u32), String> {
        if id >= self.visible {
            return Err(format!("native disk state table has no state {id}"));
        }
        let row = self
            .column
            .get(id)?
            .ok_or_else(|| format!("native spill offset for state {id} is missing"))?;
        decode_offset(self.table, id as u64, &row, self.committed_bytes)
    }

    pub(super) fn get_run(&self, first: usize, count: usize) -> Result<Vec<(u64, u32)>, String> {
        let end = first
            .checked_add(count)
            .ok_or_else(|| "native disk state table row range overflows".to_string())?;
        if end > self.visible {
            return Err(format!(
                "native disk state table has no state {}",
                end.saturating_sub(1).max(self.visible)
            ));
        }
        let mut rows = vec![[0u8; OFFSET_ROW_BYTES]; count];
        let read = self.column.get_rows(first, &mut rows)?;
        if read != count {
            return Err(format!(
                "native spill offset for state {} is missing",
                first + read
            ));
        }
        rows.iter()
            .enumerate()
            .map(|(at, row)| {
                decode_offset(self.table, (first + at) as u64, row, self.committed_bytes)
            })
            .collect()
    }

    pub(super) fn flush(&mut self) -> Result<(), String> {
        self.column.flush()
    }
}

impl OffsetTable {
    fn tag(self) -> u8 {
        match self {
            Self::States => 0,
            Self::Keys => 1,
        }
    }
}

fn checksum(table: OffsetTable, id: u64, location: &[u8]) -> [u8; 16] {
    let mut bytes = [0; 36];
    bytes[..15].copy_from_slice(DOMAIN);
    bytes[15] = table.tag();
    bytes[16..24].copy_from_slice(&id.to_le_bytes());
    bytes[24..].copy_from_slice(location);
    let Fingerprint(a, b) = fingerprint(&bytes);
    let mut sum = [0; 16];
    sum[..8].copy_from_slice(&a.to_le_bytes());
    sum[8..].copy_from_slice(&b.to_le_bytes());
    sum
}

pub(super) fn encode_offset(
    table: OffsetTable,
    id: u64,
    start: u64,
    length: u32,
) -> [u8; OFFSET_ROW_BYTES] {
    let mut row = [0; OFFSET_ROW_BYTES];
    row[..8].copy_from_slice(&start.to_le_bytes());
    row[8..12].copy_from_slice(&length.to_le_bytes());
    let sum = checksum(table, id, &row[..12]);
    row[12..].copy_from_slice(&sum);
    row
}

pub(super) fn decode_offset(
    table: OffsetTable,
    id: u64,
    row: &[u8; OFFSET_ROW_BYTES],
    committed_bytes: u64,
) -> Result<(u64, u32), String> {
    if checksum(table, id, &row[..12]) != row[12..] {
        return Err(format!("native spill offset for state {id} is damaged"));
    }
    let start = u64::from_le_bytes(row[..8].try_into().unwrap());
    let length = u32::from_le_bytes(row[8..12].try_into().unwrap());
    if start
        .checked_add(u64::from(length))
        .is_none_or(|end| end > committed_bytes)
    {
        return Err(format!(
            "native spill offset for state {id} is out of bounds"
        ));
    }
    Ok((start, length))
}

#[cfg(all(test, target_os = "linux", feature = "native"))]
#[path = "offset_index_io_tests.rs"]
mod io_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn offset_row_checks_kind_id_contents_and_bounds() {
        let row = encode_offset(OffsetTable::States, 17, 500, 23);
        assert_eq!(
            decode_offset(OffsetTable::States, 17, &row, 523),
            Ok((500, 23))
        );
        assert!(decode_offset(OffsetTable::Keys, 17, &row, 523).is_err());
        assert!(decode_offset(OffsetTable::States, 18, &row, 523).is_err());
        assert!(decode_offset(OffsetTable::States, 17, &row, 522).is_err());
        for byte in 0..OFFSET_ROW_BYTES {
            let mut damaged = row;
            damaged[byte] ^= 1;
            assert!(decode_offset(OffsetTable::States, 17, &damaged, u64::MAX).is_err());
        }
        let overflow = encode_offset(OffsetTable::States, 17, u64::MAX, 1);
        assert!(decode_offset(OffsetTable::States, 17, &overflow, u64::MAX).is_err());
    }

    #[test]
    fn a_run_of_offsets_is_the_rows_one_by_one() {
        let path =
            std::env::temp_dir().join(format!("talia-offset-run-{}.col", std::process::id()));
        let _ = std::fs::remove_file(&path);
        let mut index = OffsetIndex::create(path.clone(), OffsetTable::States, false).unwrap();
        let rows = 2 * direct_io::BLOCK / OFFSET_ROW_BYTES + 37;
        let mut start = 0u64;
        for id in 0..rows {
            let length = 5 + (id % 11) as u32;
            index.push(start, length).unwrap();
            start += u64::from(length);
        }
        let one_by_one: Vec<(u64, u32)> = (0..rows).map(|id| index.get(id).unwrap()).collect();
        assert_eq!(index.get_run(0, rows).unwrap(), one_by_one);
        for (first, count) in [
            (0, 1),
            (3, 50),
            (rows - 40, 40),
            (rows / 2, rows / 2),
            (rows, 0),
        ] {
            assert_eq!(
                index.get_run(first, count).unwrap(),
                one_by_one[first..first + count],
                "{first}+{count}"
            );
        }
        assert!(index.get_run(rows - 1, 2).is_err());
        assert!(index.get_run(rows + 1, 0).is_err());
        let _ = std::fs::remove_file(path);
    }
}
