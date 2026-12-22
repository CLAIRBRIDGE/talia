use super::super::blocks::{BLOCK_UNIT, CAND_BLOCK, SUM_BYTES, damaged, read_at, sum};
use super::*;
use std::ops::Range;

pub(super) struct Row {
    fp: u128,
    edge: u64,
    at: u32,
    len: u32,
}

#[derive(Default)]
pub(super) struct Bucket {
    rows: Vec<Row>,
    arena: Vec<u8>,
    block: Vec<u8>,
}

pub(super) fn share(budget: usize) -> usize {
    if cfg!(test) {
        return budget.max(1);
    }
    static SETTING: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    SETTING
        .get_or_init(|| {
            crate::test_hook!("EDGE_SWEEP_SHARE")
                .ok()
                .and_then(|value| value.parse().ok())
        })
        .unwrap_or_else(|| budget.max(16 << 20))
}

impl Bucket {
    pub(super) fn owned_bytes(&self) -> usize {
        self.rows.capacity() * std::mem::size_of::<Row>()
            + self.arena.capacity()
            + self.block.capacity()
            + self.rows.len() * std::mem::size_of::<IdQuery<'_>>()
    }

    fn weight(&self) -> usize {
        self.arena.len()
            + self.rows.len()
                * (std::mem::size_of::<Row>()
                    + std::mem::size_of::<IdQuery<'_>>()
                    + std::mem::size_of::<Option<StateId>>())
    }

    fn key(&self, row: &Row) -> &[u8] {
        &self.arena[row.at as usize..(row.at + row.len) as usize]
    }

    fn clear(&mut self) {
        self.rows.clear();
        self.arena.clear();
    }

    pub(super) fn load(
        &mut self,
        file: &File,
        path: &Path,
        segment: Segment,
        exact: bool,
        range: &Range<u64>,
        share: usize,
        settle: &mut dyn FnMut(&mut Bucket) -> Result<bool, SeenError>,
    ) -> Result<bool, SeenError> {
        let (mut at_segment, mut block_number, mut read) = (0u64, 0u64, 0u64);
        while at_segment < segment.bytes {
            let offset = segment.offset + at_segment;
            let salt = segment.first_block + block_number;
            let remaining = segment.bytes - at_segment;
            let want = (CAND_BLOCK as u64).min(remaining) as usize;
            if want < BLOCK_UNIT {
                return Err(damaged(
                    path,
                    format!("the segment has {remaining} bytes at {offset}, less than a block"),
                )
                .into());
            }
            self.block.clear();
            self.block.resize(want, 0);
            read_at(file, &mut self.block, offset, path)?;
            let count = u32::from_le_bytes(self.block[..4].try_into().unwrap()) as usize;
            if count == 1 && exact {
                let key = u32::from_le_bytes(self.block[36..40].try_into().unwrap()) as usize;
                let length = (4 + 36 + key + SUM_BYTES).div_ceil(BLOCK_UNIT) * BLOCK_UNIT;
                if length > self.block.len() {
                    if at_segment + length as u64 > segment.bytes {
                        return Err(damaged(
                            path,
                            format!("a long block at {offset} passes its segment"),
                        )
                        .into());
                    }
                    let have = self.block.len();
                    self.block.resize(length, 0);
                    read_at(file, &mut self.block[have..], offset + have as u64, path)?;
                }
            }
            let body = self.block.len() - SUM_BYTES;
            let ends =
                |what: &str| damaged(path, format!("the block at {offset} ends inside {what}"));
            let mut at = 4;
            for _ in 0..count {
                let entry = self.block[..body]
                    .get(at..at + 32)
                    .ok_or_else(|| ends("an entry"))?;
                let fp = (u128::from(u64::from_le_bytes(entry[..8].try_into().unwrap())) << 64)
                    | u128::from(u64::from_le_bytes(entry[8..16].try_into().unwrap()));
                let edge = u64::from_le_bytes(entry[24..32].try_into().unwrap());
                at += 32;
                let length = if exact {
                    let prefix = self.block[..body]
                        .get(at..at + 4)
                        .ok_or_else(|| ends("an entry"))?;
                    let length = u32::from_le_bytes(prefix.try_into().unwrap()) as usize;
                    at += 4;
                    length
                } else {
                    0
                };
                let key = self.block[..body]
                    .get(at..at + length)
                    .ok_or_else(|| ends("a key"))?;
                if range.contains(&edge) {
                    let place = u32::try_from(self.arena.len())
                        .map_err(|_| "a bucket over 4 GiB".to_string())?;
                    self.arena.extend_from_slice(key);
                    self.rows.push(Row {
                        fp,
                        edge,
                        at: place,
                        len: length as u32,
                    });
                }
                at += length;
            }
            let length = (at + SUM_BYTES).div_ceil(BLOCK_UNIT) * BLOCK_UNIT;
            if length > self.block.len() {
                return Err(damaged(
                    path,
                    format!("the block at {offset} ends inside its checksum"),
                )
                .into());
            }
            let body = length - SUM_BYTES;
            let wrong = sum(&self.block[..at], salt) != self.block[body..length]
                || self.block[at..body]
                    .chunks(64)
                    .any(|part| part.iter().fold(0u8, |all, &byte| all | byte) != 0);
            if wrong {
                return Err(
                    damaged(path, format!("the block at {offset} has a wrong checksum")).into(),
                );
            }
            at_segment += length as u64;
            block_number += 1;
            read += count as u64;
            if self.weight() > share && settle(self)? {
                return Ok(true);
            }
        }
        if read != segment.entries {
            return Err(damaged(
                path,
                format!(
                    "a segment holds {read} entries where {} were written",
                    segment.entries
                ),
            )
            .into());
        }
        Ok(false)
    }

    pub(super) fn sort(&mut self, exact: bool) {
        let (arena, rows) = (&self.arena, &mut self.rows);
        rows.sort_unstable_by(|left, right| {
            left.fp
                .cmp(&right.fp)
                .then_with(|| left.edge.cmp(&right.edge))
        });
        if !exact {
            return;
        }
        let key = |row: &Row| &arena[row.at as usize..(row.at + row.len) as usize];
        let mut start = 0;
        while start < rows.len() {
            let mut end = start + 1;
            while end < rows.len() && rows[end].fp == rows[start].fp {
                end += 1;
            }
            if end - start > 1
                && rows[start + 1..end]
                    .iter()
                    .any(|row| key(row) != key(&rows[start]))
            {
                rows[start..end].sort_by(|left, right| {
                    key(left)
                        .cmp(key(right))
                        .then_with(|| left.edge.cmp(&right.edge))
                });
            }
            start = end;
        }
    }

    pub(super) fn answer(
        &mut self,
        exact: bool,
        first: u64,
        ids: &mut dyn IdLookup,
        found: &mut [u32],
        twins: &mut u64,
    ) -> Result<(), SeenError> {
        let mut queries: Vec<IdQuery<'_>> = Vec::new();
        let mut group_ends: Vec<usize> = Vec::new();
        for (n, row) in self.rows.iter().enumerate() {
            let key = self.key(row);
            let same = n > 0 && {
                let last = &self.rows[n - 1];
                last.fp == row.fp && self.key(last) == key
            };
            if same {
                *group_ends.last_mut().unwrap() = n + 1;
                continue;
            }
            if n > 0 {
                let last = &self.rows[n - 1];
                if exact && last.fp == row.fp {
                    *twins += 1;
                }
            }
            queries.push(IdQuery {
                fp: row.fp,
                key: exact.then_some(key),
            });
            group_ends.push(n + 1);
        }
        let mut answers = Vec::with_capacity(queries.len());
        ids.lookup(&queries, &mut answers)?;
        if answers.len() != queries.len() {
            return Err(format!(
                "the lookup of edge targets answered {} of {} queries",
                answers.len(),
                queries.len()
            )
            .into());
        }
        let mut start = 0;
        for (answer, end) in answers.into_iter().zip(group_ends) {
            let Some(target) = answer else {
                return Err(format!(
                    "an edge (number {}) of the level leads to a state that is not stored: count 7",
                    self.rows[start].edge
                )
                .into());
            };
            for row in &self.rows[start..end] {
                found[(row.edge - first) as usize] = target;
            }
            start = end;
        }
        self.clear();
        Ok(())
    }
}
