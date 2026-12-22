use super::runs::{KIND_FP, PAGE, RunMeta, RunReader, kind1_bytes};
use super::{Files, PARTITIONS, SeenDisk, SeenError, partition, try_clone_path};
use crate::explore::worker_panic::LockAny;
use std::path::PathBuf;

const BITS_PER_ENTRY: u128 = 10;
const BITS_PER_BLOCK: u128 = 512;
const READER_RESERVE: usize = PAGE + 512 * size_of::<super::runs::RunEntry>();

impl SeenDisk {
    pub(in crate::explore) fn return_chunk_filter(&self, view: ChunkFilter) {
        self.files.lock_any().confirm_filter = Some(view.into_filter());
    }
}

#[derive(Clone, Copy)]
#[repr(align(64))]
struct Block([u64; 8]);

impl Block {
    fn insert(&mut self, lo: u64) {
        for bit in positions(lo) {
            self.0[bit / 64] |= 1 << (bit % 64);
        }
    }

    fn maybe_contains(&self, lo: u64) -> bool {
        positions(lo).all(|bit| self.0[bit / 64] & (1 << (bit % 64)) != 0)
    }
}

fn positions(lo: u64) -> impl Iterator<Item = usize> {
    let z = lo ^ 0x243F_6A88_85A3_08D3;
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    let z = z ^ (z >> 31);
    (0..6).map(move |j| ((z >> (9 * j)) & 511) as usize)
}

fn slot(fp: u128, blocks: usize) -> usize {
    (((fp >> 64) * blocks as u128) >> 64) as usize
}

#[derive(Clone, Copy)]
pub(super) struct FilterSize {
    max_listed: u64,
    blocks: usize,
}

impl FilterSize {
    pub(super) fn for_listed_capacity(max_listed: u64) -> Option<Self> {
        if max_listed == 0 {
            return None;
        }
        let groups =
            (u128::from(max_listed) * BITS_PER_ENTRY).div_ceil(BITS_PER_BLOCK * PARTITIONS as u128);
        let blocks = usize::try_from(groups * PARTITIONS as u128).ok()?;
        (blocks.checked_mul(size_of::<Block>())? <= isize::MAX as usize)
            .then_some(Self { max_listed, blocks })
    }

    pub(super) fn block_bytes(self) -> usize {
        self.blocks * size_of::<Block>()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Answer {
    No,
    Maybe,
}

struct RunSeal {
    path: PathBuf,
    entries: u64,
    bytes: u64,
    tier: u32,
}

impl RunSeal {
    fn capture(run: &RunMeta) -> Result<Self, String> {
        Ok(Self {
            path: try_clone_path(&run.path)?,
            entries: run.entries,
            bytes: run.bytes,
            tier: run.tier,
        })
    }

    fn covers(&self, part: usize, run: &RunMeta) -> bool {
        run.kind == KIND_FP
            && usize::from(run.partition) == part
            && self.path == run.path
            && self.entries == run.entries
            && self.bytes == run.bytes
            && self.tier == run.tier
    }
}

struct Catalog {
    seals: Vec<RunSeal>,
    offsets: [usize; PARTITIONS + 1],
}

impl Catalog {
    fn partition(&self, part: usize) -> &[RunSeal] {
        &self.seals[self.offsets[part]..self.offsets[part + 1]]
    }

    fn owned_bytes(&self) -> usize {
        self.seals.iter().fold(
            self.seals.capacity().saturating_mul(size_of::<RunSeal>()),
            |sum, run| sum.saturating_add(run.path.capacity()),
        )
    }
}

pub(super) struct SeenFilter {
    size: FilterSize,
    blocks: Vec<Block>,
    catalog: Catalog,
}

pub(super) struct Covered<'a> {
    filter: &'a SeenFilter,
    part: usize,
    _runs: &'a [RunMeta],
}

impl Covered<'_> {
    pub(super) fn query(&self, fp: u128) -> Answer {
        let blocks = &self.filter.blocks;
        if partition(fp) != self.part || blocks[slot(fp, blocks.len())].maybe_contains(fp as u64) {
            Answer::Maybe
        } else {
            Answer::No
        }
    }
}

pub(in crate::explore) struct ChunkFilter {
    filter: Box<SeenFilter>,
    covered: [bool; PARTITIONS],
}

impl ChunkFilter {
    pub(super) fn new(filter: Box<SeenFilter>, files: &Files) -> Self {
        let covered = std::array::from_fn(|q| {
            files
                .runs
                .get(q)
                .is_some_and(|runs| filter.cover(q, runs).is_some())
        });
        Self { filter, covered }
    }

    pub(in crate::explore) fn excludes(&self, fp: u128) -> bool {
        let blocks = &self.filter.blocks;
        self.covered[partition(fp)] && !blocks[slot(fp, blocks.len())].maybe_contains(fp as u64)
    }

    pub(super) fn into_filter(self) -> Box<SeenFilter> {
        self.filter
    }
}

impl SeenFilter {
    pub(super) fn covers_directory(&self, files: &Files) -> bool {
        files.runs.len() == PARTITIONS
            && files
                .runs
                .iter()
                .enumerate()
                .all(|(q, runs)| self.cover(q, runs).is_some())
    }
    pub(super) fn build(
        size: FilterSize,
        files: &Files,
        extra_budget: usize,
        mut stop: impl FnMut() -> bool,
    ) -> Result<Option<Self>, SeenError> {
        crate::ledger_scope!(Filter);
        let Some((count, catalog_bytes)) =
            Self::admit(size, files, extra_budget, size.block_bytes())?
        else {
            return Ok(None);
        };
        if stop() {
            return Err(SeenError::Stopped);
        }
        let mut blocks = Vec::new();
        blocks
            .try_reserve_exact(size.blocks)
            .map_err(|error| format!("seen filter block allocation failed: {error}"))?;
        if blocks.capacity() != size.blocks {
            return Err("seen filter block allocation exceeded its reservation".into());
        }
        while blocks.len() < size.blocks {
            if stop() {
                return Err(SeenError::Stopped);
            }
            let next = (blocks.len() + 16_384).min(size.blocks);
            blocks.resize(next, Block([0; 8]));
        }
        let catalog = Self::extend(&mut blocks, None, files, count, catalog_bytes, stop)?;
        Ok(Some(Self {
            size,
            blocks,
            catalog,
        }))
    }

    pub(super) fn advance(
        mut self,
        files: &Files,
        extra_budget: usize,
        stop: impl FnMut() -> bool,
    ) -> Result<Option<Self>, SeenError> {
        let Some((count, catalog_bytes)) = Self::admit(self.size, files, extra_budget, 0)? else {
            return Ok(None);
        };
        self.catalog = Self::extend(
            &mut self.blocks,
            Some(&self.catalog),
            files,
            count,
            catalog_bytes,
            stop,
        )?;
        Ok(Some(self))
    }

    #[cfg(test)]
    pub(super) fn resplit(
        self,
        size: FilterSize,
        files: &Files,
        extra_budget: usize,
        stop: impl FnMut() -> bool,
    ) -> Result<Option<Self>, SeenError> {
        drop(self);
        Self::build(size, files, extra_budget, stop)
    }

    pub(super) fn cover<'a>(&'a self, part: usize, runs: &'a [RunMeta]) -> Option<Covered<'a>> {
        if part >= PARTITIONS {
            return None;
        }
        let sealed = self.catalog.partition(part);
        (sealed.len() == runs.len()
            && sealed
                .iter()
                .zip(runs)
                .all(|(seal, run)| seal.covers(part, run)))
        .then_some(Covered {
            filter: self,
            part,
            _runs: runs,
        })
    }

    pub(super) fn owned_bytes(&self) -> usize {
        (self.blocks.capacity() * size_of::<Block>()).saturating_add(self.catalog.owned_bytes())
    }

    fn admit(
        size: FilterSize,
        files: &Files,
        extra_budget: usize,
        new_block_bytes: usize,
    ) -> Result<Option<(usize, usize)>, SeenError> {
        if files.runs.len() != PARTITIONS {
            return Err("seen filter requires the complete run directory".into());
        }
        let (mut count, mut entries, mut catalog_bytes) = (0usize, 0u64, 0usize);
        for (part, runs) in files.runs.iter().enumerate() {
            count = count
                .checked_add(runs.len())
                .ok_or("seen filter run count overflow")?;
            for run in runs {
                if run.kind != KIND_FP || usize::from(run.partition) != part {
                    return Err("seen filter found a run of the wrong kind or partition".into());
                }
                if kind1_bytes(run.entries) != Some(run.bytes) {
                    return Err("seen filter found a run with a wrong length".into());
                }
                entries = entries
                    .checked_add(run.entries)
                    .ok_or("seen filter entry count overflow")?;
                catalog_bytes = catalog_bytes
                    .checked_add(size_of::<RunSeal>())
                    .and_then(|n| n.checked_add(run.path.as_os_str().len()))
                    .ok_or("seen filter catalog reservation overflow")?;
            }
        }
        let reserve = new_block_bytes
            .checked_add(catalog_bytes)
            .and_then(|n| n.checked_add(READER_RESERVE))
            .ok_or("seen filter reservation overflow")?;
        Ok((entries <= size.max_listed && reserve <= extra_budget)
            .then_some((count, catalog_bytes)))
    }

    fn extend(
        blocks: &mut [Block],
        old: Option<&Catalog>,
        files: &Files,
        count: usize,
        catalog_bytes: usize,
        mut stop: impl FnMut() -> bool,
    ) -> Result<Catalog, SeenError> {
        crate::ledger_scope!(Filter);
        let mut catalog = Catalog {
            seals: Vec::new(),
            offsets: [0; PARTITIONS + 1],
        };
        catalog
            .seals
            .try_reserve_exact(count)
            .map_err(|error| format!("seen filter catalog allocation failed: {error}"))?;
        for (part, runs) in files.runs.iter().enumerate() {
            let sealed = old.map_or(&[][..], |old| old.partition(part));
            for run in runs {
                if stop() {
                    return Err(SeenError::Stopped);
                }
                if !sealed.iter().any(|seal| seal.covers(part, run)) {
                    Self::insert_run(blocks, part, run, &mut stop)?;
                }
                catalog.seals.push(RunSeal::capture(run)?);
            }
            catalog.offsets[part + 1] = catalog.seals.len();
        }
        if stop() {
            return Err(SeenError::Stopped);
        }
        if catalog.owned_bytes() > catalog_bytes {
            return Err("seen filter catalog allocation exceeded its reservation".into());
        }
        Ok(catalog)
    }

    fn insert_run(
        blocks: &mut [Block],
        part: usize,
        run: &RunMeta,
        stop: &mut impl FnMut() -> bool,
    ) -> Result<(), SeenError> {
        let mut reader = RunReader::open(run)?;
        let mut previous = None;
        let mut inserted = 0u64;
        while let Some(entry) = reader.next()? {
            if inserted.is_multiple_of(256) && stop() {
                return Err(SeenError::Stopped);
            }
            let fp = entry.fp;
            if partition(fp) != part || previous.is_some_and(|last| last >= fp) {
                return Err(format!(
                    "seen filter found a misplaced or unordered fingerprint in {}",
                    run.path.display()
                )
                .into());
            }
            let index = slot(fp, blocks.len());
            blocks[index].insert(fp as u64);
            previous = Some(fp);
            inserted += 1;
        }
        if inserted != run.entries {
            return Err(format!(
                "seen filter inserted {inserted} entries for {} in {}",
                run.entries,
                run.path.display(),
            )
            .into());
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "seen_filter_tests.rs"]
mod tests;
