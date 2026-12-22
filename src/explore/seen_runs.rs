use super::blocks::{Out, SUM_BYTES, damaged, read_at, sum};
pub(super) use super::visited::NO_ID;
use super::*;

#[path = "seen_runs/decode.rs"]
mod decode;

pub(super) const PAGE: usize = 4096;
pub(super) const KIND_FP: u8 = 1;
pub(super) const KIND_FP_ID: u8 = 2;
pub(super) const KIND_FP_KEY: u8 = 3;
pub(super) const KIND_FP_KEY_ID: u8 = 4;
const MAGIC: &[u8; 4] = b"TLR2";
const KIND1_ENTRIES: usize = 255;
const KIND2_ENTRIES: usize = 204;

pub(super) fn fixed(kind: u8) -> bool {
    kind == KIND_FP || kind == KIND_FP_ID
}

pub(super) fn keyed(kind: u8) -> bool {
    kind == KIND_FP_KEY || kind == KIND_FP_KEY_ID
}

pub(super) fn has_id(kind: u8) -> bool {
    kind == KIND_FP_ID || kind == KIND_FP_KEY_ID
}

pub(super) fn per_page(kind: u8) -> usize {
    if kind == KIND_FP_ID {
        KIND2_ENTRIES
    } else {
        KIND1_ENTRIES
    }
}

pub(super) fn fixed_bytes(kind: u8, entries: u64) -> Option<u64> {
    let pages = u32::try_from(entries.div_ceil(per_page(kind) as u64)).ok()?;
    Some((u64::from(pages) + 2) * PAGE as u64)
}
pub(super) const FP_PREFIX_SAMPLES: usize = 128;
const SALT_HEADER: u64 = u64::MAX;
const SALT_TRAILER: u64 = u64::MAX - 1;
const SALT_OFFSETS: u64 = u64::MAX - 2;

pub(super) fn kind1_bytes(entries: u64) -> Option<u64> {
    fixed_bytes(KIND_FP, entries)
}

fn fp_stride(kind: u8, entries: u64) -> usize {
    entries
        .div_ceil(per_page(kind) as u64)
        .div_ceil(FP_PREFIX_SAMPLES as u64)
        .max(1) as usize
}

#[derive(Clone, Debug)]
pub(super) struct RunEntry {
    pub(super) fp: u128,
    pub(super) key: Option<Vec<u8>>,
    pub(super) id: u32,
}

impl PartialEq for RunEntry {
    fn eq(&self, other: &Self) -> bool {
        self.fp == other.fp && self.key == other.key
    }
}
impl Eq for RunEntry {}
impl PartialOrd for RunEntry {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for RunEntry {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.fp
            .cmp(&other.fp)
            .then_with(|| self.key.cmp(&other.key))
    }
}

fn padded_page_bytes(payload: usize) -> Result<usize, String> {
    payload
        .checked_add(SUM_BYTES)
        .and_then(|size| size.checked_next_multiple_of(PAGE))
        .ok_or_else(|| "seen run page length overflow".to_owned())
}

#[derive(Debug)]
pub(super) struct RunMeta {
    pub(super) path: PathBuf,
    pub(super) kind: u8,
    pub(super) partition: u16,
    pub(super) entries: u64,
    pub(super) bytes: u64,
    pub(super) tier: u32,
    pub(super) prefixes: Vec<u64>,
    pub(super) offsets: Vec<u64>,
}

fn page_sum(page: &mut [u8], salt: u64) {
    let body = page.len() - SUM_BYTES;
    let checksum = sum(&page[..body], salt);
    page[body..].copy_from_slice(&checksum);
}

fn check_sum(page: &[u8], salt: u64, path: &Path, what: &str) -> Result<(), String> {
    let body = page.len() - SUM_BYTES;
    if sum(&page[..body], salt) == page[body..] {
        Ok(())
    } else {
        Err(damaged(path, format!("{what} has a wrong checksum")))
    }
}

pub(super) struct RunWriter {
    out: Out,
    kind: u8,
    partition: u16,
    entries: u64,
    written: u64,
    page: Vec<u8>,
    in_page: usize,
    pages: u64,
    prefixes: Vec<u64>,
    offsets: Vec<u64>,
    last: Option<RunEntry>,
}

impl RunWriter {
    pub(super) fn create(
        path: PathBuf,
        kind: u8,
        partition: u16,
        entries: u64,
        direct: bool,
    ) -> Result<Self, String> {
        let mut prefixes = Vec::new();
        if !matches!(kind, KIND_FP | KIND_FP_ID | KIND_FP_KEY | KIND_FP_KEY_ID) {
            return Err(format!("seen run of unknown kind {kind}"));
        }
        if fixed(kind) {
            fixed_bytes(kind, entries).ok_or("seen run exceeds its u32 page count")?;
            let samples = entries
                .div_ceil(per_page(kind) as u64)
                .div_ceil(fp_stride(kind, entries) as u64);
            prefixes
                .try_reserve_exact(samples as usize)
                .map_err(|e| format!("seen run prefix allocation failed: {e}"))?;
        }
        let mut header = Vec::new();
        header
            .try_reserve_exact(PAGE)
            .map_err(|e| format!("seen run header allocation failed: {e}"))?;
        header.resize(PAGE, 0);
        header[..4].copy_from_slice(MAGIC);
        header[4] = kind;
        header[5..7].copy_from_slice(&partition.to_le_bytes());
        header[7..15].copy_from_slice(&entries.to_le_bytes());
        page_sum(&mut header, SALT_HEADER);
        let mut out = Out::create(path, direct)?;
        out.write(&header)?;
        header.clear();
        Ok(Self {
            out,
            kind,
            partition,
            entries,
            written: 0,
            page: header,
            in_page: 0,
            pages: 0,
            prefixes,
            offsets: Vec::new(),
            last: None,
        })
    }

    pub(super) fn push(&mut self, entry: RunEntry) -> Result<(), String> {
        if self.last.as_ref().is_some_and(|last| *last >= entry) {
            return Err(damaged(
                self.out.path(),
                "a run entry is not above the one before it (a state twice, or out of order)",
            ));
        }
        if fixed(self.kind) != entry.key.is_none() {
            return Err(damaged(self.out.path(), "a run entry of the other kind"));
        }
        if has_id(self.kind) && entry.id == NO_ID {
            return Err(damaged(
                self.out.path(),
                "an entry with no state ID in a run of IDs",
            ));
        }
        if self.written == self.entries {
            return Err(damaged(
                self.out.path(),
                "more run entries than its header names",
            ));
        }
        let key_len = entry
            .key
            .as_ref()
            .map(|key| u32::try_from(key.len()))
            .transpose()
            .map_err(|_| "seen run key exceeds its u32 length field")?;
        let id_bytes = 4 * usize::from(has_id(self.kind));
        let size = key_len
            .map_or(Some(16 + id_bytes), |n| {
                (n as usize).checked_add(20 + id_bytes)
            })
            .ok_or("seen run entry length overflow")?;
        let full = match self.kind {
            KIND_FP | KIND_FP_ID => self.in_page == per_page(self.kind),
            _ => {
                self.in_page > 0
                    && size
                        > PAGE
                            .saturating_sub(self.page.len())
                            .saturating_sub(SUM_BYTES)
            }
        };
        if full {
            self.close_page()?;
        }
        let start_page = self.in_page == 0;
        let count_bytes = if start_page && keyed(self.kind) { 2 } else { 0 };
        let needed = size
            .checked_add(count_bytes)
            .ok_or("seen run page length overflow")?;
        self.page
            .try_reserve(needed)
            .map_err(|e| format!("seen run page allocation failed: {e}"))?;
        if start_page {
            if keyed(self.kind) {
                self.prefixes
                    .try_reserve(1)
                    .map_err(|e| format!("seen run prefix allocation failed: {e}"))?;
                self.offsets
                    .try_reserve(1)
                    .map_err(|e| format!("seen run offset allocation failed: {e}"))?;
                self.prefixes.push((entry.fp >> 64) as u64);
                self.offsets.push(self.out.len());
                self.page.extend_from_slice(&[0, 0]);
            } else if (self.pages as usize).is_multiple_of(fp_stride(self.kind, self.entries)) {
                self.prefixes.push((entry.fp >> 64) as u64);
            }
        }
        self.page
            .extend_from_slice(&((entry.fp >> 64) as u64).to_le_bytes());
        self.page
            .extend_from_slice(&(entry.fp as u64).to_le_bytes());
        if let (Some(key), Some(length)) = (&entry.key, key_len) {
            self.page.extend_from_slice(&length.to_le_bytes());
            self.page.extend_from_slice(key);
        }
        if has_id(self.kind) {
            self.page.extend_from_slice(&entry.id.to_le_bytes());
        }
        self.in_page += 1;
        self.written += 1;
        self.last = Some(entry);
        Ok(())
    }

    fn close_page(&mut self) -> Result<(), String> {
        if self.in_page == 0 {
            return Ok(());
        }
        if keyed(self.kind) {
            self.page[..2].copy_from_slice(&(self.in_page as u16).to_le_bytes());
        }
        let length = padded_page_bytes(self.page.len())?;
        self.page
            .try_reserve_exact(length - self.page.len())
            .map_err(|e| format!("seen run page padding allocation failed: {e}"))?;
        self.page.resize(length, 0);
        page_sum(&mut self.page, self.pages);
        self.out.write(&self.page)?;
        self.page.clear();
        self.in_page = 0;
        self.pages += 1;
        Ok(())
    }

    pub(super) fn finish(mut self, tier: u32) -> Result<RunMeta, String> {
        self.close_page()?;
        if self.written != self.entries {
            return Err(damaged(
                self.out.path(),
                format!(
                    "{} run entries where its header names {}",
                    self.written, self.entries
                ),
            ));
        }
        let data_end = self.out.len();
        let mut offset_bytes = 0;
        if keyed(self.kind) {
            let payload = self
                .offsets
                .len()
                .checked_mul(8)
                .ok_or("seen run offset table overflow")?;
            let length = padded_page_bytes(payload)?;
            self.page
                .try_reserve_exact(length)
                .map_err(|e| format!("seen run offset table allocation failed: {e}"))?;
            let block = &mut self.page;
            for offset in &self.offsets {
                block.extend_from_slice(&offset.to_le_bytes());
            }
            block.resize(length, 0);
            page_sum(block, SALT_OFFSETS);
            offset_bytes = length as u64;
            self.out.write(block)?;
            block.clear();
        }
        if keyed(self.kind) {
            self.offsets
                .try_reserve(1)
                .map_err(|e| format!("seen run final offset allocation failed: {e}"))?;
            self.offsets.push(data_end);
        }
        self.page.resize(PAGE, 0);
        let trailer = &mut self.page;
        let pages = u32::try_from(self.pages).map_err(|_| "seen run exceeds its u32 page count")?;
        trailer[..4].copy_from_slice(&pages.to_le_bytes());
        trailer[4..12].copy_from_slice(&self.entries.to_le_bytes());
        trailer[12..20].copy_from_slice(&offset_bytes.to_le_bytes());
        page_sum(trailer, SALT_TRAILER);
        self.out.write(trailer)?;
        let bytes = self.out.len();
        let path = self.out.finish_with_path()?;
        Ok(RunMeta {
            path,
            kind: self.kind,
            partition: self.partition,
            entries: self.entries,
            bytes,
            tier,
            prefixes: self.prefixes,
            offsets: self.offsets,
        })
    }

    pub(super) fn fp_backing_bytes(&self) -> (usize, usize) {
        (
            self.out.backing_bytes() + self.page.capacity(),
            self.prefixes.capacity() * std::mem::size_of::<u64>(),
        )
    }
}

impl RunMeta {
    pub(super) fn page_count(&self) -> usize {
        if fixed(self.kind) {
            self.entries.div_ceil(per_page(self.kind) as u64) as usize
        } else {
            self.prefixes.len()
        }
    }

    fn page_range(&self, index: usize) -> (u64, usize) {
        if fixed(self.kind) {
            (PAGE as u64 * (1 + index as u64), PAGE)
        } else {
            let (start, end) = (self.offsets[index], self.offsets[index + 1]);
            (start, (end - start) as usize)
        }
    }

    pub(super) fn read_page(&self, file: &File, index: usize) -> Result<Vec<RunEntry>, String> {
        if index >= self.page_count() {
            return Err(damaged(&self.path, "page index is outside the run"));
        }
        let (offset, length) = self.page_range(index);
        let mut page = vec![0; length];
        read_at(file, &mut page, offset, &self.path)?;
        check_sum(&page, index as u64, &self.path, &format!("page {index}"))?;
        decode::page_entries(self, &page, index)
    }

    pub(super) fn pages_of(&self, fp: u128) -> std::ops::Range<usize> {
        let prefix = (fp >> 64) as u64;
        let first = self.prefixes.partition_point(|page| *page < prefix);
        let end = self.prefixes.partition_point(|page| *page <= prefix);
        let stride = if fixed(self.kind) {
            fp_stride(self.kind, self.entries)
        } else {
            1
        };
        let start = first.saturating_sub(1);
        start * stride..(end.max(start + 1).saturating_mul(stride)).min(self.page_count())
    }

    pub(super) fn open(&self) -> Result<File, String> {
        File::open(&self.path)
            .map_err(|error| format!("cannot open the seen file {}: {error}", self.path.display()))
    }

    pub(super) fn open_checked(&self) -> Result<File, String> {
        let meta = self;
        let file = meta.open()?;
        let length = file
            .metadata()
            .map_err(|error| damaged(&meta.path, error))?
            .len();
        if length != meta.bytes || length < 2 * PAGE as u64 {
            return Err(damaged(
                &meta.path,
                format!("it has {length} bytes where {} were written", meta.bytes),
            ));
        }
        let mut page = [0; PAGE];
        read_at(&file, &mut page, 0, &meta.path)?;
        check_sum(&page, SALT_HEADER, &meta.path, "its header")?;
        if &page[..4] != MAGIC
            || page[4] != meta.kind
            || u16::from_le_bytes([page[5], page[6]]) != meta.partition
            || u64::from_le_bytes(page[7..15].try_into().unwrap()) != meta.entries
        {
            return Err(damaged(&meta.path, "its header names another run"));
        }
        read_at(&file, &mut page, length - PAGE as u64, &meta.path)?;
        check_sum(&page, SALT_TRAILER, &meta.path, "its trailer")?;
        let pages = u32::from_le_bytes(page[..4].try_into().unwrap()) as usize;
        let entries = u64::from_le_bytes(page[4..12].try_into().unwrap());
        if pages != meta.page_count() || entries != meta.entries {
            return Err(damaged(
                &meta.path,
                "its trailer counts differ from its header",
            ));
        }
        Ok(file)
    }
}

#[path = "seen_runs/reader.rs"]
mod reader;
pub(super) use reader::RunReader;

#[cfg(test)]
#[path = "seen_runs_tests.rs"]
mod tests;
