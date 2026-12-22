use super::*;
use std::io;

pub(super) const CAND_BLOCK: usize = 64 * 1024;
pub(super) const BLOCK_UNIT: usize = 4096;
pub(super) const DIRECT_MIN_ENTRIES: u64 = 4096;
pub(super) const SUM_BYTES: usize = 16;

#[cfg(test)]
thread_local! {
    pub(super) static FAIL_BUFFER_ALLOCATION: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(super) fn sum(bytes: &[u8], salt: u64) -> [u8; SUM_BYTES] {
    let Fingerprint(left, right) = fingerprint(bytes);
    let mut out = [0; SUM_BYTES];
    out[..8].copy_from_slice(&(left ^ salt).to_le_bytes());
    out[8..].copy_from_slice(&right.to_le_bytes());
    out
}

pub(super) fn read_at(file: &File, out: &mut [u8], offset: u64, path: &Path) -> Result<(), String> {
    #[cfg(unix)]
    let read = {
        use std::os::unix::fs::FileExt;
        super::io_sites::count(super::io_sites::Site::SeenBlocks, out.len());
        file.read_exact_at(out, offset)
    };
    #[cfg(not(unix))]
    let read = {
        let mut file = file;
        file.seek(SeekFrom::Start(offset))
            .and_then(|_| file.read_exact(out))
    };
    read.map_err(|error| {
        format!(
            "the seen file {} is damaged: a read of {} bytes at {offset}: {error}",
            path.display(),
            out.len()
        )
    })
}

pub(super) fn damaged(path: &Path, cause: impl std::fmt::Display) -> String {
    format!("the seen file {} is damaged: {cause}", path.display())
}

pub(super) struct BufferedOut {
    file: File,
    buffer: Vec<u8>,
    length: u64,
    failure: Option<io::ErrorKind>,
}

impl BufferedOut {
    fn create(path: &Path, capacity: usize) -> io::Result<Self> {
        #[cfg(test)]
        let capacity = if FAIL_BUFFER_ALLOCATION.replace(false) {
            usize::MAX
        } else {
            capacity
        };
        let mut buffer = Vec::new();
        buffer
            .try_reserve_exact(capacity)
            .map_err(|_| io::ErrorKind::OutOfMemory)?;
        let file = OpenOptions::new().create_new(true).write(true).open(path)?;
        Ok(Self {
            file,
            buffer,
            length: 0,
            failure: None,
        })
    }

    fn write(&mut self, bytes: &[u8]) -> io::Result<()> {
        crate::ledger_scope!(Candidates);
        self.check_failure()?;
        let result = self.append(bytes);
        if let Err(error) = &result {
            self.failure = Some(error.kind());
        }
        result
    }

    fn append(&mut self, bytes: &[u8]) -> io::Result<()> {
        crate::ledger_scope!(Candidates);
        let length = self
            .length
            .checked_add(bytes.len() as u64)
            .ok_or(io::ErrorKind::FileTooLarge)?;
        let capacity = self.buffer.capacity();
        if bytes.len() > capacity - self.buffer.len() {
            self.flush()?;
        }
        if bytes.len() >= capacity {
            super::io_sites::count_write(super::io_sites::WSite::SeenBlocks, bytes.len());
            self.file.write_all(bytes)?;
        } else {
            self.buffer.extend_from_slice(bytes);
        }
        self.length = length;
        Ok(())
    }

    fn check_failure(&self) -> io::Result<()> {
        self.failure.map_or(Ok(()), |kind| Err(kind.into()))
    }

    fn flush(&mut self) -> io::Result<()> {
        self.check_failure()?;
        if self.buffer.is_empty() {
            return Ok(());
        }
        super::io_sites::count_write(super::io_sites::WSite::SeenBlocks, self.buffer.len());
        let result = self.file.write_all(&self.buffer);
        self.buffer.clear();
        result
    }
}

impl Drop for BufferedOut {
    fn drop(&mut self) {
        let _ = self.flush();
    }
}

pub(super) enum Out {
    Buffered(BufferedOut, PathBuf),
    Direct(direct_io::DirectWriter, PathBuf),
}

impl Out {
    pub(super) fn owned_bytes(&self) -> usize {
        self.backing_bytes().saturating_add(match self {
            Self::Buffered(..) => 0,
            Self::Direct(writer, _) => {
                direct_io::WRITER_BYTES.saturating_sub(writer.memory_bytes())
            }
        })
    }

    pub(super) fn backing_bytes(&self) -> usize {
        match self {
            Self::Buffered(writer, path) => {
                path.capacity().saturating_add(writer.buffer.capacity())
            }
            Self::Direct(writer, path) => path
                .capacity()
                .saturating_add(writer.metadata_bytes())
                .saturating_add(writer.memory_bytes()),
        }
    }

    pub(super) fn create(path: PathBuf, direct: bool) -> Result<Self, String> {
        let cannot = |error: std::io::Error| {
            format!("cannot create the seen file {}: {error}", path.display())
        };
        if direct {
            let writer = direct_io::DirectWriter::create_bounded(try_clone_path(&path)?, 1)
                .map_err(cannot)?;
            return Ok(Self::Direct(writer, path));
        }
        let writer = BufferedOut::create(&path, CAND_BLOCK).map_err(cannot)?;
        Ok(Self::Buffered(writer, path))
    }

    pub(super) fn path(&self) -> &Path {
        match self {
            Self::Buffered(_, path) | Self::Direct(_, path) => path,
        }
    }

    pub(super) fn len(&self) -> u64 {
        match self {
            Self::Buffered(writer, _) => writer.length,
            Self::Direct(writer, _) => writer.len(),
        }
    }

    pub(super) fn write(&mut self, bytes: &[u8]) -> Result<(), String> {
        let started = Instant::now();
        let written = match self {
            Self::Buffered(writer, _) => writer.write(bytes),
            Self::Direct(writer, _) => writer.write(bytes),
        };
        direct_io::add_io(started);
        written.map_err(|error| {
            format!(
                "cannot write the seen file {}: {error}",
                self.path().display()
            )
        })
    }

    pub(super) fn finish(self) -> Result<(), String> {
        self.finish_with_path().map(drop)
    }

    pub(super) fn finish_with_path(self) -> Result<PathBuf, String> {
        let (path, done) = match self {
            Self::Buffered(mut writer, path) => (path, writer.flush()),
            Self::Direct(writer, path) => (path, writer.finish().map(drop)),
        };
        done.map_err(|error| format!("cannot write the seen file {}: {error}", path.display()))?;
        Ok(path)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::explore) struct Cand {
    pub(in crate::explore) fp: u128,
    pub(in crate::explore) position: u32,
    pub(in crate::explore) t: u32,
    pub(in crate::explore) token: u64,
    pub(in crate::explore) key: Option<EncodedState>,
}

impl Cand {
    pub(in crate::explore) fn bytes(&self) -> usize {
        32 + self.key.as_ref().map_or(0, |key| 4 + key.as_bytes().len())
    }

    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&((self.fp >> 64) as u64).to_le_bytes());
        out.extend_from_slice(&(self.fp as u64).to_le_bytes());
        out.extend_from_slice(&self.position.to_le_bytes());
        out.extend_from_slice(&self.t.to_le_bytes());
        out.extend_from_slice(&self.token.to_le_bytes());
        if let Some(key) = &self.key {
            out.extend_from_slice(&(key.as_bytes().len() as u32).to_le_bytes());
            out.extend_from_slice(key.as_bytes());
        }
    }
}

pub(super) fn encode_blocks(entries: &[Cand], first: u64, out: &mut Vec<u8>) -> u64 {
    crate::ledger_scope!(Candidates);
    let mut blocks = 0;
    let mut at = 0;
    while at < entries.len() {
        let start = out.len();
        out.extend_from_slice(&[0; 4]);
        let mut count = 0u32;
        while at < entries.len() {
            let size = entries[at].bytes();
            let used = out.len() - start;
            if count > 0 && used + size + SUM_BYTES > CAND_BLOCK {
                break;
            }
            entries[at].encode(out);
            count += 1;
            at += 1;
            if used + size + SUM_BYTES > CAND_BLOCK {
                break;
            }
        }
        out[start..start + 4].copy_from_slice(&count.to_le_bytes());
        let used = out.len() - start;
        let length = (used + SUM_BYTES).div_ceil(BLOCK_UNIT) * BLOCK_UNIT;
        out.resize(start + length - SUM_BYTES, 0);
        let checksum = sum(&out[start..start + used], first + blocks);
        out.extend_from_slice(&checksum);
        blocks += 1;
    }
    blocks
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Segment {
    pub(super) offset: u64,
    pub(super) bytes: u64,
    pub(super) first_block: u64,
    pub(super) entries: u64,
}

pub(super) struct SegmentReader<'f> {
    file: &'f File,
    path: &'f Path,
    exact: bool,
    segment: Segment,
    at: u64,
    block: u64,
    entries: std::collections::VecDeque<Cand>,
    read: u64,
}

impl<'f> SegmentReader<'f> {
    pub(super) fn owned_bytes(&self) -> usize {
        self.entries
            .capacity()
            .saturating_mul(std::mem::size_of::<Cand>())
            .saturating_add(self.entries.iter().fold(0usize, |sum, cand| {
                sum.saturating_add(cand.key.as_ref().map_or(0, EncodedState::parked_heap_bytes))
            }))
    }

    pub(super) fn new(file: &'f File, path: &'f Path, exact: bool, segment: Segment) -> Self {
        Self {
            file,
            path,
            exact,
            segment,
            at: 0,
            block: 0,
            entries: Default::default(),
            read: 0,
        }
    }

    pub(super) fn next(&mut self) -> Result<Option<Cand>, String> {
        crate::ledger_scope!(Candidates);
        while self.entries.is_empty() {
            if self.at == self.segment.bytes {
                if self.read != self.segment.entries {
                    return Err(damaged(
                        self.path,
                        format!(
                            "a segment holds {} entries where {} were written",
                            self.read, self.segment.entries
                        ),
                    ));
                }
                return Ok(None);
            }
            self.read_block()?;
        }
        self.read += 1;
        Ok(self.entries.pop_front())
    }

    fn read_block(&mut self) -> Result<(), String> {
        crate::ledger_scope!(Candidates);
        let offset = self.segment.offset + self.at;
        let salt = self.segment.first_block + self.block;
        let remaining = self.segment.bytes.saturating_sub(self.at);
        let want = (CAND_BLOCK as u64).min(remaining) as usize;
        if want < BLOCK_UNIT {
            return Err(damaged(
                self.path,
                format!("the segment has {remaining} bytes at {offset}, less than a block"),
            ));
        }
        let mut block = vec![0; want];
        read_at(self.file, &mut block, offset, self.path)?;
        let count = u32::from_le_bytes(block[..4].try_into().unwrap()) as usize;
        if count == 1 && self.exact {
            let key = u32::from_le_bytes(block[36..40].try_into().unwrap()) as usize;
            let length = (4 + 36 + key + SUM_BYTES).div_ceil(BLOCK_UNIT) * BLOCK_UNIT;
            if length > block.len() {
                if self.at + length as u64 > self.segment.bytes {
                    return Err(damaged(
                        self.path,
                        format!("a long block at {offset} passes its segment"),
                    ));
                }
                let have = block.len();
                block.resize(length, 0);
                read_at(
                    self.file,
                    &mut block[have..],
                    offset + have as u64,
                    self.path,
                )?;
            }
        }
        let body = block.len() - SUM_BYTES;
        let mut at = 4;
        let word = |at: usize, n: usize| -> Result<u64, String> {
            let bytes = block[..body].get(at..at + n).ok_or_else(|| {
                damaged(
                    self.path,
                    format!("the block at {offset} ends inside an entry"),
                )
            })?;
            let mut word = [0u8; 8];
            word[..n].copy_from_slice(bytes);
            Ok(u64::from_le_bytes(word))
        };
        for _ in 0..count {
            let fp = (u128::from(word(at, 8)?) << 64) | u128::from(word(at + 8, 8)?);
            let position = word(at + 16, 4)? as u32;
            let t = word(at + 20, 4)? as u32;
            let token = word(at + 24, 8)?;
            at += 32;
            let key = if self.exact {
                let length = word(at, 4)? as usize;
                at += 4;
                let bytes = block[..body].get(at..at + length).ok_or_else(|| {
                    damaged(
                        self.path,
                        format!("the block at {offset} ends inside a key"),
                    )
                })?;
                at += length;
                Some(EncodedState::from_bytes(bytes.to_vec()))
            } else {
                None
            };
            self.entries.push_back(Cand {
                fp,
                position,
                t,
                token,
                key,
            });
        }
        let length = (at + SUM_BYTES).div_ceil(BLOCK_UNIT) * BLOCK_UNIT;
        if length > block.len() {
            return Err(damaged(
                self.path,
                format!("the block at {offset} ends inside its checksum"),
            ));
        }
        let body = length - SUM_BYTES;
        let wrong = sum(&block[..at], salt) != block[body..length]
            || block[at..body]
                .chunks(64)
                .any(|part| part.iter().fold(0u8, |all, &byte| all | byte) != 0);
        if wrong {
            return Err(damaged(
                self.path,
                format!("the block at {offset} has a wrong checksum"),
            ));
        }
        self.at += length as u64;
        self.block += 1;
        Ok(())
    }
}

#[cfg(test)]
#[path = "seen_blocks_tests.rs"]
mod tests;
