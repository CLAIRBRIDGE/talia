use super::*;
use direct_io::{DirectReader, DirectWriter};

pub(super) const QUEUED: u8 = 1;
pub(super) const CONSTRAINT_STOPPED: u8 = 2;
pub(super) const ACTION_STOPPED: u8 = 4;
pub(super) const BLOCK_BYTES: usize = 1 << 20;
const MAGIC: &[u8; 4] = b"TLV1";
const ZSTD_MAGIC: &[u8; 4] = b"TLZ1";
const HEADER_BYTES: usize = 20;
const RECORD_HEAD_BYTES: usize = 5;
const CHECKSUM_BYTES: usize = 16;

#[path = "level_codec.rs"]
mod codec;
#[path = "level_block_index.rs"]
mod index;
pub(super) use index::BlockAt;
#[path = "level_file_block.rs"]
mod block;
use block::checked_block;

pub(super) struct LevelFile {
    path: PathBuf,
    first_id: usize,
    end_id: usize,
    waiting: usize,
    bytes: u64,
    pub(super) logical_bytes: u64,
    direct: bool,
    blocks: Vec<BlockAt>,
}

impl LevelFile {
    pub(super) fn owned_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            .saturating_add(self.path.capacity())
            .saturating_add(
                self.blocks
                    .capacity()
                    .saturating_mul(std::mem::size_of::<BlockAt>()),
            )
    }

    pub(super) fn waiting(&self) -> usize {
        self.waiting
    }

    #[cfg(test)]
    pub(super) fn bytes(&self) -> u64 {
        self.bytes
    }

    pub(super) fn records(&self) -> usize {
        self.end_id - self.first_id
    }

    pub(super) fn damage_for_test(&self) {
        static DAMAGE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        if !*DAMAGE.get_or_init(|| crate::test_hook!(os "LEVEL_DAMAGE").is_some()) {
            return;
        }
        if let Ok(mut bytes) = fs::read(&self.path)
            && let Some(last) = bytes.last_mut()
        {
            *last ^= 0xff;
            let _ = fs::write(&self.path, bytes);
        }
    }

    pub(super) fn remove(self) -> u64 {
        if fs::remove_file(&self.path).is_ok() {
            self.bytes
        } else {
            0
        }
    }
}

#[path = "level_file_util.rs"]
mod util;
use util::{cannot_write, checksum, damaged};

enum Output {
    Buffered(File),
    Direct(DirectWriter),
}

enum Input {
    Buffered(File),
    Direct(DirectReader),
}

impl Read for Input {
    fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
        match self {
            Self::Buffered(file) => {
                super::io_sites::count(super::io_sites::Site::LevelStream, out.len());
                file.read(out)
            }
            Self::Direct(reader) => reader.read(out),
        }
    }
}

pub(super) struct LevelWriter {
    file: Output,
    path: PathBuf,
    block: Vec<u8>,
    block_first: usize,
    block_position: usize,
    count: u32,
    first_id: usize,
    blocks: Vec<BlockAt>,
    next_id: usize,
    waiting: usize,
    bytes: u64,
    encoder: codec::Encoder,
    logical_bytes: u64,
}

impl LevelWriter {
    pub(super) fn owned_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            .saturating_add(self.path.capacity())
            .saturating_add(self.block.capacity())
            .saturating_add(self.encoder.owned_bytes())
            .saturating_add(
                self.blocks
                    .capacity()
                    .saturating_mul(std::mem::size_of::<BlockAt>()),
            )
            .saturating_add(if let Output::Direct(writer) = &self.file {
                direct_io::WRITER_BYTES.saturating_add(writer.metadata_bytes())
            } else {
                0
            })
    }

    pub(super) fn create(path: PathBuf, first_id: usize, direct: bool) -> Result<Self, String> {
        crate::ledger_scope!(Level);
        let file = if direct {
            DirectWriter::create(path.clone()).map(Output::Direct)
        } else {
            OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(&path)
                .map(Output::Buffered)
        };
        Self::with_output(path, first_id, file)
    }

    #[cfg(test)]
    pub(super) fn with_writer(path: PathBuf, first_id: usize, writer: DirectWriter) -> Self {
        Self::with_output(path, first_id, Ok(Output::Direct(writer))).unwrap()
    }

    fn with_output(
        path: PathBuf,
        first_id: usize,
        file: std::io::Result<Output>,
    ) -> Result<Self, String> {
        crate::ledger_scope!(Level);
        let file = file.map_err(|error| {
            format!(
                "cannot create native level file {}: {error}",
                path.display()
            )
        })?;
        Ok(Self {
            file,
            path,
            block: vec![0; HEADER_BYTES],
            block_first: first_id,
            block_position: 0,
            count: 0,
            first_id,
            blocks: Vec::new(),
            next_id: first_id,
            waiting: 0,
            bytes: 0,
            encoder: Default::default(),
            logical_bytes: 0,
        })
    }

    pub(super) fn next_id(&self) -> usize {
        self.next_id
    }

    pub(super) fn set_compression(&mut self, enabled: bool) {
        self.encoder.enabled = enabled;
    }

    pub(super) fn push(
        &mut self,
        id: usize,
        flags: u8,
        state: &[u8],
        reserve: &mut dyn FnMut(u64) -> Result<(), String>,
    ) -> Result<(), String> {
        crate::ledger_scope!(Level);
        if id != self.next_id {
            return Err(format!(
                "native level file {}: record {id} comes where record {} belongs",
                self.path.display(),
                self.next_id
            ));
        }
        let length = u32::try_from(state.len())
            .map_err(|_| "native encoded state is larger than 4 GiB".to_string())?;
        let size = RECORD_HEAD_BYTES + state.len();
        if self.count > 0 && self.block.len() + size + CHECKSUM_BYTES > BLOCK_BYTES {
            self.flush(reserve)?;
        }
        if self.count == 0 {
            self.block_first = id;
            self.block_position = self.waiting;
        }
        self.block.extend_from_slice(&length.to_le_bytes());
        self.block.push(flags);
        self.block.extend_from_slice(state);
        self.count += 1;
        self.next_id += 1;
        if flags & QUEUED != 0 {
            self.waiting += 1;
        }
        Ok(())
    }

    fn flush(&mut self, reserve: &mut dyn FnMut(u64) -> Result<(), String>) -> Result<(), String> {
        crate::ledger_scope!(Level);
        if self.count == 0 {
            return Ok(());
        }
        let records = u32::try_from(self.block.len() - HEADER_BYTES)
            .map_err(|_| "native level block is larger than 4 GiB".to_string())?;
        self.block[..4].copy_from_slice(MAGIC);
        self.block[4..12].copy_from_slice(&(self.block_first as u64).to_le_bytes());
        self.block[12..16].copy_from_slice(&self.count.to_le_bytes());
        self.block[16..20].copy_from_slice(&records.to_le_bytes());
        self.logical_bytes += (self.block.len() + CHECKSUM_BYTES) as u64;
        self.encoder.encode(&mut self.block)?;
        let sum = checksum(&self.block);
        self.block.extend_from_slice(&sum);
        reserve(self.block.len() as u64)?;
        let written = match &mut self.file {
            Output::Buffered(file) => {
                let started = Instant::now();
                let written = if direct_io::fails_for_test() {
                    Err(std::io::Error::other(concat!(
                        "write refused (",
                        crate::test_hook!(name "DIRECT_IO_FAIL_AT"),
                        ")"
                    )))
                } else {
                    super::io_sites::count_write(
                        super::io_sites::WSite::LevelBlock,
                        self.block.len(),
                    );
                    file.write_all(&self.block)
                };
                direct_io::add_io(started);
                written
            }
            Output::Direct(writer) => writer.write(&self.block),
        };
        written.map_err(|error| cannot_write(&self.path, error))?;
        self.blocks.push(BlockAt {
            first_id: self.block_first as u64,
            first_position: self.block_position as u64,
            offset: self.bytes,
            records_bytes: records,
        });
        self.bytes += self.block.len() as u64;
        self.block.clear();
        self.block.resize(HEADER_BYTES, 0);
        self.count = 0;
        Ok(())
    }

    pub(super) fn abandon(self) -> u64 {
        let path = self.path.clone();
        let bytes = self.bytes;
        drop(self);
        if fs::remove_file(path).is_ok() {
            bytes
        } else {
            0
        }
    }

    pub(super) fn finish(
        mut self,
        reserve: &mut dyn FnMut(u64) -> Result<(), String>,
    ) -> Result<LevelFile, String> {
        crate::phase_span!(WRITER_FINISH);
        crate::ledger_scope!(Level);
        self.flush(reserve)?;
        let direct = match self.file {
            Output::Buffered(_) => false,
            Output::Direct(writer) => {
                let started = Instant::now();
                let finished = writer.finish();
                direct_io::add_io(started);
                finished.map_err(|error| cannot_write(&self.path, error))?;
                true
            }
        };
        crate::observe::engine_event("level_file_written", || {
            serde_json::json!({
                "file": self.path.file_name().and_then(|name| name.to_str()),
                "logical_bytes": self.logical_bytes,
                "physical_bytes": self.bytes,
                "blocks": self.blocks.len(),
                "compressed_blocks": self.encoder.compressed_blocks,
                "compress_cpu_ns": self.encoder.cpu.total,
            })
        });
        Ok(LevelFile {
            path: self.path,
            first_id: self.first_id,
            end_id: self.next_id,
            waiting: self.waiting,
            bytes: self.bytes,
            logical_bytes: self.logical_bytes,
            direct,
            blocks: self.blocks,
        })
    }
}

pub(super) enum LevelRead {
    Block(Vec<(usize, EncodedState)>),
    End,
    Stopped,
}

pub(super) struct LevelReader<'a> {
    file: Input,
    path: PathBuf,
    next_id: usize,
    end_id: usize,
    buffer: Vec<u8>,
    unread: u64,
    file_bytes: u64,
    blocks: &'a [BlockAt],
    decoder: codec::Decoder,
}

impl<'a> LevelReader<'a> {
    pub(super) fn owned_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            .saturating_add(self.path.capacity())
            .saturating_add(self.buffer.capacity())
            .saturating_add(self.decoder.owned_bytes())
            .saturating_add(if matches!(&self.file, Input::Direct(_)) {
                direct_io::READER_BYTES.saturating_add(self.path.capacity())
            } else {
                0
            })
    }

    pub(super) fn open(level: &'a LevelFile) -> Result<Self, String> {
        crate::ledger_scope!(Level);
        let cannot_open = |error| {
            format!(
                "cannot open native level file {}: {error}",
                level.path.display()
            )
        };
        let file = File::open(&level.path).map_err(cannot_open)?;
        let unread = file
            .metadata()
            .map_err(|error| damaged(&level.path, error))?
            .len();
        let file = if level.direct {
            drop(file);
            Input::Direct(DirectReader::open(&level.path, unread).map_err(cannot_open)?)
        } else {
            Input::Buffered(file)
        };
        Ok(Self {
            file,
            path: level.path.clone(),
            next_id: level.first_id,
            end_id: level.end_id,
            buffer: Vec::new(),
            unread,
            file_bytes: level.bytes,
            blocks: &level.blocks,
            decoder: Default::default(),
        })
    }

    pub(super) fn next_block(&mut self, stop: &dyn Fn() -> bool) -> Result<LevelRead, String> {
        crate::phase_span!(READ);
        crate::ledger_scope!(Level);
        if self.next_id == self.end_id {
            let mut extra = [0u8; 1];
            return match self.file.read(&mut extra) {
                Ok(0) => Ok(LevelRead::End),
                Ok(_) => Err(damaged(&self.path, "it has bytes after its last record")),
                Err(error) => Err(damaged(&self.path, error)),
            };
        }
        if stop() {
            return Ok(LevelRead::Stopped);
        }
        let (place, tail) = self
            .blocks
            .split_first()
            .ok_or_else(|| damaged(&self.path, "no indexed block"))?;
        let count = tail
            .first()
            .map_or(self.end_id as u64, |next| next.first_id)
            - place.first_id;
        let physical = tail.first().map_or(self.file_bytes, |next| next.offset) - place.offset;
        if physical > self.unread {
            return Err(damaged(
                &self.path,
                format!(
                    "block of state {} is longer than the rest of the file",
                    self.next_id
                ),
            ));
        }
        let states = checked_block(
            &mut self.file,
            &self.path,
            *place,
            count,
            physical,
            &mut self.buffer,
            &mut self.decoder,
        )?;
        self.next_id += count as usize;
        self.unread -= physical;
        self.blocks = tail;
        Ok(LevelRead::Block(states))
    }
}

#[cfg(test)]
#[path = "level_file_tests.rs"]
mod tests;
