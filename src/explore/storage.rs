use super::*;
use crate::explore::worker_panic::LockAny;
#[path = "columns.rs"]
mod columns;
#[path = "spill_sweep.rs"]
mod spill_sweep;
pub(super) use columns::{FixedColumn, ParentTable};
#[path = "offset_index.rs"]
mod offset_index;
use offset_index::{OFFSET_ROW_BYTES, OffsetIndex, OffsetTable};
#[path = "direct_io.rs"]
pub(super) mod direct_io;
#[path = "storage_read.rs"]
mod storage_read;
#[path = "storage_sizes.rs"]
mod storage_sizes;
#[path = "storage_tail.rs"]
mod storage_tail;
#[path = "table_spill.rs"]
mod table_spill;
use storage_tail::{TAIL_FLUSH, write_tail};
pub(super) use storage_tail::{Tail, sync_tail};
#[path = "trace_rows.rs"]
mod trace_rows;
pub(super) use storage_read::READ_FAILED;
pub(super) use trace_rows::{NO_INDEX, TraceRows};

pub(super) struct SpillDirectory(pub(super) PathBuf);

pub(super) enum Row {
    State(EncodedState),
    Fingerprint([u8; 16]),
}

impl Row {
    pub(super) fn new(state: &EncodedState, fingerprint: bool) -> Self {
        if fingerprint {
            Self::Fingerprint(EncodedState::fingerprint_row(state))
        } else {
            Self::State(state.clone())
        }
    }

    pub(super) fn state(&self) -> Option<&EncodedState> {
        match self {
            Self::State(state) => Some(state),
            Self::Fingerprint(_) => None,
        }
    }

    pub(super) fn bytes(&self) -> &[u8] {
        match self {
            Self::State(state) => state.as_bytes(),
            Self::Fingerprint(bytes) => bytes,
        }
    }

    pub(super) fn held_bytes(&self) -> usize {
        self.state().map_or(0, EncodedState::allocated_bytes)
    }
}

pub(super) enum StateTable {
    Memory(Vec<EncodedState>),
    Fingerprints(Vec<[u8; 16]>),
    Disk {
        file: Arc<Mutex<File>>,
        reader: Arc<File>,
        offsets: Arc<Mutex<OffsetIndex>>,
        bytes: u64,
        width: u32,
        tail: Arc<Mutex<Tail>>,
    },
    Rows(Arc<Mutex<FixedColumn<16>>>, usize),
    Trace(Box<Mutex<TraceRows>>, usize),
}

impl Drop for SpillDirectory {
    fn drop(&mut self) {
        let started = crate::observe::engine_log_on().then(Instant::now);
        let result = fs::remove_dir_all(&self.0);
        crate::observe::account::folder_removed(&self.0, result.is_ok());
        if let Some(started) = started {
            crate::observe::engine_event("spill_cleanup", || {
                serde_json::json!({
                    "ms": crate::observe::ms(started.elapsed()),
                    "ok": result.is_ok(),
                })
            });
        }
    }
}

impl StateTable {
    #[cfg(test)]
    pub(super) fn sync(&self) -> Result<(), String> {
        match self {
            Self::Disk { file, tail, .. } => sync_tail(file, tail),
            _ => Ok(()),
        }
    }

    pub(super) fn keep_prefix(&mut self, len: usize) {
        match self {
            Self::Memory(rows) => rows.truncate(len),
            Self::Fingerprints(rows) => rows.truncate(len),
            Self::Rows(_, count) | Self::Trace(_, count) => *count = len,
            Self::Disk {
                offsets,
                bytes,
                width,
                ..
            } => {
                if *width > 0 {
                    *bytes = len as u64 * u64::from(*width);
                } else {
                    offsets.lock_any().keep_prefix(len);
                }
            }
        }
    }

    pub(super) fn new() -> Self {
        Self::Memory(Vec::new())
    }

    pub(super) fn fingerprints() -> Self {
        Self::Fingerprints(Vec::new())
    }

    pub(super) fn is_resident(&self) -> bool {
        !matches!(self, Self::Disk { .. } | Self::Rows(..) | Self::Trace(..))
    }

    pub(super) fn spill_file_name(&self) -> &'static str {
        if matches!(self, Self::Fingerprints(_)) {
            "fp.col"
        } else {
            "states.bin"
        }
    }

    pub(super) fn resize_rows(&mut self, len: usize) {
        match self {
            Self::Memory(states) => {
                states.resize_with(len, || EncodedState::from_bytes(Vec::new()))
            }
            Self::Fingerprints(rows) => rows.resize(len, [0; 16]),
            Self::Disk { .. } | Self::Rows(..) | Self::Trace(..) => {
                unreachable!("only a resident table grows in place")
            }
        }
    }

    pub(super) fn set_row(&mut self, id: usize, row: Row) {
        match (self, row) {
            (Self::Memory(states), Row::State(state)) => states[id] = state,
            (Self::Fingerprints(rows), Row::Fingerprint(row)) => rows[id] = row,
            (Self::Disk { .. } | Self::Rows(..) | Self::Trace(..), _) => {
                unreachable!("only a resident table grows in place")
            }
            _ => unreachable!("a row of the other mode"),
        }
    }

    #[cfg(test)]
    pub(super) fn matches_fingerprint(&self, id: usize, state: &EncodedState) -> bool {
        let row = EncodedState::fingerprint_row(state);
        self.matches_fingerprint_row(id, &row)
    }

    pub(super) fn matches_fingerprint_row(&self, id: usize, row: &[u8; 16]) -> bool {
        match self {
            Self::Fingerprints(rows) => rows.get(id) == Some(row),
            Self::Trace(rows, count) => id < *count && rows.lock_any().matches(id, row),
            _ => self
                .get(id)
                .is_ok_and(|stored| stored.as_bytes() == row.as_slice()),
        }
    }

    pub(super) fn len(&self) -> usize {
        match self {
            Self::Memory(states) => states.len(),
            Self::Fingerprints(rows) => rows.len(),
            Self::Disk { bytes, width, .. } if *width > 0 => (*bytes / u64::from(*width)) as usize,
            Self::Disk { offsets, .. } => offsets.lock_any().len(),
            Self::Rows(_, count) | Self::Trace(_, count) => *count,
        }
    }

    pub(super) fn memory_capacity_bytes(&self) -> usize {
        match self {
            Self::Memory(states) => states.capacity() * std::mem::size_of::<EncodedState>(),
            Self::Fingerprints(rows) => rows.capacity() * std::mem::size_of::<[u8; 16]>(),
            Self::Disk {
                file,
                reader,
                offsets,
                tail,
                ..
            } => memory::arc_bytes(file)
                .saturating_add(memory::arc_bytes(reader))
                .saturating_add(memory::arc_bytes(offsets))
                .saturating_add(memory::arc_bytes(tail))
                .saturating_add(tail.lock_any().buf.capacity())
                .saturating_add(offsets.lock_any().memory_bytes()),
            Self::Rows(rows, _) => {
                memory::arc_bytes(rows).saturating_add(rows.lock_any().memory_bytes())
            }
            Self::Trace(rows, _) => {
                std::mem::size_of_val(rows.as_ref()).saturating_add(rows.lock_any().memory_bytes())
            }
        }
    }

    pub(super) fn row(&self, id: usize) -> Option<&EncodedState> {
        match self {
            Self::Memory(states) => states.get(id),
            Self::Fingerprints(_) | Self::Disk { .. } | Self::Rows(..) | Self::Trace(..) => None,
        }
    }

    pub(super) fn disk_bytes(&self) -> u64 {
        match self {
            Self::Memory(_) | Self::Fingerprints(_) => 0,
            Self::Disk {
                bytes,
                width,
                offsets,
                ..
            } => {
                *bytes
                    + if *width == 0 {
                        offsets.lock_any().len() as u64 * OFFSET_ROW_BYTES as u64
                    } else {
                        0
                    }
            }
            Self::Rows(_, count) => *count as u64 * 16,
            Self::Trace(_, count) => *count as u64 * 12,
        }
    }

    fn place(
        offsets: &Mutex<OffsetIndex>,
        width: u32,
        bytes: u64,
        id: usize,
    ) -> Result<(u64, u32), String> {
        if width > 0 {
            let offset = id as u64 * u64::from(width);
            return (offset < bytes)
                .then_some((offset, width))
                .ok_or_else(|| format!("native disk state table has no state {id}"));
        }
        offsets
            .lock()
            .map_err(|_| "native spill offsets lock was poisoned")?
            .get(id)
    }

    pub(super) fn get(&self, id: usize) -> Result<EncodedState, String> {
        match self {
            Self::Memory(states) => states
                .get(id)
                .cloned()
                .ok_or_else(|| format!("native state table has no state {id}")),
            Self::Fingerprints(rows) => rows
                .get(id)
                .map(|row| EncodedState::from_slice(row))
                .ok_or_else(|| format!("native state table has no state {id}")),
            Self::Disk {
                file,
                offsets,
                bytes,
                width,
                tail,
                ..
            } => {
                sync_tail(file, tail)?;
                let (offset, length) = Self::place(offsets, *width, *bytes, id)?;
                let mut bytes = vec![0; length as usize];
                let mut file = file
                    .lock()
                    .map_err(|_| "native spill file lock was poisoned")?;
                super::io_sites::count(super::io_sites::Site::StorageState, bytes.len());
                file.seek(SeekFrom::Start(offset))
                    .and_then(|_| file.read_exact(&mut bytes))
                    .map_err(|error| format!("cannot read native spilled state {id}: {error}"))?;
                Ok(EncodedState::from_bytes(bytes))
            }
            Self::Rows(rows, _) => rows
                .lock()
                .map_err(|_| "native spill rows lock was poisoned")?
                .get(id)?
                .map(|row| EncodedState::from_slice(&row))
                .ok_or_else(|| format!("native state table has no state {id}")),
            Self::Trace(..) => Err(format!(
                "native state table holds no fingerprint of state {id}"
            )),
        }
    }

    pub(super) fn equals_until(
        &self,
        id: usize,
        state: &EncodedState,
        stop: &dyn Fn() -> bool,
        parallel: bool,
    ) -> Result<Option<bool>, String> {
        match self {
            Self::Memory(states) => states
                .get(id)
                .map(|stored| Some(stored == state))
                .ok_or_else(|| format!("native state table has no state {id}")),
            Self::Fingerprints(rows) => rows
                .get(id)
                .map(|stored| Some(stored.as_slice() == state.as_bytes()))
                .ok_or_else(|| format!("native state table has no state {id}")),
            Self::Disk {
                file,
                reader,
                offsets,
                bytes,
                width,
                tail,
            } => {
                if stop() {
                    return Ok(None);
                }
                sync_tail(file, tail)?;
                let (offset, length) = Self::place(offsets, *width, *bytes, id)?;
                if length as usize != state.as_bytes().len() {
                    return Ok(Some(false));
                }
                let mut scratch = [0u8; 4096];
                for (index, expected) in state.as_bytes().chunks(scratch.len()).enumerate() {
                    if stop() {
                        return Ok(None);
                    }
                    let position = offset + (index * scratch.len()) as u64;
                    let actual = &mut scratch[..expected.len()];
                    #[cfg(unix)]
                    if parallel {
                        use std::os::unix::fs::FileExt;
                        super::io_sites::count(super::io_sites::Site::StorageChunk, actual.len());
                        reader.read_exact_at(actual, position).map_err(|error| {
                            format!("cannot read native spilled state {id}: {error}")
                        })?;
                    } else {
                        let mut file = file
                            .lock()
                            .map_err(|_| "native spill file lock was poisoned")?;
                        if stop() {
                            return Ok(None);
                        }
                        file.seek(SeekFrom::Start(position))
                            .and_then(|_| file.read_exact(actual))
                            .map_err(|error| {
                                format!("cannot read native spilled state {id}: {error}")
                            })?;
                    }
                    #[cfg(not(unix))]
                    {
                        let _ = (reader, parallel);
                        let mut file = file
                            .lock()
                            .map_err(|_| "native spill file lock was poisoned")?;
                        if stop() {
                            return Ok(None);
                        }
                        file.seek(SeekFrom::Start(position))
                            .and_then(|_| file.read_exact(actual))
                            .map_err(|error| {
                                format!("cannot read native spilled state {id}: {error}")
                            })?;
                    }
                    if actual != expected {
                        return Ok(Some(false));
                    }
                }
                Ok((!stop()).then_some(true))
            }
            Self::Rows(..) => {
                if stop() {
                    return Ok(None);
                }
                Ok(Some(self.get(id)?.as_bytes() == state.as_bytes()))
            }
            Self::Trace(..) => unreachable!("the flat seen set compares no row"),
        }
    }

    pub(super) fn push(&mut self, row: Row) -> Result<u64, String> {
        self.push_indexed(row, NO_INDEX)
    }

    pub(super) fn push_indexed(&mut self, row: Row, index: u32) -> Result<u64, String> {
        match (self, row) {
            (Self::Memory(states), Row::State(state)) => {
                states.push(state);
                Ok(0)
            }
            (Self::Fingerprints(rows), Row::Fingerprint(row)) => {
                rows.push(row);
                Ok(0)
            }
            (
                Self::Disk {
                    file,
                    offsets,
                    bytes,
                    width,
                    tail,
                    ..
                },
                row,
            ) => {
                let data = row.bytes();
                let length = u32::try_from(data.len())
                    .map_err(|_| "native encoded state is larger than 4 GiB")?;
                {
                    let mut waiting = tail
                        .lock()
                        .map_err(|_| "native spill tail lock was poisoned")?;
                    if waiting.buf.is_empty() {
                        waiting.at = *bytes;
                    }
                    waiting.buf.extend_from_slice(data);
                    if waiting.buf.len() >= TAIL_FLUSH {
                        write_tail(file, &mut waiting)?;
                    }
                }
                if *width == 0 {
                    offsets
                        .lock()
                        .map_err(|_| "native spill offsets lock was poisoned")?
                        .push(*bytes, length)?;
                }
                *bytes = bytes
                    .checked_add(u64::from(length))
                    .ok_or_else(|| "native spill offset overflow".to_string())?;
                Ok(u64::from(length)
                    + if *width == 0 {
                        OFFSET_ROW_BYTES as u64
                    } else {
                        0
                    })
            }
            (Self::Rows(rows, count), Row::Fingerprint(row)) => {
                rows.lock()
                    .map_err(|_| "native spill rows lock was poisoned")?
                    .push(row)?;
                *count += 1;
                Ok(16)
            }
            (Self::Trace(rows, count), Row::Fingerprint(row)) => {
                rows.get_mut()
                    .map_err(|_| "native trace rows lock was poisoned")?
                    .push(&row, index)?;
                *count += 1;
                Ok(12)
            }
            _ => unreachable!("a row of the other mode"),
        }
    }
}
