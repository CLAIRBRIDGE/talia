use super::*;

const fn column_buffer_bytes(width: usize) -> usize {
    if cfg!(target_os = "macos") && matches!(width, 8 | OFFSET_ROW_BYTES) {
        super::TAIL_FLUSH
    } else {
        direct_io::BLOCK
    }
}

#[path = "columns_io.rs"]
mod file_io;
use file_io::{read_at, write_at};

pub(in super::super) struct FixedColumn<const W: usize> {
    file: File,
    path: PathBuf,
    written: usize,
    buffer: Vec<u8>,
    direct: Option<direct_io::DirectWriter>,
}

impl<const W: usize> FixedColumn<W> {
    pub(in super::super) fn create(path: PathBuf) -> Result<Self, String> {
        Self::create_for(path, false)
    }

    pub(in super::super) fn create_for(path: PathBuf, direct: bool) -> Result<Self, String> {
        let cannot = |error| format!("cannot create native column {}: {error}", path.display());
        let (file, direct) = if direct {
            let writer = direct_io::DirectWriter::create(path.clone()).map_err(cannot)?;
            (File::open(&path).map_err(cannot)?, Some(writer))
        } else {
            let file = OpenOptions::new()
                .create_new(true)
                .read(true)
                .write(true)
                .open(&path)
                .map_err(cannot)?;
            (file, None)
        };
        Ok(Self {
            file,
            path,
            written: 0,
            buffer: Vec::new(),
            direct,
        })
    }

    pub(in super::super) fn len(&self) -> usize {
        match &self.direct {
            Some(writer) => writer.len() as usize / W,
            None => self.written + self.buffer.len() / W,
        }
    }

    fn cannot_write(&self, error: std::io::Error) -> String {
        format!(
            "cannot write native column {}: {error}",
            self.path.display()
        )
    }

    pub(in super::super) fn push(&mut self, row: [u8; W]) -> Result<(), String> {
        if let Some(writer) = &mut self.direct {
            let written = writer.write(&row);
            return written.map_err(|error| self.cannot_write(error));
        }
        self.buffer.extend_from_slice(&row);
        if self.buffer.len() >= column_buffer_bytes(W) {
            self.flush()?;
        }
        Ok(())
    }

    pub(in super::super) fn flush(&mut self) -> Result<(), String> {
        if self.direct.is_some() || self.buffer.is_empty() {
            return Ok(());
        }
        let started = Instant::now();
        let written = write_at(&self.file, &self.buffer, (self.written * W) as u64);
        direct_io::add_io(started);
        written.map_err(|error| self.cannot_write(error))?;
        self.written += self.buffer.len() / W;
        self.buffer.clear();
        Ok(())
    }

    fn file_rows(&self, first: usize, end: usize) -> Result<(usize, &[u8]), String> {
        let Some(writer) = &self.direct else {
            return Ok((self.written, &self.buffer));
        };
        let sent = writer.sent() as usize / W;
        if first < sent {
            writer
                .wait_written((end.min(sent) * W) as u64)
                .map_err(|error| self.cannot_write(error))?;
        }
        Ok((sent, writer.tail()))
    }

    pub(in super::super) fn get(&self, id: usize) -> Result<Option<[u8; W]>, String> {
        let mut row = [0; W];
        if id >= self.len() {
            return Ok(None);
        }
        let (written, buffer) = self.file_rows(id, id + 1)?;
        if id >= written {
            let at = (id - written) * W;
            row.copy_from_slice(&buffer[at..at + W]);
        } else {
            read_at(&self.file, &mut row, (id * W) as u64).map_err(|error| {
                format!(
                    "cannot read row {id} of native column {}: {error}",
                    self.path.display()
                )
            })?;
        }
        Ok(Some(row))
    }

    pub(in super::super) fn metadata_bytes(&self) -> usize {
        self.path
            .capacity()
            .saturating_add(self.buffer.capacity())
            .saturating_add(
                self.direct
                    .as_ref()
                    .map_or(0, direct_io::DirectWriter::metadata_bytes),
            )
    }

    pub(in super::super) fn memory_bytes(&self) -> usize {
        self.metadata_bytes().saturating_add(
            self.direct
                .as_ref()
                .map_or(0, direct_io::DirectWriter::memory_bytes),
        )
    }

    pub(in super::super) fn get_rows(
        &self,
        first: usize,
        out: &mut [[u8; W]],
    ) -> Result<usize, String> {
        let count = out.len().min(self.len().saturating_sub(first));
        let out = &mut out[..count];
        let (written, buffer) = self.file_rows(first, first + count)?;
        let from_file = written.saturating_sub(first).min(count);
        if from_file > 0 {
            read_at(
                &self.file,
                out[..from_file].as_flattened_mut(),
                (first * W) as u64,
            )
            .map_err(|error| {
                format!(
                    "cannot read rows {first}..{} of native column {}: {error}",
                    first + from_file,
                    self.path.display()
                )
            })?;
        }
        if from_file < count {
            let at = (first + from_file - written) * W;
            out[from_file..]
                .as_flattened_mut()
                .copy_from_slice(&buffer[at..at + (count - from_file) * W]);
        }
        Ok(count)
    }
}

pub(in super::super) enum ParentTable {
    Memory(Vec<Option<Parent>>),
    Disk(FixedColumn<8>),
}

impl ParentTable {
    pub(in super::super) fn on_disk(&self) -> bool {
        matches!(self, Self::Disk(_))
    }
}

fn parent_row(parent: Option<Parent>) -> [u8; 8] {
    let mut row = [0; 8];
    if let Some(parent) = parent {
        row[..4].copy_from_slice(&parent.state.get().to_le_bytes());
        row[4..].copy_from_slice(&parent.label.to_le_bytes());
    }
    row
}

fn row_parent(row: [u8; 8]) -> Option<Parent> {
    let state = u32::from_le_bytes([row[0], row[1], row[2], row[3]]);
    std::num::NonZeroU32::new(state).map(|state| Parent {
        state,
        label: u32::from_le_bytes([row[4], row[5], row[6], row[7]]),
    })
}

const PARENT_RUN: usize = 4096;

pub(in super::super) struct ParentRows<'a> {
    table: &'a ParentTable,
    next: usize,
    end: usize,
    buffer: Vec<[u8; 8]>,
    first: usize,
}

impl Iterator for ParentRows<'_> {
    type Item = Result<Option<Parent>, String>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.next >= self.end {
            return None;
        }
        let id = self.next;
        self.next += 1;
        match self.table {
            ParentTable::Memory(parents) => Some(Ok(parents[id])),
            ParentTable::Disk(column) => {
                if id >= self.first + self.buffer.len() {
                    let count = PARENT_RUN.min(self.end - id);
                    self.buffer.resize(count, [0; 8]);
                    self.first = id;
                    match column.get_rows(id, &mut self.buffer) {
                        Ok(read) if read == count => {}
                        Ok(read) => {
                            self.next = self.end;
                            return Some(Err(format!(
                                "native column parents.col has {read} of {count} rows from {id}"
                            )));
                        }
                        Err(error) => {
                            self.next = self.end;
                            return Some(Err(error));
                        }
                    }
                }
                Some(Ok(row_parent(self.buffer[id - self.first])))
            }
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.end.saturating_sub(self.next);
        (left, Some(left))
    }
}

impl ParentTable {
    pub(in super::super) fn len(&self) -> usize {
        match self {
            Self::Memory(parents) => parents.len(),
            Self::Disk(column) => column.len(),
        }
    }

    pub(in super::super) fn memory_bytes(&self) -> usize {
        match self {
            Self::Memory(parents) => parents.capacity() * std::mem::size_of::<Option<Parent>>(),
            Self::Disk(column) => column.memory_bytes(),
        }
    }

    pub(in super::super) fn get(&self, id: usize) -> Result<Option<Option<Parent>>, String> {
        match self {
            Self::Memory(parents) => Ok(parents.get(id).copied()),
            Self::Disk(column) => Ok(column.get(id)?.map(row_parent)),
        }
    }

    pub(in super::super) fn push(&mut self, parent: Option<Parent>) -> Result<(), String> {
        match self {
            Self::Memory(parents) => {
                parents.push(parent);
                Ok(())
            }
            Self::Disk(column) => column.push(parent_row(parent)),
        }
    }

    pub(in super::super) fn rows(&self) -> ParentRows<'_> {
        ParentRows {
            table: self,
            next: 0,
            end: self.len(),
            buffer: Vec::new(),
            first: 0,
        }
    }

    pub(in super::super) fn in_memory(&mut self) -> &mut Vec<Option<Parent>> {
        match self {
            Self::Memory(parents) => parents,
            Self::Disk(_) => unreachable!("the parent links of this search are in memory"),
        }
    }

    #[cfg(test)]
    pub(in super::super) fn iter_in_memory(&self) -> std::slice::Iter<'_, Option<Parent>> {
        match self {
            Self::Memory(parents) => parents.iter(),
            Self::Disk(_) => unreachable!("the parent links of this search are in memory"),
        }
    }

    pub(in super::super) fn move_to_disk(
        &mut self,
        path: PathBuf,
        direct: bool,
    ) -> Result<(), String> {
        let Self::Memory(parents) = self else {
            return Ok(());
        };
        let mut column = FixedColumn::create_for(path, direct)?;
        for parent in parents.iter() {
            column.push(parent_row(*parent))?;
        }
        column.flush()?;
        *self = Self::Disk(column);
        Ok(())
    }
}

impl NativeSpill {
    pub(in super::super) fn release(&mut self, bytes: u64) {
        debug_assert!(bytes <= self.used);
        self.used = self.used.saturating_sub(bytes);
    }

    pub(in super::super) fn new(options: &Options) -> Result<Self, String> {
        let root = options
            .spill_directory
            .clone()
            .map(Ok)
            .unwrap_or_else(crate::tooling::cache_dir)?;
        fs::create_dir_all(&root).map_err(|error| {
            format!(
                "cannot create native spill root {}: {error}",
                root.display()
            )
        })?;
        super::spill_sweep::sweep(&root);
        let limit = options
            .disk_limit_bytes
            .map(Ok)
            .unwrap_or_else(|| crate::memory::default_disk_budget_bytes(&root))?;
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        let id = SPILL_ID.fetch_add(1, Ordering::Relaxed);
        let (path, lock) = super::spill_sweep::make(
            &root,
            &format!("native-spill-{}-{nonce}-{id}", std::process::id()),
        )?;
        crate::observe::account::folder_made(&path);
        Ok(Self {
            path,
            limit,
            used: 0,
            budget: options.budget.clone(),
            cleanup_reserved: false,
            lock,
        })
    }

    pub(in super::super) fn reserve(&mut self, bytes: u64, states: usize) -> Result<(), String> {
        if let Some(used) = self
            .used
            .checked_add(bytes)
            .filter(|&used| used <= self.limit)
        {
            self.used = used;
            if !self.cleanup_reserved && self.used >= 8 * 1024 * 1024 * 1024 {
                if let Some(budget) = &self.budget {
                    budget.reserve_cleanup(Duration::from_secs(3));
                }
                self.cleanup_reserved = true;
            }
            Ok(())
        } else {
            let mb = self.used >> 20;
            Err(format!(
                "spill disk limit reached at {states} states ({mb} MB)"
            ))
        }
    }
}

#[cfg(test)]
#[path = "columns_tests.rs"]
mod tests;

impl Drop for NativeSpill {
    fn drop(&mut self) {
        drop(self.lock.take());
        let directory = SpillDirectory(std::mem::take(&mut self.path));
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        if memory::cli_tables_active() {
            memory::retire_cli_spill(directory);
            return;
        }
        drop(directory);
    }
}
