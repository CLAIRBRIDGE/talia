use super::*;
use crate::explore::worker_panic::LockAny;
use std::io;
use std::path::Path;
use std::sync::{Condvar, mpsc};
#[path = "direct_read.rs"]
mod read;
pub(in crate::explore) use read::DirectReader;

pub(in crate::explore) const BLOCK: usize = 1 << 20;
const ALIGN: usize = 4096;
const BLOCKS_PER_FILE: usize = 8;
const BLOCK_RAM: usize = BLOCK + ALIGN;
pub(in crate::explore) const WRITER_BYTES: usize = BLOCKS_PER_FILE * BLOCK_RAM;
pub(in crate::explore) const READER_BYTES: usize = 4 * BLOCK_RAM;

pub(in crate::explore) const AVAILABLE: bool = cfg!(all(feature = "native", target_os = "linux"));

pub(in crate::explore) fn wanted(options: &Options) -> bool {
    AVAILABLE && options.direct_io && !options.disabled_optimizations.direct_io
}

static IO_NS: AtomicU64 = AtomicU64::new(0);

pub(in crate::explore) fn io_ns() -> u64 {
    IO_NS.load(Ordering::Relaxed)
}

pub(in crate::explore) fn add_io(started: Instant) {
    IO_NS.fetch_add(started.elapsed().as_nanos() as u64, Ordering::Relaxed);
}

#[path = "direct_io_hooks.rs"]
mod hooks;
pub(in crate::explore) use hooks::fails_for_test;
use hooks::refused_for_test;

struct Block {
    bytes: Vec<u8>,
    start: usize,
}

#[cfg(test)]
thread_local! {
    static FAIL_BLOCK_ALLOCATION: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
pub(in crate::explore) fn fail_next_block_allocation() {
    FAIL_BLOCK_ALLOCATION.set(true);
}

impl Block {
    fn new() -> io::Result<Self> {
        let capacity = BLOCK_RAM;
        #[cfg(test)]
        let capacity = if FAIL_BLOCK_ALLOCATION.replace(false) {
            usize::MAX
        } else {
            capacity
        };
        let layout =
            std::alloc::Layout::array::<u8>(capacity).map_err(|_| io::ErrorKind::OutOfMemory)?;
        // SAFETY: the layout has a size above zero; a null pointer is an error; a `Vec<u8>` of
        // this capacity and length owns memory of this layout.
        let bytes = unsafe {
            let pointer = std::alloc::alloc_zeroed(layout);
            if pointer.is_null() {
                return Err(io::ErrorKind::OutOfMemory.into());
            }
            Vec::from_raw_parts(pointer, BLOCK_RAM, BLOCK_RAM)
        };
        let start = bytes.as_ptr().align_offset(ALIGN);
        Ok(Self { bytes, start })
    }

    fn get(&self) -> &[u8] {
        &self.bytes[self.start..self.start + BLOCK]
    }

    fn get_mut(&mut self) -> &mut [u8] {
        &mut self.bytes[self.start..self.start + BLOCK]
    }
}

fn set_direct(options: &mut OpenOptions) {
    #[cfg(all(feature = "native", target_os = "linux"))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_DIRECT);
    }
    #[cfg(not(all(feature = "native", target_os = "linux")))]
    let _ = options;
}

fn refuses_direct(error: &io::Error) -> bool {
    error.kind() == io::ErrorKind::InvalidInput
}

fn fell_back(path: &Path, cause: &io::Error) {
    crate::observe::engine_event("direct_io", || {
        serde_json::json!({
            "path": path.display().to_string(),
            "direct": false,
            "cause": cause.to_string(),
        })
    });
}

fn open(path: &Path, create: bool, refuse: bool) -> io::Result<(File, bool)> {
    let mut options = OpenOptions::new();
    if create {
        options.write(true).create_new(true);
    } else {
        options.read(true);
    }
    let mut direct = options.clone();
    set_direct(&mut direct);
    let result = if refuse {
        Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            concat!(
                "O_DIRECT refused (",
                crate::test_hook!(name "REFUSE_DIRECT_IO"),
                ")"
            ),
        ))
    } else {
        direct.open(path)
    };
    match result {
        Ok(file) => Ok((file, true)),
        Err(error) if refuses_direct(&error) => {
            fell_back(path, &error);
            if create {
                options.create_new(false).create(true).truncate(true);
            }
            options.open(path).map(|file| (file, false))
        }
        Err(error) => Err(error),
    }
}

#[derive(Default)]
struct Progress {
    written: u64,
    error: Option<(io::ErrorKind, String)>,
}

type Tracker = Arc<(Mutex<Progress>, Condvar)>;

fn thread_error(shared: &Tracker) -> io::Error {
    match &shared.0.lock_any().error {
        Some((kind, text)) => io::Error::new(*kind, text.clone()),
        None => io::Error::other("the writer thread of the file ended"),
    }
}

pub(in crate::explore) struct DirectWriter {
    path: Arc<PathBuf>,
    open: Option<Block>,
    filled: usize,
    sent: u64,
    length: u64,
    blocks: usize,
    max_blocks: usize,
    work: Option<mpsc::Sender<(Block, usize)>>,
    free: mpsc::Receiver<Block>,
    shared: Tracker,
    thread: Option<thread::JoinHandle<()>>,
    failure: Option<io::ErrorKind>,
}

impl DirectWriter {
    pub(in crate::explore) fn create(path: PathBuf) -> io::Result<Self> {
        Self::create_with(path, refused_for_test())
    }

    pub(in crate::explore) fn create_with(path: PathBuf, refuse: bool) -> io::Result<Self> {
        let (file, direct) = open(&path, true, refuse)?;
        Self::with_file(path, file, direct)
    }

    pub(in crate::explore) fn create_bounded(path: PathBuf, blocks: usize) -> io::Result<Self> {
        let block = Block::new()?;
        let mut writer = Self::create(path)?;
        writer.max_blocks = blocks.clamp(1, BLOCKS_PER_FILE);
        writer.open = Some(block);
        writer.blocks = 1;
        Ok(writer)
    }

    pub(in crate::explore) fn with_file(
        path: PathBuf,
        file: File,
        direct: bool,
    ) -> io::Result<Self> {
        let (work, blocks) = mpsc::channel();
        let (give_back, free) = mpsc::channel();
        let shared: Tracker = Arc::default();
        let path = Arc::new(path);
        let thread = {
            let (path, shared) = (Arc::clone(&path), Arc::clone(&shared));
            thread::Builder::new()
                .name("talia-direct-write".into())
                .spawn(move || {
                    write_blocks(file, path.as_path(), direct, blocks, give_back, &shared)
                })?
        };
        Ok(Self {
            path,
            open: None,
            filled: 0,
            sent: 0,
            length: 0,
            blocks: 0,
            max_blocks: BLOCKS_PER_FILE,
            work: Some(work),
            free,
            shared,
            thread: Some(thread),
            failure: None,
        })
    }

    pub(in crate::explore) fn len(&self) -> u64 {
        self.length
    }

    pub(in crate::explore) fn sent(&self) -> u64 {
        self.sent
    }

    pub(in crate::explore) fn tail(&self) -> &[u8] {
        self.open
            .as_ref()
            .map_or(&[][..], |block| &block.get()[..self.filled])
    }

    pub(in crate::explore) fn metadata_bytes(&self) -> usize {
        let progress = self.shared.0.lock_any();
        memory::arc_bytes(&self.path)
            .saturating_add(self.path.capacity())
            .saturating_add(memory::arc_bytes(&self.shared))
            .saturating_add(
                progress
                    .error
                    .as_ref()
                    .map_or(0, |(_, text)| text.capacity()),
            )
    }

    pub(in crate::explore) fn memory_bytes(&self) -> usize {
        self.blocks * BLOCK_RAM
    }

    pub(in crate::explore) fn write(&mut self, bytes: &[u8]) -> io::Result<()> {
        crate::ledger_scope!(Storage);
        self.check_failure()?;
        let result = self.append(bytes);
        if let Err(error) = &result {
            self.failure = Some(error.kind());
        }
        result
    }

    fn check_failure(&self) -> io::Result<()> {
        self.failure.map_or(Ok(()), |kind| Err(kind.into()))
    }

    fn append(&mut self, mut bytes: &[u8]) -> io::Result<()> {
        self.length
            .checked_add(bytes.len() as u64)
            .and_then(|length| length.checked_next_multiple_of(ALIGN as u64))
            .ok_or(io::ErrorKind::FileTooLarge)?;
        while !bytes.is_empty() {
            if self.open.is_none() {
                self.open = Some(self.free_block()?);
                self.filled = 0;
            }
            let block = self.open.as_mut().expect("an open block");
            let count = (BLOCK - self.filled).min(bytes.len());
            block.get_mut()[self.filled..self.filled + count].copy_from_slice(&bytes[..count]);
            self.filled += count;
            self.length += count as u64;
            bytes = &bytes[count..];
            if self.filled == BLOCK {
                self.send()?;
            }
        }
        Ok(())
    }

    fn free_block(&mut self) -> io::Result<Block> {
        if let Ok(block) = self.free.try_recv() {
            return Ok(block);
        }
        if self.blocks < self.max_blocks {
            let block = Block::new()?;
            self.blocks += 1;
            return Ok(block);
        }
        let started = Instant::now();
        let block = self.free.recv();
        add_io(started);
        block.map_err(|_| thread_error(&self.shared))
    }

    fn send(&mut self) -> io::Result<()> {
        self.check_failure()?;
        let Some(mut block) = self.open.take().filter(|_| self.filled != 0) else {
            return Ok(());
        };
        let padded = self.filled.next_multiple_of(ALIGN);
        block.get_mut()[self.filled..padded].fill(0);
        self.filled = 0;
        let work = self.work.as_ref().expect("the writer is open");
        work.send((block, padded))
            .map_err(|_| thread_error(&self.shared))?;
        self.sent += padded as u64;
        Ok(())
    }

    pub(in crate::explore) fn wait_written(&self, end: u64) -> io::Result<()> {
        self.check_failure()?;
        let (lock, wake) = &*self.shared;
        let mut progress = lock.lock_any();
        if progress.written >= end {
            return Ok(());
        }
        let started = Instant::now();
        while progress.written < end && progress.error.is_none() {
            progress = wake.wait(progress).unwrap();
        }
        add_io(started);
        if progress.written >= end {
            return Ok(());
        }
        let (kind, text) = progress.error.clone().expect("an error ended the wait");
        Err(io::Error::new(kind, text))
    }

    pub(in crate::explore) fn finish(mut self) -> io::Result<u64> {
        self.send()?;
        self.wait_written(self.sent)?;
        drop(self.work.take());
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
        if self.sent != self.length {
            OpenOptions::new()
                .write(true)
                .open(self.path.as_path())?
                .set_len(self.length)?;
        }
        Ok(self.length)
    }
}

impl Drop for DirectWriter {
    fn drop(&mut self) {
        drop(self.work.take());
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

fn write_blocks(
    mut file: File,
    path: &Path,
    mut direct: bool,
    blocks: mpsc::Receiver<(Block, usize)>,
    give_back: mpsc::Sender<Block>,
    shared: &Tracker,
) {
    struct Ended<'a>(&'a Tracker);
    impl Drop for Ended<'_> {
        fn drop(&mut self) {
            let (lock, wake) = &**self.0;
            if let Ok(mut progress) = lock.lock() {
                progress.error.get_or_insert((
                    io::ErrorKind::Other,
                    "the writer thread of the file ended".into(),
                ));
            }
            wake.notify_all();
        }
    }
    let _ended = Ended(shared);
    let (lock, wake) = &**shared;
    let mut at = 0u64;
    for (block, length) in blocks {
        let bytes = &block.get()[..length];
        let mut result = if fails_for_test() {
            Err(io::Error::other(concat!(
                "write refused (",
                crate::test_hook!(name "DIRECT_IO_FAIL_AT"),
                ")"
            )))
        } else {
            super::io_sites::count_write(super::io_sites::WSite::Direct, bytes.len());
            file.write_all(bytes)
        };
        if direct && result.as_ref().is_err_and(refuses_direct) {
            fell_back(path, result.as_ref().unwrap_err());
            direct = false;
            result = OpenOptions::new()
                .write(true)
                .open(path)
                .and_then(|mut again| {
                    again.seek(SeekFrom::Start(at))?;
                    again.write_all(bytes)?;
                    file = again;
                    Ok(())
                });
        }
        if let Err(error) = result {
            lock.lock_any().error = Some((error.kind(), error.to_string()));
            wake.notify_all();
            return;
        }
        at += length as u64;
        lock.lock_any().written = at;
        wake.notify_all();
        if give_back.send(block).is_err() {
            return;
        }
    }
}

#[cfg(test)]
#[path = "direct_io_tests.rs"]
mod tests;
