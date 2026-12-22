use super::*;

pub(in crate::explore) struct Tail {
    pub(super) buf: Vec<u8>,
    pub(super) at: u64,
}

impl Tail {
    pub(in crate::explore) fn new(at: u64) -> Self {
        Self {
            buf: Vec::new(),
            at,
        }
    }
}

pub(super) const TAIL_FLUSH: usize = 256 * 1024;

pub(super) fn write_tail(file: &Mutex<File>, tail: &mut Tail) -> Result<(), String> {
    if tail.buf.is_empty() {
        return Ok(());
    }
    let file = file
        .lock()
        .map_err(|_| "native spill file lock was poisoned")?;
    super::super::io_sites::count_write(
        super::super::io_sites::WSite::StorageState,
        tail.buf.len(),
    );
    #[cfg(unix)]
    let written = {
        use std::os::unix::fs::FileExt;
        file.write_all_at(&tail.buf, tail.at)
    };
    #[cfg(not(unix))]
    let written = {
        let mut file = &*file;
        file.seek(SeekFrom::Start(tail.at))
            .and_then(|_| file.write_all(&tail.buf))
    };
    written.map_err(|error| format!("cannot append native spilled state: {error}"))?;
    tail.at += tail.buf.len() as u64;
    tail.buf.clear();
    Ok(())
}

pub(in crate::explore) fn sync_tail(file: &Mutex<File>, tail: &Mutex<Tail>) -> Result<(), String> {
    let mut tail = tail
        .lock()
        .map_err(|_| "native spill tail lock was poisoned")?;
    write_tail(file, &mut tail)
}
