use super::*;

struct SpillWriteDiag {
    started: Option<Instant>,
    bytes: u64,
    complete: bool,
    file: String,
}

struct IndexCleanup(Option<PathBuf>);

fn spill_file_name(path: &std::path::Path) -> String {
    path.file_name()
        .map_or_else(String::new, |name| name.to_string_lossy().into_owned())
}

impl Drop for IndexCleanup {
    fn drop(&mut self) {
        if let Some(path) = &self.0 {
            let _ = fs::remove_file(path);
        }
    }
}

impl Drop for SpillWriteDiag {
    fn drop(&mut self) {
        if let Some(started) = self.started {
            crate::observe::engine_event("spill_write", || {
                serde_json::json!({
                    "bytes": self.bytes,
                    "ms": crate::observe::ms(started.elapsed()),
                    "complete": self.complete,
                    "file": self.file,
                })
            });
        }
    }
}

fn pause_for_test(marker: &std::ffi::OsStr, stop: &dyn Fn() -> bool) {
    let _ = fs::write(marker, b"");
    let deadline = Instant::now() + std::time::Duration::from_secs(10);
    while !stop() && Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
}

fn abandon_write(
    file: std::io::BufWriter<super::io_sites::Counted<File>>,
    diag: &mut SpillWriteDiag,
) -> bool {
    diag.bytes -= file.buffer().len() as u64;
    drop(file.into_parts());
    false
}

impl StateTable {
    #[cfg(test)]
    pub(in super::super) fn spill(&mut self, path: PathBuf) -> Result<u64, String> {
        let disabled_optimizations = DisabledOptimizations {
            direct_io: true,
            ..DisabledOptimizations::default()
        };
        let options = Options {
            disabled_optimizations,
            ..Options::default()
        };
        self.spill_until(path, &|| false, &options)?;
        Ok(self.disk_bytes())
    }

    pub(in super::super) fn spill_until(
        &mut self,
        path: PathBuf,
        stop: &dyn Fn() -> bool,
        options: &Options,
    ) -> Result<bool, String> {
        let buffered = !options.disabled_optimizations.spill_io;
        if let Self::Fingerprints(rows) = &*self {
            return match spill_rows(rows, path, stop, direct_io::wanted(options))? {
                Some(column) => {
                    let count = column.len();
                    *self = Self::Rows(Arc::new(Mutex::new(column)), count);
                    Ok(true)
                }
                None => Ok(false),
            };
        }
        let rows: Box<dyn ExactSizeIterator<Item = &[u8]>> = match &*self {
            Self::Memory(states) => Box::new(states.iter().map(EncodedState::as_bytes)),
            Self::Fingerprints(_) => unreachable!("fingerprints use the block column above"),
            Self::Disk { .. } | Self::Rows(..) | Self::Trace(..) => return Ok(true),
        };
        if stop() {
            return Ok(false);
        }
        let mut diag = SpillWriteDiag {
            started: crate::observe::engine_log_on().then(Instant::now),
            bytes: 0,
            complete: false,
            file: spill_file_name(&path),
        };
        let file = OpenOptions::new()
            .create_new(true)
            .read(true)
            .write(true)
            .open(&path)
            .map_err(|error| format!("cannot create native spill {}: {error}", path.display()))?;
        let mut row_cleanup = IndexCleanup(Some(path.clone()));
        let mut file = std::io::BufWriter::with_capacity(
            if buffered { 256 * 1024 } else { 0 },
            super::io_sites::Counted {
                inner: file,
                site: super::io_sites::WSite::TableSpill,
            },
        );
        let offset_path = path.with_extension("offsets");
        let table = if path.file_name().is_some_and(|name| name == "keys.bin") {
            OffsetTable::Keys
        } else {
            OffsetTable::States
        };
        let mut cleanup = IndexCleanup(None);
        let mut offsets = OffsetIndex::create(offset_path.clone(), table, false)?;
        cleanup.0 = Some(offset_path);
        let mut bytes = 0u64;
        let mut next_check = 0;
        let mut pause = crate::test_hook!(os "SPILL_WRITE_PAUSE");
        for data in rows {
            if bytes >= next_check {
                if stop() {
                    return Ok(abandon_write(file, &mut diag));
                }
                next_check = bytes.saturating_add(64 * 1024);
            }
            let length = u32::try_from(data.len())
                .map_err(|_| "native encoded state is larger than 4 GiB")?;
            for chunk in data.chunks(64 * 1024) {
                if data.len() > 64 * 1024 && stop() {
                    return Ok(abandon_write(file, &mut diag));
                }
                file.write_all(chunk).map_err(|error| {
                    format!("cannot write native spill {}: {error}", path.display())
                })?;
                diag.bytes += chunk.len() as u64;
                if crate::test_hook::ENABLED
                    && diag.bytes > file.buffer().len() as u64
                    && let Some(marker) = pause.take()
                {
                    pause_for_test(&marker, stop);
                }
            }
            offsets.push(bytes, length)?;
            bytes = bytes
                .checked_add(u64::from(length))
                .ok_or_else(|| "native spill offset overflow".to_string())?;
        }
        let file = file
            .into_inner()
            .map_err(|error| format!("cannot flush native spill {}: {error}", path.display()))?
            .inner;
        diag.complete = true;
        drop(diag);
        if stop() {
            return Ok(false);
        }
        offsets.flush()?;
        if stop() {
            return Ok(false);
        }
        let reader = Arc::new(
            file.try_clone()
                .map_err(|error| format!("cannot clone native spill reader: {error}"))?,
        );
        *self = Self::Disk {
            file: Arc::new(Mutex::new(file)),
            reader,
            offsets: Arc::new(Mutex::new(offsets)),
            bytes,
            width: 0,
            tail: Arc::new(Mutex::new(super::storage::Tail::new(bytes))),
        };
        cleanup.0 = None;
        row_cleanup.0 = None;
        Ok(true)
    }
}

fn spill_rows(
    rows: &[[u8; 16]],
    path: PathBuf,
    stop: &dyn Fn() -> bool,
    direct: bool,
) -> Result<Option<FixedColumn<16>>, String> {
    if stop() {
        return Ok(None);
    }
    let mut diag = SpillWriteDiag {
        started: crate::observe::engine_log_on().then(Instant::now),
        bytes: 0,
        complete: false,
        file: spill_file_name(&path),
    };
    let mut column = FixedColumn::create_for(path, direct)?;
    for (index, row) in rows.iter().enumerate() {
        if index % 4096 == 0 && stop() {
            return Ok(None);
        }
        column.push(*row)?;
        diag.bytes += 16;
    }
    diag.complete = true;
    drop(diag);
    Ok((!stop()).then_some(column))
}

#[cfg(test)]
#[path = "table_spill_tests.rs"]
mod tests;
