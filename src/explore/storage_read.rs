use super::*;

pub(in crate::explore) const READ_FAILED: &str = "native frontier read failed";

impl StateTable {
    pub(in crate::explore) fn disk_reader(&self) -> Self {
        if let Self::Rows(rows, count) = self {
            return Self::Rows(Arc::clone(rows), *count);
        }
        let Self::Disk {
            file,
            reader,
            offsets,
            bytes,
            width,
            tail,
        } = self
        else {
            unreachable!("seen keys are released only after the table spills")
        };
        Self::Disk {
            file: Arc::clone(file),
            reader: Arc::clone(reader),
            offsets: Arc::clone(offsets),
            bytes: *bytes,
            width: *width,
            tail: Arc::clone(tail),
        }
    }

    pub(in crate::explore) fn exact_on_disk(&self) -> bool {
        matches!(self, Self::Disk { width: 0, .. })
    }

    pub(in crate::explore) fn read_run(
        &self,
        first: usize,
        count: usize,
    ) -> Result<Vec<EncodedState>, String> {
        let Self::Disk {
            file,
            reader,
            offsets,
            bytes: _,
            width: 0,
            tail,
        } = self
        else {
            unreachable!("only an exact disk table holds frontier rows")
        };
        let failed = |what: String| {
            format!(
                "{READ_FAILED}: states {first} to {}: {what}",
                first.saturating_add(count)
            )
        };
        super::storage::sync_tail(file, tail).map_err(failed)?;
        let offsets = offsets
            .lock()
            .map_err(|_| failed("the offset lock was poisoned".into()))?;
        let end_id = first
            .checked_add(count)
            .ok_or_else(|| failed("row range overflows".into()))?;
        let rows = offsets.get_run(first, end_id - first).map_err(failed)?;
        let bytes = offsets.committed_bytes();
        drop(offsets);
        if rows.is_empty() {
            return Ok(Vec::new());
        }
        let fault = fault();
        let start = rows[0].0;
        let mut end = start;
        for (offset, length) in &rows {
            let expected = end
                .checked_add(u64::from(fault == Some(Fault::Offset)))
                .ok_or_else(|| failed("row offset overflows".into()))?;
            if *offset != expected {
                return Err(failed(format!(
                    "row at offset {offset}, expected {expected}"
                )));
            }
            end = end
                .checked_add(u64::from(*length))
                .ok_or_else(|| failed("row length overflows".into()))?;
        }
        if end > bytes {
            return Err(failed(format!(
                "rows end at {end}, past the file end {bytes}"
            )));
        }
        let data_len =
            usize::try_from(end - start).map_err(|_| failed("row range is too large".into()))?;
        let mut data = vec![0; data_len];
        let position = if fault == Some(Fault::Short) {
            bytes.saturating_sub(end - start).saturating_add(1)
        } else {
            start
        };
        let read = if fault == Some(Fault::Error) {
            Err(std::io::Error::other("injected read error"))
        } else {
            read_at(file, reader, &mut data, position)
        };
        read.map_err(|error| failed(error.to_string()))?;
        let mut at = 0;
        Ok(rows
            .iter()
            .map(|(_, length)| {
                let row = &data[at..at + *length as usize];
                at += *length as usize;
                EncodedState::from_slice(row)
            })
            .collect())
    }
}

#[cfg(unix)]
fn read_at(_: &Mutex<File>, reader: &File, data: &mut [u8], position: u64) -> std::io::Result<()> {
    use std::os::unix::fs::FileExt;
    super::io_sites::count(super::io_sites::Site::StorageRun, data.len());
    reader.read_exact_at(data, position)
}

#[cfg(not(unix))]
fn read_at(file: &Mutex<File>, _: &File, data: &mut [u8], position: u64) -> std::io::Result<()> {
    let mut file = file
        .lock()
        .map_err(|_| std::io::Error::other("the spill file lock was poisoned"))?;
    file.seek(SeekFrom::Start(position))?;
    file.read_exact(data)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fault {
    Error,
    Short,
    Offset,
}

fn fault() -> Option<Fault> {
    static SETTING: std::sync::OnceLock<Option<(Fault, usize)>> = std::sync::OnceLock::new();
    static READS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let (fault, at) = (*SETTING.get_or_init(|| {
        let fault = match crate::test_hook!("FRONTIER_READ_FAULT").ok()?.as_str() {
            "error" => Fault::Error,
            "short" => Fault::Short,
            "offset" => Fault::Offset,
            _ => return None,
        };
        let at = crate::test_hook!("FRONTIER_READ_FAULT_AT")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(1);
        Some((fault, at))
    }))?;
    (READS.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1 == at).then_some(fault)
}
