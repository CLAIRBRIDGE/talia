use super::*;

#[cfg(unix)]
pub(in crate::explore::liveness) fn read_at(
    file: &File,
    buffer: &mut [u8],
    offset: u64,
) -> std::io::Result<()> {
    use std::os::unix::fs::FileExt;
    crate::explore::io_sites::count(crate::explore::io_sites::Site::EdgeLog, buffer.len());
    file.read_exact_at(buffer, offset)
}

#[cfg(windows)]
pub(in crate::explore::liveness) fn read_at(
    file: &File,
    mut buffer: &mut [u8],
    mut offset: u64,
) -> std::io::Result<()> {
    use std::os::windows::fs::FileExt;
    while !buffer.is_empty() {
        match file.seek_read(buffer, offset)? {
            0 => return Err(std::io::ErrorKind::UnexpectedEof.into()),
            read => {
                buffer = &mut buffer[read..];
                offset += read as u64;
            }
        }
    }
    Ok(())
}

#[cfg(not(any(unix, windows)))]
pub(in crate::explore::liveness) fn read_at(_: &File, _: &mut [u8], _: u64) -> std::io::Result<()> {
    Err(std::io::ErrorKind::Unsupported.into())
}

pub(super) fn checksum(bytes: &[u8]) -> [u8; CHECKSUM_BYTES] {
    let Fingerprint(left, right) = fingerprint(bytes);
    let mut sum = [0; CHECKSUM_BYTES];
    sum[..8].copy_from_slice(&left.to_le_bytes());
    sum[8..].copy_from_slice(&right.to_le_bytes());
    sum
}

pub(super) fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

pub(super) fn parse_block(bytes: &[u8], first: usize) -> Result<Block, String> {
    if bytes.len() < HEADER_BYTES + CHECKSUM_BYTES || &bytes[..4] != MAGIC {
        return Err("not a block".into());
    }
    let body = bytes.len() - CHECKSUM_BYTES;
    if checksum(&bytes[..body]) != bytes[body..] {
        return Err("wrong checksum".into());
    }
    let first_source = u64::from_le_bytes(bytes[4..12].try_into().unwrap()) as usize;
    let sources = u32_at(bytes, 12) as usize;
    let length = u32_at(bytes, 16) as usize;
    if first_source != first || HEADER_BYTES + length != body || sources == 0 {
        return Err("the header does not match its place".into());
    }
    let mut starts = Vec::with_capacity(sources + 1);
    let mut records = Vec::new();
    let mut at = HEADER_BYTES;
    starts.push(0);
    for _ in 0..sources {
        if at + 4 > body {
            return Err("a group is cut".into());
        }
        let count = u32_at(bytes, at) as usize;
        at += 4;
        if at + count * RECORD_BYTES > body {
            return Err("a group is cut".into());
        }
        for _ in 0..count {
            records.push((
                u32_at(bytes, at),
                u32_at(bytes, at + 4),
                u64::from_le_bytes(bytes[at + 8..at + 16].try_into().unwrap()),
            ));
            at += RECORD_BYTES;
        }
        starts.push(records.len() as u32);
    }
    if at != body {
        return Err("bytes after the last group".into());
    }
    Ok(Block {
        first,
        starts,
        records,
    })
}

pub(super) struct BlockWriter<'p, 'f> {
    pub(super) file: std::io::BufWriter<crate::explore::io_sites::Counted<&'f mut File>>,
    pub(super) path: &'p PathBuf,
    pub(super) block: Vec<u8>,
    pub(super) first_source: usize,
    pub(super) sources: u32,
    pub(super) fences: Vec<(u64, u64)>,
    pub(super) bytes: u64,
    pub(super) written: u64,
}

impl BlockWriter<'_, '_> {
    pub(super) fn group(&mut self, source: usize, edges: &[(u32, u32, u64)]) -> Result<(), String> {
        let size = 4 + edges.len() * RECORD_BYTES;
        if self.sources > 0 && HEADER_BYTES + self.block.len() + size + CHECKSUM_BYTES > BLOCK_BYTES
        {
            self.flush()?;
        }
        if self.sources == 0 {
            self.first_source = source;
        }
        let count = u32::try_from(edges.len()).map_err(|_| "a group past 2^32 edges")?;
        self.block.extend_from_slice(&count.to_le_bytes());
        for (edge, target, flags) in edges {
            self.block.extend_from_slice(&edge.to_le_bytes());
            self.block.extend_from_slice(&target.to_le_bytes());
            self.block.extend_from_slice(&flags.to_le_bytes());
        }
        self.sources += 1;
        Ok(())
    }

    pub(super) fn flush(&mut self) -> Result<(), String> {
        let length = u32::try_from(self.block.len()).map_err(|_| "a block past 4 GiB")?;
        let mut bytes = Vec::with_capacity(HEADER_BYTES + self.block.len() + CHECKSUM_BYTES);
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&(self.first_source as u64).to_le_bytes());
        bytes.extend_from_slice(&self.sources.to_le_bytes());
        bytes.extend_from_slice(&length.to_le_bytes());
        bytes.extend_from_slice(&self.block);
        let sum = checksum(&bytes);
        bytes.extend_from_slice(&sum);
        self.file
            .write_all(&bytes)
            .map_err(|error| format!("cannot write edge log {}: {error}", self.path.display()))?;
        self.fences.push((self.first_source as u64, self.bytes));
        self.bytes += bytes.len() as u64;
        self.written += bytes.len() as u64;
        self.block.clear();
        self.sources = 0;
        Ok(())
    }

    pub(super) fn finish(&mut self) -> Result<(), String> {
        if self.sources > 0 {
            self.flush()?;
        }
        self.file
            .flush()
            .map_err(|error| format!("cannot write edge log {}: {error}", self.path.display()))
    }
}
