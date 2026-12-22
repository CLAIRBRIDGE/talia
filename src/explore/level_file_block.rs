use super::*;

pub(super) fn checked_block(
    file: &mut impl Read,
    path: &std::path::Path,
    place: BlockAt,
    expected_count: u64,
    physical: u64,
    buffer: &mut Vec<u8>,
    decoder: &mut codec::Decoder,
) -> Result<Vec<(usize, EncodedState)>, String> {
    let mut header = [0u8; HEADER_BYTES];
    super::io_sites::count(super::io_sites::Site::LevelBlock, header.len());
    file.read_exact(&mut header)
        .map_err(|error| damaged(path, format!("block of state {}: {error}", place.first_id)))?;
    let word = |range: std::ops::Range<usize>| {
        let mut bytes = [0u8; 8];
        bytes[..range.len()].copy_from_slice(&header[range]);
        u64::from_le_bytes(bytes)
    };
    let (first, count, records) = (word(4..12), word(12..16), word(16..20));
    let compressed = &header[..4] == ZSTD_MAGIC;
    if !compressed && &header[..4] != MAGIC {
        return Err(damaged(
            path,
            format!("block of state {} has no block mark", place.first_id),
        ));
    }
    if first != place.first_id || count == 0 || count != expected_count {
        return Err(damaged(
            path,
            format!(
                "block of states {first} to {} where state {} belongs",
                first.saturating_add(count),
                place.first_id
            ),
        ));
    }
    let rest = records + CHECKSUM_BYTES as u64;
    if HEADER_BYTES as u64 + rest > physical {
        return Err(damaged(
            path,
            format!("block of state {first} is longer than the rest of the file block"),
        ));
    }
    if HEADER_BYTES as u64 + rest < physical {
        return Err(damaged(
            path,
            format!("block of state {first} has bytes after its payload"),
        ));
    }
    if (!compressed && records != place.records_bytes as u64)
        || (compressed && records >= place.records_bytes as u64)
    {
        return Err(damaged(path, "invalid block encoding length"));
    }
    buffer.clear();
    buffer
        .try_reserve_exact(usize::try_from(physical).map_err(|_| damaged(path, "block too large"))?)
        .map_err(|e| damaged(path, e))?;
    buffer.extend_from_slice(&header);
    buffer.resize(physical as usize, 0);
    super::io_sites::count(
        super::io_sites::Site::LevelBlock,
        buffer.len() - HEADER_BYTES,
    );
    file.read_exact(&mut buffer[HEADER_BYTES..])
        .map_err(|error| damaged(path, format!("block of state {first}: {error}")))?;
    let body = buffer.len() - CHECKSUM_BYTES;
    if checksum(&buffer[..body]) != buffer[body..] {
        return Err(damaged(
            path,
            format!("block of state {first} has a wrong checksum"),
        ));
    }
    let mut states = Vec::new();
    let mut at = 0;
    let payload = &buffer[HEADER_BYTES..body];
    let records = if compressed {
        decoder
            .decode(payload, place.records_bytes as usize)
            .map_err(|e| damaged(path, e))?
    } else {
        payload
    };
    for index in 0..count as usize {
        let head = records.get(at..at + RECORD_HEAD_BYTES);
        let length =
            head.map(|head| u32::from_le_bytes([head[0], head[1], head[2], head[3]]) as usize);
        let Some(state) = length.and_then(|length| {
            let start = at + RECORD_HEAD_BYTES;
            records.get(start..start.checked_add(length)?)
        }) else {
            return Err(damaged(
                path,
                format!("block of state {first} ends inside a record"),
            ));
        };
        if records[at + 4] & QUEUED != 0 {
            states.push((first as usize + index, EncodedState::from_slice(state)));
        }
        at += RECORD_HEAD_BYTES + state.len();
    }
    if at != records.len() {
        return Err(damaged(
            path,
            format!("block of state {first} has bytes after its records"),
        ));
    }
    Ok(states)
}
