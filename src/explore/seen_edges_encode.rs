use super::super::blocks::{BLOCK_UNIT, CAND_BLOCK, SUM_BYTES, sum};
use super::*;

pub(super) type Entry<'a> = (u128, u32, u32, u64, Option<[&'a [u8]; 2]>);

pub(super) fn encode_entries<'a>(
    count: usize,
    first: u64,
    out: &mut Vec<u8>,
    entry: impl Fn(usize) -> Entry<'a>,
) -> u64 {
    let mut blocks = 0;
    let mut at = 0;
    while at < count {
        let start = out.len();
        out.extend_from_slice(&[0; 4]);
        let mut made = 0u32;
        while at < count {
            let (fp, position, t, token, key) = entry(at);
            let size = 32 + key.map_or(0, |key| 4 + key[0].len() + key[1].len());
            let used = out.len() - start;
            if made > 0 && used + size + SUM_BYTES > CAND_BLOCK {
                break;
            }
            out.extend_from_slice(&((fp >> 64) as u64).to_le_bytes());
            out.extend_from_slice(&(fp as u64).to_le_bytes());
            out.extend_from_slice(&position.to_le_bytes());
            out.extend_from_slice(&t.to_le_bytes());
            out.extend_from_slice(&token.to_le_bytes());
            if let Some(key) = key {
                out.extend_from_slice(&((key[0].len() + key[1].len()) as u32).to_le_bytes());
                out.extend_from_slice(key[0]);
                out.extend_from_slice(key[1]);
            }
            made += 1;
            at += 1;
            if used + size + SUM_BYTES > CAND_BLOCK {
                break;
            }
        }
        out[start..start + 4].copy_from_slice(&made.to_le_bytes());
        let used = out.len() - start;
        let length = (used + SUM_BYTES).div_ceil(BLOCK_UNIT) * BLOCK_UNIT;
        out.resize(start + length - SUM_BYTES, 0);
        let checksum = sum(&out[start..start + used], first + blocks);
        out.extend_from_slice(&checksum);
        blocks += 1;
    }
    blocks
}

pub(super) fn write_encoded(
    out: &mut Out,
    spill: &mut NativeSpill,
    held: usize,
    (blocks, bytes_in): (&mut u64, &mut u64),
    encoded: &[u8],
    (made, entries): (u64, u64),
) -> Result<Segment, String> {
    spill.reserve(encoded.len() as u64, held)?;
    out.write(encoded)?;
    let segment = Segment {
        offset: *bytes_in,
        bytes: encoded.len() as u64,
        first_block: *blocks,
        entries,
    };
    *blocks += made;
    *bytes_in += encoded.len() as u64;
    Ok(segment)
}
