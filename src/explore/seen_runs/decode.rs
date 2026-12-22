use super::{
    KIND_FP, KIND_FP_ID, KIND_FP_KEY_ID, NO_ID, RunEntry, RunMeta, SUM_BYTES, damaged, per_page,
};

pub(super) fn page_entries(
    meta: &RunMeta,
    page: &[u8],
    index: usize,
) -> Result<Vec<RunEntry>, String> {
    let body = &page[..page.len() - SUM_BYTES];
    let bad = || damaged(&meta.path, format!("page {index} ends inside an entry"));
    let fp_at = |at: usize| -> Result<u128, String> {
        let bytes = body.get(at..at + 16).ok_or_else(bad)?;
        let hi = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        let lo = u64::from_le_bytes(bytes[8..].try_into().unwrap());
        Ok((u128::from(hi) << 64) | u128::from(lo))
    };
    if meta.kind == KIND_FP || meta.kind == KIND_FP_ID {
        let per = per_page(meta.kind);
        let count = (meta.entries - index as u64 * per as u64).min(per as u64) as usize;
        if meta.kind == KIND_FP {
            return (0..count)
                .map(|n| {
                    fp_at(16 * n).map(|fp| RunEntry {
                        fp,
                        key: None,
                        id: NO_ID,
                    })
                })
                .collect();
        }
        return (0..count)
            .map(|n| {
                let id = body.get(20 * n + 16..20 * n + 20).ok_or_else(bad)?;
                Ok(RunEntry {
                    fp: fp_at(20 * n)?,
                    key: None,
                    id: u32::from_le_bytes(id.try_into().unwrap()),
                })
            })
            .collect();
    }
    let with_id = meta.kind == KIND_FP_KEY_ID;
    let count = u16::from_le_bytes([body[0], body[1]]) as usize;
    let mut at = 2;
    let mut entries = Vec::with_capacity(count);
    for _ in 0..count {
        let fp = fp_at(at)?;
        let length = u32::from_le_bytes(
            body.get(at + 16..at + 20)
                .ok_or_else(bad)?
                .try_into()
                .unwrap(),
        );
        let key = body
            .get(at + 20..at + 20 + length as usize)
            .ok_or_else(bad)?;
        let id = if with_id {
            let end = at + 20 + length as usize;
            let bytes = body.get(end..end + 4).ok_or_else(bad)?;
            u32::from_le_bytes(bytes.try_into().unwrap())
        } else {
            NO_ID
        };
        entries.push(RunEntry {
            fp,
            key: Some(key.to_vec()),
            id,
        });
        at += 20 + length as usize + 4 * usize::from(with_id);
    }
    Ok(entries)
}
