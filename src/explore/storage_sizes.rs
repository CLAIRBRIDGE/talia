use super::*;

impl StateTable {
    pub(in crate::explore) fn fingerprint_bytes(&self) -> u64 {
        match self {
            Self::Fingerprints(rows) => (rows.len() * 16) as u64,
            _ => 0,
        }
    }

    pub(in crate::explore) fn spill_offset_bytes(&self) -> u64 {
        match self {
            Self::Memory(rows) => (rows.len() as u64).saturating_mul(OFFSET_ROW_BYTES as u64),
            _ => 0,
        }
    }

    pub(in crate::explore) fn append_offset_bytes(&self) -> u64 {
        match self {
            Self::Disk { width: 0, .. } => OFFSET_ROW_BYTES as u64,
            _ => 0,
        }
    }
}
