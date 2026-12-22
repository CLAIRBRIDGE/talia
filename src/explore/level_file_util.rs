use super::*;

pub(super) fn damaged(path: &std::path::Path, cause: impl std::fmt::Display) -> String {
    format!(
        "the native level file {} is damaged: {cause}",
        path.display()
    )
}

pub(super) fn cannot_write(path: &std::path::Path, error: std::io::Error) -> String {
    format!("cannot write native level file {}: {error}", path.display())
}

pub(super) fn checksum(bytes: &[u8]) -> [u8; CHECKSUM_BYTES] {
    let Fingerprint(left, right) = fingerprint(bytes);
    let mut sum = [0; CHECKSUM_BYTES];
    sum[..8].copy_from_slice(&left.to_le_bytes());
    sum[8..].copy_from_slice(&right.to_le_bytes());
    sum
}
