use super::{Files, NativeSpill, Path, PathBuf, fault, fs, try_clone_path};
use std::fmt::Write as _;

pub(super) fn unlink(
    spill: &mut NativeSpill,
    path: &Path,
    bytes: u64,
    private: bool,
) -> Result<(), String> {
    let result = if private && fault("flat-sweep-unlink") {
        Err(std::io::Error::other("test fault"))
    } else {
        fs::remove_file(path)
    };
    match result {
        Ok(()) => {}
        Err(error) if private && error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(format!("could not remove {}: {error}", path.display())),
    }
    spill.release(bytes);
    Ok(())
}

pub(super) fn rollback(
    spill: &mut NativeSpill,
    paths: &[(PathBuf, u64)],
    error: String,
) -> (String, usize) {
    let mut first = None;
    let mut failed = 0;
    for (path, bytes) in paths {
        if let Err(error) = unlink(spill, path, *bytes, true) {
            failed += 1;
            if first.is_none() {
                first = Some(error);
            }
        }
    }
    let mut error = error;
    if let Some(first) = first {
        let _ = write!(error, "; {failed} private seen run(s) not removed: {first}");
    }
    (error, failed)
}

pub(super) fn private_path(
    files: &mut Files,
    spill: &mut NativeSpill,
    states: usize,
    part: usize,
    bytes: u64,
) -> Result<(PathBuf, PathBuf), String> {
    let path = files.try_file_name(&spill.path, "run", part)?;
    let keep = try_clone_path(&path)?;
    if path
        .try_exists()
        .map_err(|e| format!("cannot inspect {}: {e}", path.display()))?
    {
        return Err(format!("seen run {} already exists", path.display()));
    }
    spill.reserve(bytes, states)?;
    Ok((path, keep))
}
