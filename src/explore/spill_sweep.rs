use std::fs;
use std::path::{Path, PathBuf};

const PREFIX: &str = "native-spill-";
#[cfg(unix)]
const LOCK: &str = "lock";

pub(super) fn make(root: &Path, name: &str) -> Result<(PathBuf, Option<fs::File>), String> {
    let hidden = root.join(format!(".{name}"));
    fs::create_dir(&hidden)
        .map_err(|error| format!("cannot create native spill {}: {error}", hidden.display()))?;
    let lock = hold(&hidden)?;
    let path = root.join(name);
    fs::rename(&hidden, &path).map_err(|error| {
        let _ = fs::remove_dir_all(&hidden);
        format!("cannot create native spill {}: {error}", path.display())
    })?;
    Ok((path, lock))
}

#[cfg(unix)]
fn hold(folder: &Path) -> Result<Option<fs::File>, String> {
    use std::os::unix::io::AsRawFd;
    let file = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(folder.join(LOCK))
        .map_err(|error| format!("cannot lock native spill {}: {error}", folder.display()))?;
    if unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } != 0 {
        return Err(format!(
            "cannot lock native spill {}: {}",
            folder.display(),
            std::io::Error::last_os_error()
        ));
    }
    Ok(Some(file))
}

#[cfg(not(unix))]
fn hold(_folder: &Path) -> Result<Option<fs::File>, String> {
    Ok(None)
}

#[cfg(unix)]
fn owner_dead(folder: &Path, name: &str) -> bool {
    use std::os::unix::io::AsRawFd;
    if name.starts_with('.') {
        return pid_dead(name);
    }
    match fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(folder.join(LOCK))
    {
        Ok(file) => unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) == 0 },
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => pid_dead(name),
        Err(_) => false,
    }
}

#[cfg(unix)]
fn pid_dead(name: &str) -> bool {
    name.trim_start_matches('.')
        .strip_prefix(PREFIX)
        .and_then(|rest| rest.split('-').next())
        .and_then(|pid| pid.parse::<libc::pid_t>().ok())
        .is_some_and(|pid| {
            let result = unsafe { libc::kill(pid, 0) };
            result != 0 && std::io::Error::last_os_error().raw_os_error() == Some(libc::ESRCH)
        })
}

#[cfg(not(unix))]
fn owner_dead(_folder: &Path, _name: &str) -> bool {
    false
}

fn bytes_of(path: &Path) -> u64 {
    let Ok(entries) = fs::read_dir(path) else {
        return 0;
    };
    entries
        .flatten()
        .map(|entry| match entry.file_type() {
            Ok(kind) if kind.is_dir() => bytes_of(&entry.path()),
            _ => entry.metadata().map_or(0, |metadata| metadata.len()),
        })
        .sum()
}

pub(super) fn sweep(root: &Path) {
    let Ok(entries) = fs::read_dir(root) else {
        return;
    };
    let mut folders = Vec::new();
    let mut bytes = 0;
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let path = entry.path();
        if !name.trim_start_matches('.').starts_with(PREFIX)
            || !entry.file_type().is_ok_and(|kind| kind.is_dir())
            || !owner_dead(&path, &name)
        {
            continue;
        }
        let size = bytes_of(&path);
        if fs::remove_dir_all(&path).is_ok() {
            bytes += size;
            folders.push(name);
        }
    }
    if !folders.is_empty() {
        crate::observe::engine_event("spill_swept", || {
            serde_json::json!({
                "root": root.display().to_string(),
                "folders": folders,
                "bytes": bytes,
            })
        });
    }
}
