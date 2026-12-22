use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetupResult {
    pub path: PathBuf,
    pub already_installed: bool,
}

fn temporary_path(directory: &Path) -> Result<PathBuf, String> {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|error| error.to_string())?
        .as_nanos();
    let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
    Ok(directory.join(format!(
        ".{TLC_JAR_NAME}.{}-{nanos}-{id}.tmp",
        std::process::id()
    )))
}

struct Temporary(PathBuf);

impl Drop for Temporary {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

#[cfg(feature = "native")]
pub(super) struct ScratchDirectory(pub(super) PathBuf);

#[cfg(feature = "native")]
impl ScratchDirectory {
    pub(super) fn new(label: &str) -> Result<Self, String> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_nanos();
        let path = env::temp_dir().join(format!(
            "talia-{label}-{}-{nanos}-{}",
            std::process::id(),
            TEMP_ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path)
            .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
        crate::observe::account::folder_made(&path);
        Ok(Self(path))
    }
}

#[cfg(feature = "native")]
impl Drop for ScratchDirectory {
    fn drop(&mut self) {
        let removed = fs::remove_dir_all(&self.0);
        crate::observe::account::folder_removed(&self.0, removed.is_ok());
    }
}

fn download(url: &str, destination: &Path) -> Result<(), String> {
    #[cfg(windows)]
    let status = crate::observe::account::status(
        Command::new("powershell")
            .args([
                "-NoProfile",
                "-NonInteractive",
                "-Command",
                "Invoke-WebRequest -UseBasicParsing -Uri $args[0] -OutFile $args[1]",
            ])
            .arg(url)
            .arg(destination),
        "PowerShell",
    )
    .map_err(|error| format!("cannot run PowerShell Invoke-WebRequest: {error}"))?;
    #[cfg(not(windows))]
    let status = crate::observe::account::status(
        Command::new("curl")
            .args([
                "--fail",
                "--location",
                "--silent",
                "--show-error",
                "--output",
            ])
            .arg(destination)
            .arg(url),
        "curl",
    )
    .map_err(|error| format!("cannot run curl: {error}"))?;
    if !status.success() {
        return Err(format!("download failed with {status}"));
    }
    Ok(())
}

fn install_temporary(temporary: &Path, destination: &Path) -> Result<(), String> {
    fs::rename(temporary, destination)
        .map_err(|error| format!("cannot install {}: {error}", destination.display()))
}

pub fn setup(local: Option<&Path>) -> Result<SetupResult, String> {
    let destination = cache_jar()?;
    if let Some(source) = local {
        trace::verify_jar(source)?;
    }
    if destination.exists() {
        if trace::verify_jar(&destination).is_ok() {
            return Ok(SetupResult {
                path: destination,
                already_installed: true,
            });
        }
        fs::remove_file(&destination).map_err(|error| {
            format!(
                "cannot remove invalid TLC jar at {}: {error}",
                destination.display()
            )
        })?;
    }
    let directory = destination
        .parent()
        .ok_or_else(|| format!("invalid cache path {}", destination.display()))?;
    fs::create_dir_all(directory)
        .map_err(|error| format!("cannot create {}: {error}", directory.display()))?;
    let temporary = Temporary(temporary_path(directory)?);
    if let Some(source) = local {
        fs::copy(source, &temporary.0).map_err(|error| {
            format!(
                "cannot copy {} to {}: {error}",
                source.display(),
                temporary.0.display()
            )
        })?;
    } else {
        let url = if cfg!(debug_assertions) {
            crate::test_hook!("TLC_URL").unwrap_or_else(|_| TLC_URL.into())
        } else {
            TLC_URL.into()
        };
        download(&url, &temporary.0)?;
    }
    trace::verify_jar(&temporary.0)?;
    install_temporary(&temporary.0, &destination)?;
    Ok(SetupResult {
        path: destination,
        already_installed: false,
    })
}
