use super::*;

static TEMP_ID: AtomicU64 = AtomicU64::new(0);

pub(super) struct TempDir(pub(super) PathBuf);

impl TempDir {
    pub(super) fn new() -> Result<Self, String> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_nanos();
        let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!("talia-check-{}-{nanos}-{id}", std::process::id()));
        fs::create_dir(&path)
            .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
        crate::observe::account::folder_made(&path);
        Ok(Self(path))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let removed = fs::remove_dir_all(&self.0);
        crate::observe::account::folder_removed(&self.0, removed.is_ok());
    }
}

pub(super) fn write_additional_modules(directory: &Path, build: &Build) -> Result<(), String> {
    for (name, source) in &build.modules {
        fs::write(directory.join(format!("{name}.tla")), source)
            .map_err(|error| error.to_string())?;
    }
    Ok(())
}

pub fn discover() -> Result<(String, PathBuf), String> {
    let java = crate::tooling::java_status()?;
    if java.major < 11 {
        return Err(format!(
            "Java {} at {} is too old for TLC 1.7.4. Install Java 11 or newer and ensure `java` is on PATH.",
            java.version,
            java.path.display()
        ));
    }
    let jar = crate::tooling::tlc_jar_path()?;
    if !jar.exists() {
        return Err(crate::tooling::missing_jar_message(Some(&jar)));
    }
    verify_jar(&jar)?;
    Ok((java.path.to_string_lossy().into_owned(), jar))
}

pub fn verify_jar(path: &Path) -> Result<String, String> {
    let digest = (|| -> std::io::Result<String> {
        use std::io::Read;
        let mut file = fs::File::open(path)?;
        let mut digest = crate::hash::Sha256::new();
        let mut buffer = [0; 65536];
        loop {
            let size = match file.read(&mut buffer) {
                Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                result => result?,
            };
            if size == 0 { break; }
            digest.update(&buffer[..size]);
        }
        Ok(digest.checksum())
    })().map_err(|error| {
        format!(
            "cannot read TLC jar at {}: {error}. Run `talia setup` (online) or `talia setup --jar <path>` (offline).",
            path.display()
        )
    })?;
    if digest != JAR_SHA256 {
        return Err(format!(
            "TLC jar checksum mismatch at {}: expected {JAR_SHA256}, got {digest}. Run `talia setup` (online) or `talia setup --jar <path>` (offline).",
            path.display()
        ));
    }
    Ok(digest)
}

pub fn discover_apalache() -> Result<PathBuf, String> {
    if let Some(path) = env::var_os("TALIA_APALACHE") {
        let path = PathBuf::from(path);
        return crate::tooling::find_executable(&path.to_string_lossy())
            .ok_or_else(|| format!("Apalache binary not found at {}", path.display()));
    }
    crate::tooling::find_executable("apalache-mc").ok_or_else(|| {
        "Apalache binary not found; set TALIA_APALACHE or add apalache-mc to PATH".into()
    })
}
