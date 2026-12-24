use super::*;
use serde::Serialize;
use std::{
    path::Component,
    sync::atomic::{AtomicU64, Ordering},
};

const DEFAULT_RELEASE_BASE_URL: &str = "https://github.com/CLAIRBRIDGE/talia/releases/download";
const DEFAULT_LATEST_RELEASE_URL: &str =
    "https://api.github.com/repos/CLAIRBRIDGE/talia/releases/latest";

static UPGRADE_TEMP_ID: AtomicU64 = AtomicU64::new(0);

#[derive(Serialize)]
struct UpgradeReport {
    current_version: String,
    target_version: String,
    status: &'static str,
    install_path: Option<String>,
    link_path: String,
    previous_target: Option<String>,
}

struct UpgradeTempDir(PathBuf);

impl UpgradeTempDir {
    fn new(parent: &Path, prefix: &str) -> Result<Self, String> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_nanos();
        let id = UPGRADE_TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = parent.join(format!("{prefix}.{}-{nanos}-{id}", process::id()));
        fs::create_dir(&path)
            .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).map_err(|error| {
                format!("cannot set permissions on {}: {error}", path.display())
            })?;
        }
        talia::observe::account::folder_made(&path);
        Ok(Self(path))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for UpgradeTempDir {
    fn drop(&mut self) {
        let removed = fs::remove_dir_all(&self.0);
        talia::observe::account::folder_removed(&self.0, removed.is_ok());
    }
}

fn detect_target() -> Result<&'static str, String> {
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        Ok("aarch64-apple-darwin")
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        Ok("x86_64-unknown-linux-gnu")
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        Ok("aarch64-unknown-linux-gnu")
    }
    #[cfg(not(any(
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "linux", target_arch = "x86_64"),
        all(target_os = "linux", target_arch = "aarch64"),
    )))]
    {
        Err(format!(
            "unsupported platform: {} {} (use macOS ARM64, Linux x86-64, or Linux ARM64)",
            env::consts::OS,
            env::consts::ARCH
        ))
    }
}

fn parse_glibc_version(text: &str) -> Option<(u32, u32)> {
    let version = text.trim().strip_prefix("glibc ")?;
    let mut parts = version.split('.');
    let major_str = parts.next()?;
    let minor_str = parts.next()?;
    let patch_str = parts.next();
    if parts.next().is_some() {
        return None;
    }
    if major_str.is_empty()
        || minor_str.is_empty()
        || !major_str.bytes().all(|byte| byte.is_ascii_digit())
        || !minor_str.bytes().all(|byte| byte.is_ascii_digit())
    {
        return None;
    }
    if let Some(patch) = patch_str
        && (patch.is_empty() || !patch.bytes().all(|byte| byte.is_ascii_digit()))
    {
        return None;
    }
    Some((major_str.parse().ok()?, minor_str.parse().ok()?))
}

#[cfg(target_os = "linux")]
fn check_linux_glibc() -> Result<(), String> {
    let output = talia::observe::account::output(
        process::Command::new("getconf").arg("GNU_LIBC_VERSION"),
        "getconf",
    )
    .map_err(|_| {
        "Linux requires glibc 2.31 or newer, but talia could not determine the system's glibc version."
            .to_string()
    })?;
    if !output.status.success() {
        return Err(
            "Linux requires glibc 2.31 or newer, but talia could not determine the system's glibc version."
                .into(),
        );
    }
    let libc = String::from_utf8_lossy(&output.stdout).trim().to_string();
    match parse_glibc_version(&libc) {
        Some((major, minor)) if major > 2 || (major == 2 && minor >= 31) => Ok(()),
        _ => Err(format!(
            "Linux requires glibc 2.31 or newer, but the system reports {libc}."
        )),
    }
}

#[cfg(not(target_os = "linux"))]
fn check_linux_glibc() -> Result<(), String> {
    Ok(())
}

fn normalize_version(raw: &str) -> Result<String, String> {
    let version = raw.strip_prefix('v').unwrap_or(raw);
    let mut bytes = version.bytes();
    let valid_start = bytes.next().is_some_and(|byte| byte.is_ascii_digit());
    let valid_rest =
        bytes.all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'+' | b'-'));
    if !valid_start || !valid_rest {
        return Err(format!(
            "invalid version {raw:?}: start with an ASCII digit and use only ASCII letters, digits, `.`, `+`, or `-`"
        ));
    }
    Ok(version.to_string())
}

fn parse_semver(version: &str) -> Option<(u64, u64, u64, bool, &str)> {
    let without_build = version.split('+').next()?;
    let (core, pre) = match without_build.split_once('-') {
        Some((core, pre)) => (core, Some(pre)),
        None => (without_build, None),
    };
    let mut parts = core.split('.');
    let major = parts.next()?.parse().ok()?;
    let minor = parts.next()?.parse().ok()?;
    let patch = parts.next()?.parse().ok()?;
    if parts.next().is_some() {
        return None;
    }
    Some((major, minor, patch, pre.is_none(), pre.unwrap_or("")))
}

fn is_newer_version(current: &str, target: &str) -> bool {
    match (parse_semver(current), parse_semver(target)) {
        (Some(cur), Some(tgt)) => tgt > cur,
        _ => false,
    }
}

fn non_empty_env(name: &str) -> Option<String> {
    env::var(name).ok().filter(|value| !value.is_empty())
}

fn validate_url(name: &str, url: &str) -> Result<(), String> {
    if url.starts_with("https://") || url.starts_with("file://") {
        Ok(())
    } else {
        Err(format!("{name} must use https:// or file:// (got {url:?})"))
    }
}

fn resolve_paths() -> Result<(PathBuf, PathBuf, bool), String> {
    let (install_root, explicit_install_root) = match non_empty_env("TALIA_INSTALL_ROOT") {
        Some(value) => {
            let path = PathBuf::from(value);
            if !path.is_absolute() {
                return Err("TALIA_INSTALL_ROOT must be an absolute path".into());
            }
            (path, true)
        }
        None => {
            let home = non_empty_env("HOME")
                .ok_or_else(|| "HOME is not set; set HOME or TALIA_INSTALL_ROOT".to_string())?;
            let path = PathBuf::from(home).join(".local/opt/talia");
            if !path.is_absolute() {
                return Err("HOME must be an absolute path".into());
            }
            (path, false)
        }
    };

    let bin_dir = match non_empty_env("TALIA_BIN_DIR") {
        Some(value) => {
            let path = PathBuf::from(value);
            if !path.is_absolute() {
                return Err("TALIA_BIN_DIR must be an absolute path".into());
            }
            path
        }
        None => {
            let home = non_empty_env("HOME")
                .ok_or_else(|| "HOME is not set; set HOME or TALIA_BIN_DIR".to_string())?;
            let path = PathBuf::from(home).join(".local/bin");
            if !path.is_absolute() {
                return Err("HOME must be an absolute path".into());
            }
            path
        }
    };

    Ok((install_root, bin_dir, explicit_install_root))
}

fn check_managed_install(install_root: &Path, explicit_install_root: bool) -> Result<(), String> {
    if explicit_install_root {
        return Ok(());
    }
    let current_exe = env::current_exe()
        .map_err(|error| format!("cannot locate the running talia executable: {error}"))?;
    let exe = fs::canonicalize(&current_exe).unwrap_or(current_exe);
    let root = fs::canonicalize(install_root).unwrap_or_else(|_| install_root.to_path_buf());
    if exe.starts_with(&root) {
        return Ok(());
    }
    let text = exe.to_string_lossy();
    if text.contains("/Cellar/") || text.contains("/homebrew/") || text.contains("/linuxbrew/") {
        return Err(format!(
            "this talia binary ({}) appears to be managed by Homebrew, not the installer; run `brew upgrade talia` instead",
            exe.display()
        ));
    }
    if text.contains("/.cargo/bin/") {
        return Err(format!(
            "this talia binary ({}) appears to be built with Cargo, not installed by the release installer; update your checkout and run `cargo install --path . --locked` instead",
            exe.display()
        ));
    }
    Err(format!(
        "this talia binary ({}) is outside the managed install root ({}); update it with the method that installed it, or set TALIA_INSTALL_ROOT to install a managed copy",
        exe.display(),
        install_root.display()
    ))
}

fn inspect_link(link_path: &Path) -> Result<Option<PathBuf>, String> {
    let meta = match fs::symlink_metadata(link_path) {
        Ok(meta) => meta,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(format!("cannot inspect {}: {error}", link_path.display())),
    };
    if !meta.file_type().is_symlink() {
        return Err(format!(
            "{} exists and is not a symlink; it was not changed. Remove or rename it, or set TALIA_BIN_DIR to another directory.",
            link_path.display()
        ));
    }
    if fs::metadata(link_path).is_ok_and(|target| target.is_dir()) {
        return Err(format!(
            "{} is a symlink to a directory; it was not changed.",
            link_path.display()
        ));
    }
    let previous = fs::read_link(link_path)
        .map_err(|error| format!("cannot read symlink {}: {error}", link_path.display()))?;
    Ok(Some(previous))
}

#[cfg(unix)]
fn is_executable(meta: &fs::Metadata) -> bool {
    use std::os::unix::fs::PermissionsExt;
    meta.permissions().mode() & 0o111 != 0
}

#[cfg(not(unix))]
fn is_executable(_meta: &fs::Metadata) -> bool {
    true
}

#[cfg(unix)]
fn check_owned_and_private(path: &Path, meta: &fs::Metadata) -> Result<(), String> {
    use std::os::unix::fs::MetadataExt;
    // SAFETY: geteuid has no preconditions and returns the effective user ID of the current process.
    let user = unsafe { libc::geteuid() };
    if meta.uid() != user || (meta.mode() & 0o022) != 0 {
        return Err(format!(
            "{} already exists, and it is not owned by you or others can write it; it was not linked and nothing was overwritten",
            path.display()
        ));
    }
    Ok(())
}

#[cfg(not(unix))]
fn check_owned_and_private(_path: &Path, _meta: &fs::Metadata) -> Result<(), String> {
    Ok(())
}

fn inspect_existing_destination(
    destination: &Path,
    destination_bin: &Path,
) -> Result<bool, String> {
    let dest_meta = match fs::symlink_metadata(destination) {
        Ok(meta) => meta,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(error) => return Err(format!("cannot inspect {}: {error}", destination.display())),
    };
    if dest_meta.file_type().is_symlink() || !dest_meta.is_dir() {
        return Err(format!(
            "{} already exists and holds no talia executable; nothing was overwritten",
            destination.display()
        ));
    }
    let bin_meta = match fs::symlink_metadata(destination_bin) {
        Ok(meta) => meta,
        Err(_) => {
            return Err(format!(
                "{} already exists and holds no talia executable; nothing was overwritten",
                destination.display()
            ));
        }
    };
    if bin_meta.file_type().is_symlink() || !bin_meta.is_file() || !is_executable(&bin_meta) {
        return Err(format!(
            "{} already exists and holds no talia executable; nothing was overwritten",
            destination.display()
        ));
    }
    check_owned_and_private(destination, &dest_meta)?;
    check_owned_and_private(destination_bin, &bin_meta)?;
    Ok(true)
}

fn curl_download(url: &str, destination: &Path, json_headers: bool) -> Result<(), String> {
    let mut command = process::Command::new("curl");
    command
        .arg("-q")
        .args(["--proto", "=https,file"])
        .args(["--proto-redir", "=https"])
        .arg("-fsSL");
    if json_headers {
        command
            .args(["-H", "Accept: application/vnd.github+json"])
            .args([
                "-H",
                &format!("User-Agent: talia/{}", env!("CARGO_PKG_VERSION")),
            ]);
    }
    command.arg("-o").arg(destination).arg(url);
    let output = talia::observe::account::output(&mut command, "curl").map_err(|error| {
        if error.kind() == std::io::ErrorKind::NotFound {
            "install curl before running talia upgrade".to_string()
        } else {
            format!("cannot run curl: {error}")
        }
    })?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
        if stderr.is_empty() {
            return Err(format!("could not download {url}: {}", output.status));
        }
        return Err(format!("could not download {url}: {stderr}"));
    }
    Ok(())
}

fn fetch_latest_version(url: &str) -> Result<String, String> {
    validate_url("TALIA_LATEST_RELEASE_URL", url)?;
    let work = UpgradeTempDir::new(&env::temp_dir(), "talia-upgrade-check")?;
    let response_path = work.path().join("latest.json");
    curl_download(url, &response_path, true)?;
    let body = fs::read_to_string(&response_path)
        .map_err(|error| format!("cannot read release metadata from {url}: {error}"))?;
    let json: serde_json::Value = serde_json::from_str(&body)
        .map_err(|error| format!("invalid release metadata JSON from {url}: {error}"))?;
    let tag = json
        .get("tag_name")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| format!("release metadata from {url} is missing a string `tag_name`"))?;
    normalize_version(tag)
}

fn parse_sha256sums(contents: &str, archive: &str, sums_url: &str) -> Result<String, String> {
    let mut matches = 0usize;
    let mut expected = None;
    for line in contents.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields.len() != 2 {
            continue;
        }
        let file = fields[1];
        if file == archive || file.strip_prefix('*') == Some(archive) {
            matches += 1;
            let digest = fields[0];
            if digest.len() == 64 && digest.bytes().all(|byte| byte.is_ascii_hexdigit()) {
                expected = Some(digest.to_ascii_lowercase());
            }
        }
    }
    match (matches, expected) {
        (1, Some(hash)) => Ok(hash),
        _ => Err(format!(
            "no unique valid checksum for {archive} in {sums_url}; this target may not be published"
        )),
    }
}

fn validate_archive_listing(archive_path: &Path, bundle_name: &str) -> Result<(), String> {
    let output = talia::observe::account::output(
        process::Command::new("tar").arg("-tzf").arg(archive_path),
        "tar",
    )
    .map_err(|error| format!("cannot run tar: {error}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
        return Err(format!(
            "could not inspect {}: {stderr}",
            archive_path.display()
        ));
    }
    let listing = String::from_utf8_lossy(&output.stdout);
    let mut saw_entry = false;
    for raw_line in listing.lines() {
        let entry = raw_line.trim();
        if entry.is_empty() {
            continue;
        }
        saw_entry = true;
        let normalized = entry.strip_prefix("./").unwrap_or(entry);
        if normalized.starts_with('/') {
            return Err(format!("archive contains absolute path {entry:?}"));
        }
        let mut first_normal = None;
        for component in Path::new(normalized).components() {
            match component {
                Component::Normal(part) => {
                    if first_normal.is_none() {
                        first_normal = Some(part);
                    }
                }
                Component::CurDir => {}
                Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                    return Err(format!("archive contains unsafe path {entry:?}"));
                }
            }
        }
        if first_normal.and_then(|part| part.to_str()) != Some(bundle_name) {
            return Err(format!(
                "archive contains path {entry:?} outside expected root {bundle_name}"
            ));
        }
    }
    if !saw_entry {
        return Err(format!("archive {} is empty", archive_path.display()));
    }
    Ok(())
}

fn validate_symlink_within(bundle_root: &Path, entry_path: &Path) -> Result<(), String> {
    let target = fs::read_link(entry_path)
        .map_err(|error| format!("cannot read symlink {}: {error}", entry_path.display()))?;
    if target.is_absolute() {
        return Err(format!(
            "archive symlink {} points to absolute path {}",
            entry_path.display(),
            target.display()
        ));
    }
    let rel_parent = entry_path
        .parent()
        .and_then(|parent| parent.strip_prefix(bundle_root).ok())
        .ok_or_else(|| format!("symlink {} is outside bundle root", entry_path.display()))?;
    let mut depth = rel_parent
        .components()
        .filter(|component| matches!(component, Component::Normal(_)))
        .count();
    for component in target.components() {
        match component {
            Component::CurDir => {}
            Component::Normal(_) => depth += 1,
            Component::ParentDir => {
                if depth == 0 {
                    return Err(format!(
                        "archive symlink {} escapes bundle root via {}",
                        entry_path.display(),
                        target.display()
                    ));
                }
                depth -= 1;
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "archive symlink {} escapes bundle root via {}",
                    entry_path.display(),
                    target.display()
                ));
            }
        }
    }
    Ok(())
}

fn validate_tree_symlinks(bundle_root: &Path, current: &Path) -> Result<(), String> {
    let entries = fs::read_dir(current)
        .map_err(|error| format!("cannot read {}: {error}", current.display()))?;
    for entry in entries {
        let entry = entry.map_err(|error| error.to_string())?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)
            .map_err(|error| format!("cannot inspect {}: {error}", path.display()))?;
        if meta.file_type().is_symlink() {
            validate_symlink_within(bundle_root, &path)?;
        } else if meta.is_dir() {
            validate_tree_symlinks(bundle_root, &path)?;
        }
    }
    Ok(())
}

#[cfg(unix)]
fn clear_group_other_write(path: &Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    let mode = fs::symlink_metadata(path)
        .map_err(|error| format!("cannot inspect {}: {error}", path.display()))?
        .permissions()
        .mode();
    let tightened = mode & !0o022;
    if tightened != mode {
        fs::set_permissions(path, fs::Permissions::from_mode(tightened))
            .map_err(|error| format!("cannot set permissions on {}: {error}", path.display()))?;
    }
    Ok(())
}

#[cfg(not(unix))]
fn clear_group_other_write(_path: &Path) -> Result<(), String> {
    Ok(())
}

fn validate_extracted_bundle(stage_dir: &Path, bundle_name: &str) -> Result<PathBuf, String> {
    let mut top_entries = Vec::new();
    for entry in fs::read_dir(stage_dir)
        .map_err(|error| format!("cannot read {}: {error}", stage_dir.display()))?
    {
        let entry = entry.map_err(|error| error.to_string())?;
        top_entries.push(entry.file_name());
    }
    if top_entries.len() != 1 || top_entries[0].to_str() != Some(bundle_name) {
        return Err(format!(
            "archive did not unpack a single {bundle_name} directory"
        ));
    }
    let staged_bundle = stage_dir.join(bundle_name);
    let bundle_meta = fs::symlink_metadata(&staged_bundle)
        .map_err(|error| format!("cannot inspect {}: {error}", staged_bundle.display()))?;
    if bundle_meta.file_type().is_symlink() || !bundle_meta.is_dir() {
        return Err(format!("archive root {bundle_name} is not a directory"));
    }
    validate_tree_symlinks(&staged_bundle, &staged_bundle)?;
    let staged_bin = staged_bundle.join("talia");
    let bin_meta = fs::symlink_metadata(&staged_bin)
        .map_err(|_| format!("archive does not contain an executable {bundle_name}/talia"))?;
    if bin_meta.file_type().is_symlink() || !bin_meta.is_file() || !is_executable(&bin_meta) {
        return Err(format!(
            "archive does not contain an executable {bundle_name}/talia"
        ));
    }
    clear_group_other_write(&staged_bundle)?;
    clear_group_other_write(&staged_bin)?;
    Ok(staged_bundle)
}

fn install_release(
    target_version: &str,
    target: &str,
    install_root: &Path,
    destination: &Path,
    base_url: &str,
) -> Result<(), String> {
    check_linux_glibc()?;
    validate_url("TALIA_RELEASE_BASE_URL", base_url)?;
    let bundle_name = format!("talia-{target_version}-{target}");
    let archive_name = format!("{bundle_name}.tar.gz");
    let release_url = format!("{}/v{target_version}", base_url.trim_end_matches('/'));
    let sums_url = format!("{release_url}/SHA256SUMS");
    let archive_url = format!("{release_url}/{archive_name}");

    let work = UpgradeTempDir::new(&env::temp_dir(), "talia-upgrade")?;
    let sums_path = work.path().join("SHA256SUMS");
    let archive_path = work.path().join(&archive_name);

    curl_download(&sums_url, &sums_path, false)?;
    let sums_text = fs::read_to_string(&sums_path)
        .map_err(|error| format!("cannot read downloaded SHA256SUMS: {error}"))?;
    let expected = parse_sha256sums(&sums_text, &archive_name, &sums_url)?;

    curl_download(&archive_url, &archive_path, false)?;
    let archive_bytes = fs::read(&archive_path)
        .map_err(|error| format!("cannot read downloaded {archive_name}: {error}"))?;
    let actual = certification::checksum(&archive_bytes);
    if actual != expected {
        return Err(format!(
            "SHA-256 checksum mismatch for {archive_name}: expected {expected}, got {actual}"
        ));
    }

    validate_archive_listing(&archive_path, &bundle_name)?;

    fs::create_dir_all(install_root)
        .map_err(|error| format!("cannot create {}: {error}", install_root.display()))?;
    let stage = UpgradeTempDir::new(install_root, ".talia-stage")?;
    let output = talia::observe::account::output(
        process::Command::new("tar")
            .arg("-xzf")
            .arg(&archive_path)
            .arg("-C")
            .arg(stage.path()),
        "tar",
    )
    .map_err(|error| format!("cannot run tar: {error}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
        return Err(format!("could not unpack {archive_name}: {stderr}"));
    }

    let staged_bundle = validate_extracted_bundle(stage.path(), &bundle_name)?;
    if fs::symlink_metadata(destination).is_ok() {
        return Err(format!(
            "could not publish {}; destination already exists and nothing was overwritten",
            destination.display()
        ));
    }
    fs::rename(&staged_bundle, destination).map_err(|error| {
        format!(
            "could not publish {}: {error}; nothing was overwritten",
            destination.display()
        )
    })?;
    Ok(())
}

#[cfg(unix)]
fn swap_symlink(bin_dir: &Path, link_path: &Path, target_bin: &Path) -> Result<(), String> {
    fs::create_dir_all(bin_dir)
        .map_err(|error| format!("cannot create {}: {error}", bin_dir.display()))?;
    let stage = UpgradeTempDir::new(bin_dir, ".talia-link")?;
    let pending = stage.path().join("talia");
    std::os::unix::fs::symlink(target_bin, &pending)
        .map_err(|error| format!("could not create symlink {}: {error}", pending.display()))?;
    fs::rename(&pending, link_path)
        .map_err(|error| format!("could not link {}: {error}", link_path.display()))?;
    Ok(())
}

#[cfg(not(unix))]
fn swap_symlink(_bin_dir: &Path, _link_path: &Path, _target_bin: &Path) -> Result<(), String> {
    Err("talia upgrade is supported on macOS ARM64, Linux x86-64, and Linux ARM64 only".into())
}

fn path_contains(dir: &Path) -> bool {
    env::var_os("PATH")
        .map(|paths| env::split_paths(&paths).any(|entry| entry == dir))
        .unwrap_or(false)
}

fn emit_report(
    report: &UpgradeReport,
    json: bool,
    reused: bool,
    explicit_version: bool,
    bin_dir: &Path,
) -> Result<(), String> {
    if json {
        let text = serde_json::to_string_pretty(report).map_err(|error| error.to_string())?;
        println!("{text}");
        return Ok(());
    }
    match report.status {
        "up_to_date" => {
            if let Some(install_path) = &report.install_path {
                println!(
                    "Talia {} is up to date ({} -> {}).",
                    report.current_version, report.link_path, install_path
                );
            } else {
                println!("Talia {} is up to date.", report.current_version);
            }
        }
        "update_available" => {
            println!(
                "Update available: {} -> {}",
                report.current_version, report.target_version
            );
            if explicit_version {
                println!(
                    "Run `talia upgrade --version {}` to install it.",
                    report.target_version
                );
            } else {
                println!("Run `talia upgrade` to install it.");
            }
        }
        "upgraded" | "switched" => {
            let verb = if report.status == "upgraded" {
                "Upgraded"
            } else {
                "Switched"
            };
            println!(
                "{verb} Talia {} -> {}",
                report.current_version, report.target_version
            );
            if reused {
                println!("Reused existing installation (not re-downloaded).");
            }
            if let Some(install_path) = &report.install_path {
                println!("Installed: {install_path}");
            }
            println!("Linked: {}", report.link_path);
            if let Some(previous) = &report.previous_target
                && report.install_path.as_deref() != Some(previous.as_str())
            {
                println!("Previous target: {previous}");
            }
            if !path_contains(bin_dir) {
                println!("Add {} to PATH to run `talia` directly.", bin_dir.display());
            }
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn run_upgrade(args: UpgradeArgs) -> Result<(), String> {
    let target = detect_target()?;
    let current_version = env!("CARGO_PKG_VERSION").to_string();
    let explicit_version = args.version.is_some();
    let target_version = match args.version {
        Some(raw) => normalize_version(&raw)?,
        None => {
            let latest_url = non_empty_env("TALIA_LATEST_RELEASE_URL")
                .unwrap_or_else(|| DEFAULT_LATEST_RELEASE_URL.to_string());
            fetch_latest_version(&latest_url)?
        }
    };

    let (install_root, bin_dir, explicit_install_root) = resolve_paths()?;
    let bundle_name = format!("talia-{target_version}-{target}");
    let destination = install_root.join(&bundle_name);
    let destination_bin = destination.join("talia");
    let link_path = bin_dir.join("talia");

    if args.check {
        let previous_target = fs::symlink_metadata(&link_path)
            .ok()
            .filter(|meta| meta.file_type().is_symlink())
            .and_then(|_| fs::read_link(&link_path).ok())
            .map(|path| path.display().to_string());
        let installed_path = fs::symlink_metadata(&destination_bin)
            .ok()
            .filter(|meta| !meta.file_type().is_symlink() && meta.is_file())
            .map(|_| destination_bin.display().to_string());
        let needs_change = if explicit_version {
            target_version != current_version
        } else {
            is_newer_version(&current_version, &target_version)
        };
        let report = UpgradeReport {
            current_version,
            target_version,
            status: if needs_change {
                "update_available"
            } else {
                "up_to_date"
            },
            install_path: installed_path,
            link_path: link_path.display().to_string(),
            previous_target,
        };
        return emit_report(&report, args.json, false, explicit_version, &bin_dir);
    }

    check_managed_install(&install_root, explicit_install_root)?;
    let previous_target = inspect_link(&link_path)?;
    let previous_target_str = previous_target
        .as_ref()
        .map(|path| path.display().to_string());

    if !explicit_version
        && target_version != current_version
        && !is_newer_version(&current_version, &target_version)
    {
        let report = UpgradeReport {
            current_version,
            target_version,
            status: "up_to_date",
            install_path: previous_target_str.clone(),
            link_path: link_path.display().to_string(),
            previous_target: previous_target_str,
        };
        return emit_report(&report, args.json, false, explicit_version, &bin_dir);
    }

    let already_installed = inspect_existing_destination(&destination, &destination_bin)?;
    if target_version == current_version
        && already_installed
        && previous_target.as_deref() == Some(destination_bin.as_path())
    {
        let report = UpgradeReport {
            current_version,
            target_version,
            status: "up_to_date",
            install_path: Some(destination_bin.display().to_string()),
            link_path: link_path.display().to_string(),
            previous_target: previous_target_str,
        };
        return emit_report(&report, args.json, true, explicit_version, &bin_dir);
    }

    if !already_installed {
        let base_url = non_empty_env("TALIA_RELEASE_BASE_URL")
            .unwrap_or_else(|| DEFAULT_RELEASE_BASE_URL.to_string());
        install_release(
            &target_version,
            target,
            &install_root,
            &destination,
            &base_url,
        )?;
    }

    swap_symlink(&bin_dir, &link_path, &destination_bin)?;
    let status = if is_newer_version(&current_version, &target_version) {
        "upgraded"
    } else {
        "switched"
    };
    let report = UpgradeReport {
        current_version,
        target_version,
        status,
        install_path: Some(destination_bin.display().to_string()),
        link_path: link_path.display().to_string(),
        previous_target: previous_target_str,
    };
    emit_report(
        &report,
        args.json,
        already_installed,
        explicit_version,
        &bin_dir,
    )
}
