use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

static TEMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "talia-upgrade-test-{label}-{}-{nanos}-{id}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn current_target() -> &'static str {
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        "aarch64-apple-darwin"
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        "x86_64-unknown-linux-gnu"
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        "aarch64-unknown-linux-gnu"
    }
}

fn file_url(path: &Path) -> String {
    format!("file://{}", path.display())
}

#[cfg(unix)]
fn write_executable(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, body).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

#[cfg(unix)]
fn build_mock_release(
    mirror: &Path,
    version: &str,
    extra_setup: impl FnOnce(&Path),
) -> (PathBuf, PathBuf, String) {
    let target = current_target();
    let bundle_name = format!("talia-{version}-{target}");
    let archive_name = format!("{bundle_name}.tar.gz");
    let release_dir = mirror.join(format!("v{version}"));
    fs::create_dir_all(&release_dir).unwrap();

    let staging = TempDir::new("pack");
    let bundle_dir = staging.0.join(&bundle_name);
    fs::create_dir_all(&bundle_dir).unwrap();
    write_executable(
        &bundle_dir.join("talia"),
        &format!("#!/bin/sh\nprintf 'Talia {version} (mock)\\n'\n"),
    );
    fs::write(bundle_dir.join("README.txt"), "mock release\n").unwrap();
    extra_setup(&bundle_dir);

    let archive_path = release_dir.join(&archive_name);
    let status = Command::new("tar")
        .arg("-czf")
        .arg(&archive_path)
        .arg("-C")
        .arg(&staging.0)
        .arg(&bundle_name)
        .status()
        .unwrap();
    assert!(status.success(), "tar failed creating mock release");

    let bytes = fs::read(&archive_path).unwrap();
    let sha = talia::certification::checksum(&bytes);
    let sums_path = release_dir.join("SHA256SUMS");
    fs::write(&sums_path, format!("{sha}  {archive_name}\n")).unwrap();
    (archive_path, sums_path, sha)
}

fn write_latest_json(dir: &Path, tag_name: &str) -> PathBuf {
    let path = dir.join("latest.json");
    fs::write(&path, format!("{{\"tag_name\": \"{tag_name}\"}}\n")).unwrap();
    path
}

fn run_upgrade(
    args: &[&str],
    install_root: Option<&Path>,
    bin_dir: &Path,
    mirror: &Path,
    latest_json: &Path,
) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .arg("upgrade")
        .args(args)
        .env("TALIA_BIN_DIR", bin_dir)
        .env("TALIA_RELEASE_BASE_URL", file_url(mirror))
        .env("TALIA_LATEST_RELEASE_URL", file_url(latest_json))
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1");
    if let Some(root) = install_root {
        command.env("TALIA_INSTALL_ROOT", root);
    } else {
        command.env_remove("TALIA_INSTALL_ROOT");
    }
    command.output().unwrap()
}

#[cfg(unix)]
#[test]
fn upgrade_check_reports_update_available_without_modifying_disk() {
    let temp = TempDir::new("check-avail");
    let install_root = temp.0.join("opt");
    let bin_dir = temp.0.join("bin");
    let mirror = temp.0.join("mirror");
    fs::create_dir_all(&mirror).unwrap();
    let latest = write_latest_json(&temp.0, "v9.9.9");

    let json_out = run_upgrade(
        &["--check", "--json"],
        Some(&install_root),
        &bin_dir,
        &mirror,
        &latest,
    );
    let stdout = String::from_utf8_lossy(&json_out.stdout);
    let stderr = String::from_utf8_lossy(&json_out.stderr);
    assert!(json_out.status.success(), "{stdout}{stderr}");
    let report: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(report["current_version"], env!("CARGO_PKG_VERSION"));
    assert_eq!(report["target_version"], "9.9.9");
    assert_eq!(report["status"], "update_available");
    assert!(report["install_path"].is_null());
    assert_eq!(report["link_path"], bin_dir.join("talia").to_str().unwrap());
    assert!(report["previous_target"].is_null());
    assert!(!install_root.exists());
    assert!(!bin_dir.exists());

    let text_out = run_upgrade(
        &["--check"],
        Some(&install_root),
        &bin_dir,
        &mirror,
        &latest,
    );
    let text = String::from_utf8_lossy(&text_out.stdout);
    assert!(text_out.status.success(), "{text}");
    assert!(text.contains("Update available:"), "{text}");
    assert!(text.contains("9.9.9"), "{text}");
    assert!(!install_root.exists());
    assert!(!bin_dir.exists());
}

#[cfg(unix)]
#[test]
fn upgrade_check_reports_up_to_date_when_latest_matches_current() {
    let temp = TempDir::new("check-current");
    let install_root = temp.0.join("opt");
    let bin_dir = temp.0.join("bin");
    let mirror = temp.0.join("mirror");
    fs::create_dir_all(&mirror).unwrap();
    let current = env!("CARGO_PKG_VERSION");
    let latest = write_latest_json(&temp.0, &format!("v{current}"));

    let json_out = run_upgrade(
        &["--check", "--json"],
        Some(&install_root),
        &bin_dir,
        &mirror,
        &latest,
    );
    let stdout = String::from_utf8_lossy(&json_out.stdout);
    let stderr = String::from_utf8_lossy(&json_out.stderr);
    assert!(json_out.status.success(), "{stdout}{stderr}");
    let report: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(report["current_version"], current);
    assert_eq!(report["target_version"], current);
    assert_eq!(report["status"], "up_to_date");

    let text_out = run_upgrade(
        &["--check"],
        Some(&install_root),
        &bin_dir,
        &mirror,
        &latest,
    );
    let text = String::from_utf8_lossy(&text_out.stdout);
    assert!(text_out.status.success(), "{text}");
    assert!(text.contains("is up to date"), "{text}");
    assert!(!install_root.exists());
}

#[cfg(unix)]
#[test]
fn upgrade_unpacks_verifies_sha256_and_atomically_swaps_symlink() {
    let temp = TempDir::new("full-upgrade");
    let install_root = temp.0.join("opt");
    let bin_dir = temp.0.join("bin");
    let mirror = temp.0.join("mirror");
    fs::create_dir_all(&bin_dir).unwrap();
    build_mock_release(&mirror, "9.9.9", |_| {});
    let latest = write_latest_json(&temp.0, "v9.9.9");

    let old_dir = install_root.join(format!(
        "talia-{}-{}",
        env!("CARGO_PKG_VERSION"),
        current_target()
    ));
    fs::create_dir_all(&old_dir).unwrap();
    let old_bin = old_dir.join("talia");
    write_executable(&old_bin, "#!/bin/sh\nprintf 'old\\n'\n");
    let link_path = bin_dir.join("talia");
    std::os::unix::fs::symlink(&old_bin, &link_path).unwrap();

    let output = run_upgrade(&["--json"], Some(&install_root), &bin_dir, &mirror, &latest);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stdout}{stderr}");

    let expected_bin = install_root
        .join(format!("talia-9.9.9-{}", current_target()))
        .join("talia");
    let report: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(report["current_version"], env!("CARGO_PKG_VERSION"));
    assert_eq!(report["target_version"], "9.9.9");
    assert_eq!(report["status"], "upgraded");
    assert_eq!(report["install_path"], expected_bin.to_str().unwrap());
    assert_eq!(report["link_path"], link_path.to_str().unwrap());
    assert_eq!(report["previous_target"], old_bin.to_str().unwrap());

    assert_eq!(fs::read_link(&link_path).unwrap(), expected_bin);
    let run_mock = Command::new(&link_path).output().unwrap();
    assert!(run_mock.status.success());
    assert_eq!(
        String::from_utf8_lossy(&run_mock.stdout).trim(),
        "Talia 9.9.9 (mock)"
    );

    assert!(fs::read_dir(&install_root).unwrap().all(|entry| {
        !entry
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".talia-")
    }));
    assert!(fs::read_dir(&bin_dir).unwrap().all(|entry| {
        !entry
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".talia-")
    }));
}

#[cfg(unix)]
#[test]
fn upgrade_reuses_existing_owned_install_and_reports_up_to_date_when_linked() {
    use std::os::unix::fs::PermissionsExt;

    let temp = TempDir::new("reuse-and-uptodate");
    let install_root = temp.0.join("opt");
    let bin_dir = temp.0.join("bin");
    let missing_mirror = temp.0.join("no-such-mirror");
    let current = env!("CARGO_PKG_VERSION");
    let latest = write_latest_json(&temp.0, &format!("v{current}"));

    let bundle_dir = install_root.join(format!("talia-{current}-{}", current_target()));
    fs::create_dir_all(&bundle_dir).unwrap();
    fs::set_permissions(&bundle_dir, fs::Permissions::from_mode(0o755)).unwrap();
    let bin = bundle_dir.join("talia");
    write_executable(&bin, "#!/bin/sh\nprintf 'existing\\n'\n");

    let first = run_upgrade(
        &["--json", "--version", current],
        Some(&install_root),
        &bin_dir,
        &missing_mirror,
        &latest,
    );
    let stdout = String::from_utf8_lossy(&first.stdout);
    let stderr = String::from_utf8_lossy(&first.stderr);
    assert!(first.status.success(), "{stdout}{stderr}");
    let report: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(report["status"], "switched");
    assert_eq!(report["install_path"], bin.to_str().unwrap());
    assert_eq!(fs::read_link(bin_dir.join("talia")).unwrap(), bin);

    let second = run_upgrade(
        &["--json"],
        Some(&install_root),
        &bin_dir,
        &missing_mirror,
        &latest,
    );
    let stdout2 = String::from_utf8_lossy(&second.stdout);
    let stderr2 = String::from_utf8_lossy(&second.stderr);
    assert!(second.status.success(), "{stdout2}{stderr2}");
    let report2: serde_json::Value = serde_json::from_str(&stdout2).unwrap();
    assert_eq!(report2["status"], "up_to_date");
    assert_eq!(report2["previous_target"], bin.to_str().unwrap());

    fs::set_permissions(&bundle_dir, fs::Permissions::from_mode(0o775)).unwrap();
    let writable = run_upgrade(
        &["--version", current],
        Some(&install_root),
        &bin_dir,
        &missing_mirror,
        &latest,
    );
    let writable_err = String::from_utf8_lossy(&writable.stderr);
    assert_eq!(writable.status.code(), Some(2), "{writable_err}");
    assert!(
        writable_err.contains("not owned by you or others can write it"),
        "{writable_err}"
    );
}

#[cfg(unix)]
#[test]
fn upgrade_rejects_corrupt_tarball_and_bad_sha256sums_without_modifying_link() {
    let temp = TempDir::new("corrupt");
    let install_root = temp.0.join("opt");
    let bin_dir = temp.0.join("bin");
    let mirror = temp.0.join("mirror");
    fs::create_dir_all(&bin_dir).unwrap();
    let (archive_path, sums_path, _sha) = build_mock_release(&mirror, "9.9.9", |_| {});
    let latest = write_latest_json(&temp.0, "v9.9.9");

    let old_target = temp.0.join("previous-talia");
    write_executable(&old_target, "#!/bin/sh\nexit 0\n");
    let link_path = bin_dir.join("talia");
    std::os::unix::fs::symlink(&old_target, &link_path).unwrap();

    fs::write(&archive_path, b"corrupted archive bytes").unwrap();
    let corrupt_out = run_upgrade(&[], Some(&install_root), &bin_dir, &mirror, &latest);
    let corrupt_err = String::from_utf8_lossy(&corrupt_out.stderr);
    assert_eq!(corrupt_out.status.code(), Some(2), "{corrupt_err}");
    assert!(
        corrupt_err.contains("SHA-256 checksum mismatch"),
        "{corrupt_err}"
    );
    assert_eq!(fs::read_link(&link_path).unwrap(), old_target);
    assert!(!install_root.exists());

    fs::write(&sums_path, "not-a-valid-sha256  other.tar.gz\n").unwrap();
    let bad_sums = run_upgrade(&[], Some(&install_root), &bin_dir, &mirror, &latest);
    let bad_err = String::from_utf8_lossy(&bad_sums.stderr);
    assert_eq!(bad_sums.status.code(), Some(2), "{bad_err}");
    assert!(bad_err.contains("no unique valid checksum"), "{bad_err}");
    assert_eq!(fs::read_link(&link_path).unwrap(), old_target);
    assert!(!install_root.exists());
}

#[cfg(unix)]
#[test]
fn upgrade_refuses_regular_file_and_directory_symlink_at_bin_dir() {
    let temp = TempDir::new("non-symlink");
    let install_root = temp.0.join("opt");
    let bin_dir = temp.0.join("bin");
    let mirror = temp.0.join("mirror");
    fs::create_dir_all(&bin_dir).unwrap();
    build_mock_release(&mirror, "9.9.9", |_| {});
    let latest = write_latest_json(&temp.0, "v9.9.9");

    let regular = bin_dir.join("talia");
    write_executable(&regular, "#!/bin/sh\nprintf 'manual\\n'\n");
    let out = run_upgrade(&[], Some(&install_root), &bin_dir, &mirror, &latest);
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{err}");
    assert!(err.contains("exists and is not a symlink"), "{err}");
    assert!(
        !fs::symlink_metadata(&regular)
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert_eq!(
        fs::read_to_string(&regular).unwrap(),
        "#!/bin/sh\nprintf 'manual\\n'\n"
    );

    fs::remove_file(&regular).unwrap();
    let dir_target = temp.0.join("some-dir");
    fs::create_dir_all(&dir_target).unwrap();
    std::os::unix::fs::symlink(&dir_target, &regular).unwrap();
    let out_dir = run_upgrade(&[], Some(&install_root), &bin_dir, &mirror, &latest);
    let err_dir = String::from_utf8_lossy(&out_dir.stderr);
    assert_eq!(out_dir.status.code(), Some(2), "{err_dir}");
    assert!(err_dir.contains("symlink to a directory"), "{err_dir}");
    assert_eq!(fs::read_link(&regular).unwrap(), dir_target);
}

#[cfg(unix)]
#[test]
fn upgrade_version_flag_supports_explicit_version_and_rejects_invalid() {
    let temp = TempDir::new("version-flag");
    let install_root = temp.0.join("opt");
    let bin_dir = temp.0.join("bin");
    let mirror = temp.0.join("mirror");
    build_mock_release(&mirror, "0.6.0", |_| {});
    build_mock_release(&mirror, "9.9.9", |_| {});
    let unused_latest = temp.0.join("unused-latest.json");

    for invalid in ["../evil", "v../evil", "0.7.0/bad", "abc", ""] {
        let out = run_upgrade(
            &["--version", invalid],
            Some(&install_root),
            &bin_dir,
            &mirror,
            &unused_latest,
        );
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "version {invalid:?}: {err}");
        assert!(
            err.contains("invalid version"),
            "version {invalid:?}: {err}"
        );
    }

    let up = run_upgrade(
        &["--version", "v9.9.9", "--json"],
        Some(&install_root),
        &bin_dir,
        &mirror,
        &unused_latest,
    );
    let up_stdout = String::from_utf8_lossy(&up.stdout);
    let up_stderr = String::from_utf8_lossy(&up.stderr);
    assert!(up.status.success(), "{up_stdout}{up_stderr}");
    let up_report: serde_json::Value = serde_json::from_str(&up_stdout).unwrap();
    assert_eq!(up_report["target_version"], "9.9.9");
    assert_eq!(up_report["status"], "upgraded");

    let down = run_upgrade(
        &["--version", "0.6.0", "--json"],
        Some(&install_root),
        &bin_dir,
        &mirror,
        &unused_latest,
    );
    let down_stdout = String::from_utf8_lossy(&down.stdout);
    let down_stderr = String::from_utf8_lossy(&down.stderr);
    assert!(down.status.success(), "{down_stdout}{down_stderr}");
    let down_report: serde_json::Value = serde_json::from_str(&down_stdout).unwrap();
    assert_eq!(down_report["target_version"], "0.6.0");
    assert_eq!(down_report["status"], "switched");
    assert_eq!(down_report["previous_target"], up_report["install_path"]);
}

#[cfg(unix)]
#[test]
fn upgrade_refuses_unmanaged_binary_without_explicit_install_root() {
    let temp = TempDir::new("unmanaged");
    let home = temp.0.join("home");
    let bin_dir = home.join(".local/bin");
    let mirror = temp.0.join("mirror");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&mirror).unwrap();
    let latest = write_latest_json(&temp.0, "v9.9.9");

    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["upgrade", "--version", "9.9.9"])
        .env("HOME", &home)
        .env("TALIA_BIN_DIR", &bin_dir)
        .env("TALIA_RELEASE_BASE_URL", file_url(&mirror))
        .env("TALIA_LATEST_RELEASE_URL", file_url(&latest))
        .env_remove("TALIA_INSTALL_ROOT")
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains("outside the managed install root")
            || stderr.contains("built with Cargo")
            || stderr.contains("managed by Homebrew"),
        "{stderr}"
    );
    assert!(!bin_dir.exists());
}

#[cfg(unix)]
#[test]
fn upgrade_rejects_escaping_symlink_in_archive() {
    let temp = TempDir::new("symlink-escape");
    let install_root = temp.0.join("opt");
    let bin_dir = temp.0.join("bin");
    let mirror = temp.0.join("mirror");
    build_mock_release(&mirror, "9.9.9", |bundle_dir| {
        std::os::unix::fs::symlink("../../outside", bundle_dir.join("escape")).unwrap();
    });
    let latest = write_latest_json(&temp.0, "v9.9.9");

    let output = run_upgrade(&[], Some(&install_root), &bin_dir, &mirror, &latest);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(stderr.contains("escapes bundle root"), "{stderr}");
    assert!(
        !install_root
            .join(format!("talia-9.9.9-{}", current_target()))
            .exists()
    );
    assert!(fs::read_dir(&install_root).unwrap().next().is_none());
    assert!(!bin_dir.exists());
}
