#[cfg(feature = "native")]
use super::*;

#[cfg(feature = "native")]
fn repository_path(git: &str) -> Result<PathBuf, String> {
    Ok(cache_dir()?
        .join("git")
        .join(hash::checksum(git.as_bytes())))
}

#[cfg(feature = "native")]
pub(super) fn fetch_repository(git: &str) -> Result<PathBuf, String> {
    use std::process::Command;
    let repository = repository_path(git)?;
    fs::create_dir_all(repository.parent().unwrap()).map_err(|error| error.to_string())?;
    if repository.is_dir() {
        git_status(
            Command::new("git").args([
                "-C",
                repository.to_str().unwrap(),
                "remote",
                "set-url",
                "origin",
                git,
            ]),
            "set dependency remote",
        )?;
        git_status(
            Command::new("git").args([
                "-C",
                repository.to_str().unwrap(),
                "fetch",
                "--force",
                "--prune",
                "--tags",
                "origin",
            ]),
            "fetch dependency",
        )?;
    } else {
        git_status(
            Command::new("git").args([
                "clone",
                "--mirror",
                "--",
                git,
                repository.to_str().unwrap(),
            ]),
            "clone dependency",
        )?;
    }
    Ok(repository)
}

#[cfg(feature = "native")]
pub(super) fn fetch_locked_package(package: &LockedPackage) -> Result<String, String> {
    let cached_repository = repository_path(&package.git)?;
    if cached_repository.is_dir() && resolve_commit(&cached_repository, &package.commit).is_ok() {
        return extract(&cached_repository, &package.commit);
    }
    let repository = fetch_repository(&package.git).map_err(|error| {
        format!(
            "cannot fetch dependency {} at commit {}: {error}",
            package.name, package.commit
        )
    })?;
    if resolve_commit(&repository, &package.commit).is_err() {
        git_status(
            std::process::Command::new("git").args([
                "-C",
                repository.to_str().unwrap(),
                "fetch",
                "--force",
                "origin",
                &package.commit,
            ]),
            "fetch locked dependency commit",
        )
        .map_err(|error| {
            format!(
                "cannot fetch dependency {} at commit {}: {error}",
                package.name, package.commit
            )
        })?;
    }
    let resolved = resolve_commit(&repository, &package.commit).map_err(|error| {
        format!(
            "cannot fetch dependency {} at commit {}: {error}",
            package.name, package.commit
        )
    })?;
    if resolved != package.commit {
        return Err(format!(
            "dependency {} resolved locked commit {} to {resolved}",
            package.name, package.commit
        ));
    }
    extract(&repository, &package.commit)
}

#[cfg(feature = "native")]
fn git_status(command: &mut std::process::Command, action: &str) -> Result<(), String> {
    let output = crate::observe::account::output(command, "git")
        .map_err(|error| format!("cannot run git to {action}: {error}"))?;
    if output.status.success() {
        Ok(())
    } else {
        Err(format!(
            "git failed to {action}: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ))
    }
}

#[cfg(feature = "native")]
pub(super) fn git_output(
    repository: &Path,
    arguments: &[&str],
    action: &str,
) -> Result<Vec<u8>, String> {
    let output = crate::observe::account::output(
        std::process::Command::new("git")
            .arg("-C")
            .arg(repository)
            .args(arguments),
        "git",
    )
    .map_err(|error| format!("cannot run git to {action}: {error}"))?;
    if output.status.success() {
        Ok(output.stdout)
    } else {
        Err(format!(
            "git failed to {action}: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ))
    }
}

#[cfg(feature = "native")]
pub(super) fn highest_semver_tag(repository: &Path) -> Result<String, String> {
    let output = git_output(repository, &["tag", "--list"], "list dependency tags")?;
    String::from_utf8(output)
        .map_err(|_| "git tag output is not UTF-8".to_string())?
        .lines()
        .filter_map(|tag| Semver::parse(tag).map(|version| (version, tag.to_string())))
        .max_by(|left, right| left.0.cmp(&right.0).then_with(|| left.1.cmp(&right.1)))
        .map(|(_, tag)| tag)
        .ok_or_else(|| "dependency has no semver tags".into())
}

#[cfg(feature = "native")]
pub(super) fn resolve_commit(repository: &Path, version: &str) -> Result<String, String> {
    if Semver::parse(version).is_none() && !commit_version(version) {
        return Err(format!(
            "dependency version {version} is not a semver tag or commit hash"
        ));
    }
    let reference = if Semver::parse(version).is_some() {
        format!("refs/tags/{version}^{{commit}}")
    } else {
        format!("{version}^{{commit}}")
    };
    let output = git_output(
        repository,
        &["rev-parse", "--verify", &reference],
        "resolve dependency version",
    )?;
    Ok(String::from_utf8(output)
        .map_err(|_| "git commit hash is not UTF-8".to_string())?
        .trim()
        .to_string())
}

#[cfg(feature = "native")]
pub(super) fn manifest_at(repository: &Path, commit: &str) -> Result<Manifest, String> {
    let object = format!("{commit}:talia.toml");
    let output = git_output(repository, &["show", &object], "read dependency manifest")?;
    let text =
        String::from_utf8(output).map_err(|_| "dependency talia.toml is not UTF-8".to_string())?;
    Manifest::parse("dependency talia.toml", &text)
}
