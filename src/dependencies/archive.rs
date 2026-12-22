use super::*;

#[cfg(feature = "native")]
#[derive(Clone)]
struct TreeEntry {
    mode: String,
    path: String,
    bytes: Vec<u8>,
}

#[cfg(feature = "native")]
fn tree_entries(repository: &Path, commit: &str) -> Result<Vec<TreeEntry>, String> {
    let listing = git_output(
        repository,
        &["ls-tree", "-r", "-z", "--full-tree", commit],
        "inspect dependency tree",
    )?;
    let mut entries = Vec::new();
    let mut reader = super::blob_reader::BlobReader::new(repository);
    for record in listing
        .split(|byte| *byte == 0)
        .filter(|record| !record.is_empty())
    {
        let record = String::from_utf8(record.to_vec())
            .map_err(|_| "dependency contains a non-UTF-8 path".to_string())?;
        let (metadata, path) = record
            .split_once('\t')
            .ok_or_else(|| "unexpected git ls-tree output".to_string())?;
        validate_archive_path(path)?;
        let mut metadata = metadata.split_whitespace();
        let mode = metadata.next().ok_or("missing git tree mode")?.to_string();
        let kind = metadata.next().ok_or("missing git tree kind")?;
        let object = metadata
            .next()
            .ok_or("missing git tree object")?
            .to_string();
        if kind != "blob" {
            return Err(format!(
                "dependency contains unsupported {kind} entry {path}"
            ));
        }
        let bytes = reader.read(&object)?;
        if mode == "120000" {
            validate_symlink(path, &bytes)?;
        } else if !matches!(mode.as_str(), "100644" | "100755") {
            return Err(format!(
                "dependency contains unsupported mode {mode} for {path}"
            ));
        }
        entries.push(TreeEntry {
            mode,
            path: path.to_string(),
            bytes,
        });
    }
    entries.sort_by(|left, right| left.path.cmp(&right.path));
    Ok(entries)
}

pub fn validate_archive_path(path: &str) -> Result<(), String> {
    if path.is_empty() || path.starts_with('/') || path.contains('\\') {
        return Err(format!("dependency path leaves the cache: {path}"));
    }
    if path
        .split('/')
        .any(|component| component.is_empty() || matches!(component, "." | ".."))
    {
        return Err(format!("dependency path leaves the cache: {path}"));
    }
    Ok(())
}

pub(super) fn validate_symlink(path: &str, target: &[u8]) -> Result<(), String> {
    let target = std::str::from_utf8(target)
        .map_err(|_| format!("dependency symlink {path} has a non-UTF-8 target"))?;
    if Path::new(target).is_absolute() {
        return Err(format!("dependency symlink {path} leaves the cache"));
    }
    let mut depth = path.split('/').count() - 1;
    for component in Path::new(target).components() {
        match component {
            Component::CurDir => {}
            Component::Normal(_) => depth += 1,
            Component::ParentDir if depth > 0 => depth -= 1,
            Component::ParentDir => {
                return Err(format!("dependency symlink {path} leaves the cache"));
            }
            _ => return Err(format!("dependency symlink {path} leaves the cache")),
        }
    }
    Ok(())
}

#[cfg(feature = "native")]
fn entries_hash(entries: &[TreeEntry]) -> String {
    let mut content = hash::Sha256::new();
    for entry in entries {
        content.update(if entry.mode == "120000" {
            b"link\0"
        } else {
            b"file\0"
        });
        content.update(entry.path.as_bytes());
        content.update(&[0]);
        content.update(entry.bytes.len().to_string().as_bytes());
        content.update(&[0]);
        content.update(&entry.bytes);
        content.update(&[0]);
    }
    content.checksum()
}

#[cfg(feature = "native")]
pub(super) fn extract(repository: &Path, commit: &str) -> Result<String, String> {
    let entries = tree_entries(repository, commit)?;
    let content_hash = entries_hash(&entries);
    let packages = cache_dir()?.join("packages");
    let destination = packages.join(&content_hash);
    if destination.is_dir() && hash_directory(&destination)? == content_hash {
        return Ok(content_hash);
    }
    fs::create_dir_all(&packages).map_err(|error| error.to_string())?;
    let temporary = packages.join(format!(
        ".tmp-{}-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("dependency"),
        &content_hash[..12]
    ));
    if temporary.exists() {
        fs::remove_dir_all(&temporary).map_err(|error| error.to_string())?;
    }
    fs::create_dir(&temporary).map_err(|error| error.to_string())?;
    for entry in entries {
        let output = temporary.join(&entry.path);
        if let Some(parent) = output.parent() {
            fs::create_dir_all(parent).map_err(|error| error.to_string())?;
        }
        if entry.mode == "120000" {
            #[cfg(unix)]
            std::os::unix::fs::symlink(std::str::from_utf8(&entry.bytes).unwrap(), &output)
                .map_err(|error| error.to_string())?;
            #[cfg(not(unix))]
            return Err("dependency symlinks are not supported on this platform".into());
        } else {
            fs::write(&output, entry.bytes).map_err(|error| error.to_string())?;
        }
    }
    fs::write(temporary.join(CACHE_MARKER), format!("{content_hash}\n"))
        .map_err(|error| error.to_string())?;
    if hash_directory(&temporary)? != content_hash {
        return Err("dependency content hash changed during extraction".into());
    }
    if destination.is_dir() {
        fs::remove_dir_all(&destination).map_err(|error| error.to_string())?;
    } else if destination.exists() {
        fs::remove_file(&destination).map_err(|error| error.to_string())?;
    }
    fs::rename(&temporary, &destination).map_err(|error| error.to_string())?;
    Ok(content_hash)
}

pub(super) fn hash_directory(root: &Path) -> Result<String, String> {
    fn visit(
        root: &Path,
        directory: &Path,
        entries: &mut Vec<(String, bool, Vec<u8>)>,
    ) -> Result<(), String> {
        let mut children = fs::read_dir(directory)
            .map_err(|error| format!("{}: {error}", directory.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|error| error.to_string())?;
        children.sort_by_key(|entry| entry.file_name());
        for child in children {
            let path = child.path();
            let relative = path
                .strip_prefix(root)
                .map_err(|error| error.to_string())?
                .to_string_lossy()
                .replace('\\', "/");
            if relative == CACHE_MARKER {
                continue;
            }
            let metadata = fs::symlink_metadata(&path).map_err(|error| error.to_string())?;
            if metadata.file_type().is_symlink() {
                let target = fs::read_link(&path).map_err(|error| error.to_string())?;
                let target = target
                    .to_str()
                    .ok_or_else(|| format!("{}: symlink target is not UTF-8", path.display()))?;
                validate_symlink(&relative, target.as_bytes())?;
                entries.push((relative, true, target.as_bytes().to_vec()));
            } else if metadata.is_dir() {
                visit(root, &path, entries)?;
            } else if metadata.is_file() {
                entries.push((
                    relative,
                    false,
                    fs::read(&path).map_err(|error| error.to_string())?,
                ));
            } else {
                return Err(format!(
                    "unsupported cached dependency entry {}",
                    path.display()
                ));
            }
        }
        Ok(())
    }
    let mut entries = Vec::new();
    visit(root, root, &mut entries)?;
    entries.sort_by(|left, right| left.0.cmp(&right.0));
    let mut content = hash::Sha256::new();
    for (path, symlink, bytes) in entries {
        content.update(if symlink { b"link\0" } else { b"file\0" });
        content.update(path.as_bytes());
        content.update(&[0]);
        content.update(bytes.len().to_string().as_bytes());
        content.update(&[0]);
        content.update(&bytes);
        content.update(&[0]);
    }
    Ok(content.checksum())
}
