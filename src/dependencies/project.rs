#[cfg(feature = "native")]
use super::*;

#[cfg(feature = "native")]
pub fn add(project_root: &Path, request: &str) -> Result<String, String> {
    let manifest_path = project_root.join("talia.toml");
    let mut manifest = Manifest::read(&manifest_path)?;
    let (git, requested) = split_request(request)?;
    let repository = fetch_repository(&git)?;
    let version = match requested {
        Some(version) => version,
        None => highest_semver_tag(&repository)?,
    };
    let commit = resolve_commit(&repository, &version)?;
    let dependency_manifest = manifest_at(&repository, &commit)?;
    if !package_name(&dependency_manifest.name) {
        return Err(format!(
            "dependency project name {} is not an identifier",
            dependency_manifest.name
        ));
    }
    if project_root.join(&dependency_manifest.name).is_dir() {
        return Err(format!(
            "dependency {} clashes with top-level project directory {}",
            dependency_manifest.name,
            project_root.join(&dependency_manifest.name).display()
        ));
    }
    let stored_version = if commit_version(&version) {
        commit.clone()
    } else {
        version
    };
    manifest.dependencies.insert(
        dependency_manifest.name.clone(),
        Dependency {
            git,
            version: stored_version,
        },
    );
    let lock = resolve(&manifest)?;
    write_project_files(project_root, &manifest, &lock)?;
    Ok(dependency_manifest.name)
}

#[cfg(feature = "native")]
pub fn tidy(project_root: &Path) -> Result<(), String> {
    let manifest_path = project_root.join("talia.toml");
    let mut manifest = Manifest::read(&manifest_path)?;
    let used = project_dependency_uses(project_root, &manifest)?;
    manifest
        .dependencies
        .retain(|name, _| used.contains(name.as_str()));
    let lock = resolve(&manifest)?;
    write_project_files(project_root, &manifest, &lock)
}

#[cfg(feature = "native")]
pub fn find_project_root(start: &Path) -> Result<PathBuf, String> {
    let start = if start.is_absolute() {
        start.to_path_buf()
    } else {
        env::current_dir()
            .map_err(|error| error.to_string())?
            .join(start)
    };
    start
        .ancestors()
        .find(|directory| directory.join("talia.toml").is_file())
        .map(Path::to_path_buf)
        .ok_or_else(|| format!("no talia.toml found at or above {}", start.display()))
}

#[cfg(feature = "native")]
fn split_request(request: &str) -> Result<(String, Option<String>), String> {
    if let Some((git, version)) = request.rsplit_once('@')
        && !git.is_empty()
        && !version.contains(['/', ':'])
    {
        if Semver::parse(version).is_none() && !commit_version(version) {
            return Err(format!(
                "dependency version {version} is not a semver tag or commit hash"
            ));
        }
        return Ok((git.to_string(), Some(version.to_string())));
    }
    Ok((request.to_string(), None))
}

#[cfg(feature = "native")]
fn write_project_files(root: &Path, manifest: &Manifest, lock: &LockFile) -> Result<(), String> {
    let manifest_path = root.join("talia.toml");
    edit_manifest(&manifest_path, manifest)?;
    let lock_path = root.join(LOCK_FILE);
    let mut text = serde_json::to_string_pretty(lock).map_err(|error| error.to_string())?;
    text.push('\n');
    fs::write(&lock_path, text)
        .map_err(|error| format!("cannot write {}: {error}", lock_path.display()))
}

#[cfg(feature = "native")]
fn edit_manifest(path: &Path, manifest: &Manifest) -> Result<(), String> {
    let original =
        fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
    Manifest::parse(&path.to_string_lossy(), &original)?;
    let mut document = original
        .parse::<Document>()
        .map_err(|error| format!("{}: {error}", path.display()))?;
    if document.get("dependencies").is_none() && !manifest.dependencies.is_empty() {
        document
            .as_table_mut()
            .insert("dependencies", Item::Table(Table::new()));
    }
    if let Some(item) = document.get_mut("dependencies") {
        let dependencies = item
            .as_table_mut()
            .ok_or_else(|| format!("{}: dependencies must be a table", path.display()))?;
        let existing = dependencies
            .iter()
            .map(|(name, _)| name.to_string())
            .collect::<Vec<_>>();
        for name in existing {
            if !manifest.dependencies.contains_key(&name) {
                dependencies.remove(&name);
            }
        }
        for (name, dependency) in &manifest.dependencies {
            if let Some(inline) = dependencies
                .get_mut(name)
                .and_then(Item::as_value_mut)
                .and_then(Value::as_inline_table_mut)
            {
                set_inline_string(inline, "git", &dependency.git);
                set_inline_string(inline, "version", &dependency.version);
            } else {
                let mut inline = InlineTable::new();
                inline.insert("git", Value::from(dependency.git.clone()));
                inline.insert("version", Value::from(dependency.version.clone()));
                inline.fmt();
                dependencies.insert(name, Item::Value(Value::InlineTable(inline)));
            }
        }
    }
    let edited = document.to_string();
    if edited != original {
        fs::write(path, edited)
            .map_err(|error| format!("cannot write {}: {error}", path.display()))?;
    }
    Ok(())
}

#[cfg(feature = "native")]
fn set_inline_string(table: &mut InlineTable, key: &str, value: &str) {
    if let Some(existing) = table.get_mut(key) {
        if existing.as_str() == Some(value) {
            return;
        }
        let decor = existing.decor().clone();
        let literal = match existing {
            Value::String(formatted)
                if formatted.display_repr().starts_with('\'') && !value.contains('\'') =>
            {
                format!("'{value}'")
            }
            _ => serde_json::to_string(value).expect("strings are serializable"),
        };
        let mut replacement = literal.parse::<Value>().expect("quoted string is TOML");
        *replacement.decor_mut() = decor;
        *existing = replacement;
    } else {
        table.insert(key, Value::from(value.to_string()));
    }
}

#[cfg(feature = "native")]
fn project_dependency_uses(root: &Path, manifest: &Manifest) -> Result<BTreeSet<String>, String> {
    fn sources(root: &Path, directory: &Path, files: &mut Vec<PathBuf>) -> Result<(), String> {
        for entry in fs::read_dir(directory).map_err(|error| error.to_string())? {
            let entry = entry.map_err(|error| error.to_string())?;
            let path = entry.path();
            if path.is_dir() {
                if path
                    .file_name()
                    .and_then(|name| name.to_str())
                    .is_some_and(|name| matches!(name, ".git" | ".talia" | "target"))
                {
                    continue;
                }
                sources(root, &path, files)?;
            } else if path.extension().and_then(|value| value.to_str()) == Some("tal") {
                files.push(path);
            }
        }
        let _ = root;
        Ok(())
    }
    let mut files = Vec::new();
    sources(root, root, &mut files)?;
    let mut used = BTreeSet::new();
    for file in files {
        let text =
            fs::read_to_string(&file).map_err(|error| format!("{}: {error}", file.display()))?;
        for raw in text.lines() {
            let line = strip_comment(raw).trim_start();
            let Some(rest) = line.strip_prefix("use ") else {
                continue;
            };
            let path = rest.split_whitespace().next().unwrap_or("");
            if path.starts_with("talia:") {
                continue;
            }
            let Some((name, _)) = path.split_once('/') else {
                continue;
            };
            if manifest.dependencies.contains_key(name) {
                used.insert(name.to_string());
            } else if !root.join(name).is_dir() {
                return Err(format!(
                    "{name} is not a dependency; run talia add <git-url>"
                ));
            }
        }
    }
    Ok(used)
}
