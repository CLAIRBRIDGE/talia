use super::*;

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct LockedPackage {
    pub name: String,
    pub git: String,
    pub version: String,
    pub commit: String,
    pub content_hash: String,
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct LockFile {
    pub version: u32,
    pub packages: Vec<LockedPackage>,
}

#[derive(Clone, Debug)]
pub struct CachedPackage {
    pub root: PathBuf,
    pub manifest: Manifest,
    pub locked: LockedPackage,
}

pub fn cache_dir() -> Result<PathBuf, String> {
    if let Some(path) = env::var_os("XDG_CACHE_HOME").filter(|path| !path.is_empty()) {
        return Ok(PathBuf::from(path).join("talia"));
    }
    env::var_os("HOME")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from)
        .map(|path| path.join(".cache/talia"))
        .ok_or_else(|| "cannot locate the Talia cache: set XDG_CACHE_HOME or HOME".into())
}

pub fn locked_packages(
    root: &Path,
    manifest: &Manifest,
    fetch_missing: bool,
) -> Result<BTreeMap<String, CachedPackage>, String> {
    if manifest.dependencies.is_empty() && !root.join(LOCK_FILE).is_file() {
        return Ok(BTreeMap::new());
    }
    let lock_path = root.join(LOCK_FILE);
    let text = fs::read_to_string(&lock_path).map_err(|error| {
        if error.kind() == std::io::ErrorKind::NotFound {
            "dependency lock is missing; run talia add or talia tidy".to_string()
        } else {
            format!("{}: {error}", lock_path.display())
        }
    })?;
    let lock: LockFile = serde_json::from_str(&text)
        .map_err(|error| format!("{}: invalid lock file: {error}", lock_path.display()))?;
    if lock.version != 1 {
        return Err(format!(
            "{}: unsupported lock version {}",
            lock_path.display(),
            lock.version
        ));
    }
    let by_name = lock
        .packages
        .iter()
        .map(|package| (package.name.as_str(), package))
        .collect::<BTreeMap<_, _>>();
    for (name, dependency) in &manifest.dependencies {
        let Some(package) = by_name.get(name.as_str()) else {
            return Err(format!(
                "dependency {name} has no lock entry; run talia add or talia tidy"
            ));
        };
        if package.git != dependency.git || !locked_satisfies(&package.version, &dependency.version)
        {
            return Err(format!(
                "{LOCK_FILE} is out of date for dependency {name}; run `talia tidy`"
            ));
        }
    }
    let cache = cache_dir()?.join("packages");
    let mut packages = BTreeMap::new();
    for package in lock.packages {
        if root.join(&package.name).is_dir() {
            return Err(format!(
                "dependency {} clashes with top-level project directory {}",
                package.name,
                root.join(&package.name).display()
            ));
        }
        let directory = cache.join(&package.content_hash);
        let cached_hash = directory
            .is_dir()
            .then(|| hash_directory(&directory))
            .transpose()?;
        if let Some(actual) = cached_hash
            && actual != package.content_hash
        {
            return Err(format!(
                "cached dependency {} at {} has content hash {actual}, expected {}",
                package.name, package.commit, package.content_hash
            ));
        }
        if !directory.is_dir() {
            if !fetch_missing {
                return Err(format!(
                    "dependency {} at commit {} is missing from the cache",
                    package.name, package.commit
                ));
            }
            #[cfg(not(feature = "native"))]
            return Err(format!(
                "dependency {} at commit {} is missing from the cache",
                package.name, package.commit
            ));
            #[cfg(feature = "native")]
            {
                let fetched_hash = fetch_locked_package(&package)?;
                if fetched_hash != package.content_hash {
                    return Err(format!(
                        "dependency {} at {} has content hash {fetched_hash}, expected {}",
                        package.name, package.commit, package.content_hash
                    ));
                }
            }
        }
        let package_manifest = Manifest::read(&directory.join("talia.toml"))?;
        if package_manifest.name != package.name {
            return Err(format!(
                "locked dependency {} declares project name {}",
                package.name, package_manifest.name
            ));
        }
        packages.insert(
            package.name.clone(),
            CachedPackage {
                root: directory,
                manifest: package_manifest,
                locked: package,
            },
        );
    }
    Ok(packages)
}
