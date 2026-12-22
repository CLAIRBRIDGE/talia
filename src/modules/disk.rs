use super::*;

pub struct DiskProvider {
    root: PathBuf,
    display_root: PathBuf,
    entry: String,
    entry_display: String,
    inferred: bool,
    overlays: BTreeMap<PathBuf, String>,
    packages: BTreeMap<String, CachedPackage>,
    direct_dependencies: BTreeSet<String>,
    watched: std::cell::RefCell<BTreeMap<PathBuf, Option<(std::time::SystemTime, u64)>>>,
}

fn file_stamp(path: &Path) -> Option<(std::time::SystemTime, u64)> {
    let metadata = fs::metadata(path).ok()?;
    Some((metadata.modified().ok()?, metadata.len()))
}

impl DiskProvider {
    pub fn new(entry: &Path) -> std::result::Result<Self, String> {
        Self::with_options(entry, BTreeMap::new(), false)
    }

    pub fn new_fetching(entry: &Path) -> std::result::Result<Self, String> {
        Self::with_options(entry, BTreeMap::new(), true)
    }

    pub fn with_overlays(
        entry: &Path,
        overlays: BTreeMap<PathBuf, String>,
    ) -> std::result::Result<Self, String> {
        Self::with_options(entry, overlays, true)
    }

    fn with_options(
        entry: &Path,
        overlays: BTreeMap<PathBuf, String>,
        fetch_missing: bool,
    ) -> std::result::Result<Self, String> {
        if entry.extension().and_then(|value| value.to_str()) != Some("tal") {
            return Err(format!("expected .tal source: {}", entry.display()));
        }
        let entry_display = entry.to_string_lossy().into_owned();
        let entry_was_absolute = entry.is_absolute();
        let entry = absolute(entry)?;
        let directory = entry
            .parent()
            .ok_or_else(|| format!("source has no parent directory: {}", entry.display()))?;
        let mut watched = BTreeMap::new();
        for directory in ancestors(directory) {
            for name in ["talia.toml", "talia.lock"] {
                let path = directory.join(name);
                watched.insert(path.clone(), file_stamp(&path));
            }
        }
        let manifest = ancestors(directory)
            .map(|directory| directory.join("talia.toml"))
            .find(|candidate| candidate.is_file());
        let (root, inferred, packages, direct_dependencies) = match manifest {
            Some(path) => {
                let manifest = Manifest::read(&path)?;
                let root = path.parent().unwrap().to_path_buf();
                let direct_dependencies = manifest.dependencies.keys().cloned().collect();
                let packages = dependencies::locked_packages(&root, &manifest, fetch_missing)?;
                (root, false, packages, direct_dependencies)
            }
            None => (
                directory.to_path_buf(),
                true,
                BTreeMap::new(),
                BTreeSet::new(),
            ),
        };
        let relative = entry.strip_prefix(&root).map_err(|_| {
            format!(
                "entry source {} is outside project root {}",
                entry.display(),
                root.display()
            )
        })?;
        let entry_key = slash_path(relative)?;
        let display_root = if entry_was_absolute {
            root.clone()
        } else {
            let current = std::env::current_dir().map_err(|error| error.to_string())?;
            root.strip_prefix(&current).unwrap_or(&root).to_path_buf()
        };
        for package in packages.values() {
            for name in ["talia.toml", "talia.lock"] {
                let path = package.root.join(name);
                watched.insert(path.clone(), file_stamp(&path));
            }
        }
        Ok(Self {
            root,
            display_root,
            entry: entry_key,
            entry_display,
            inferred,
            overlays: overlays
                .into_iter()
                .map(|(path, text)| absolute(&path).map(|path| (path, text)))
                .collect::<std::result::Result<_, _>>()?,
            packages,
            direct_dependencies,
            watched: std::cell::RefCell::new(watched),
        })
    }

    #[cfg(feature = "native")]
    pub(crate) fn watch_stamps(&self) -> Vec<(PathBuf, Option<(std::time::SystemTime, u64)>)> {
        self.watched
            .borrow()
            .iter()
            .map(|(path, stamp)| (path.clone(), *stamp))
            .collect()
    }

    pub fn entry(&self) -> &str {
        &self.entry
    }

    pub fn root(&self) -> &Path {
        &self.root
    }
}

impl SourceProvider for DiskProvider {
    fn read(&self, path: &str) -> std::result::Result<Option<ProvidedSource>, String> {
        validate_disk_source_path(path)?;
        let requested = self.root.join(path);
        self.watched
            .borrow_mut()
            .entry(requested.clone())
            .or_insert_with(|| file_stamp(&requested));
        if case_exact(&self.root, Path::new(path))? {
            let text = if let Some(text) = self.overlays.get(&requested) {
                text.clone()
            } else {
                fs::read_to_string(&requested)
                    .map_err(|error| format!("{}: {error}", requested.display()))?
            };
            let canonical = fs::canonicalize(&requested).unwrap_or_else(|_| requested.clone());
            let canonical_root = fs::canonicalize(&self.root).unwrap_or_else(|_| self.root.clone());
            if !canonical.starts_with(&canonical_root) {
                return Err(format!(
                    "source {} resolves outside project root {}",
                    requested.display(),
                    self.root.display()
                ));
            }
            let display_name = if path == self.entry {
                self.entry_display.clone()
            } else {
                self.display_root.join(path).to_string_lossy().into_owned()
            };
            return Ok(Some(ProvidedSource {
                name: display_name,
                canonical: canonical.to_string_lossy().into_owned(),
                text,
                watch_path: Some(requested),
                builtin: false,
                package: None,
            }));
        }
        if let Some((name, relative)) = path.split_once('/')
            && let Some(package) = self.packages.get(name)
        {
            let requested = package.root.join(relative);
            self.watched
                .borrow_mut()
                .entry(requested.clone())
                .or_insert_with(|| file_stamp(&requested));
            if !case_exact(&package.root, Path::new(relative))? {
                return Ok(None);
            }
            let text = fs::read_to_string(&requested)
                .map_err(|error| format!("{}: {error}", requested.display()))?;
            let canonical = fs::canonicalize(&requested).unwrap_or_else(|_| requested.clone());
            let canonical_root =
                fs::canonicalize(&package.root).unwrap_or_else(|_| package.root.clone());
            if !canonical.starts_with(&canonical_root) {
                return Err(format!(
                    "dependency source {} resolves outside its cache root",
                    requested.display()
                ));
            }
            return Ok(Some(ProvidedSource {
                name: path.to_string(),
                canonical: canonical.to_string_lossy().into_owned(),
                text,
                watch_path: Some(requested),
                builtin: false,
                package: Some(name.to_string()),
            }));
        }
        if let Some((name, _)) = path.split_once('/')
            && !self.root.join(name).is_dir()
        {
            return Err(format!(
                "{name} is not a dependency; run talia add <git-url>"
            ));
        }
        Ok(None)
    }

    fn inferred_root(&self) -> bool {
        self.inferred
    }

    fn is_dependency(&self, name: &str) -> bool {
        self.packages.contains_key(name)
    }

    fn validate_dependency_import(
        &self,
        name: &str,
        from_package: Option<&str>,
    ) -> std::result::Result<(), String> {
        if let Some(package) = from_package {
            if package == name
                || self
                    .packages
                    .get(package)
                    .is_some_and(|dependency| dependency.manifest.dependencies.contains_key(name))
            {
                return Ok(());
            }
            return Err(format!("{name} is not a dependency of {package}"));
        }
        if self.direct_dependencies.contains(name) {
            return Ok(());
        }
        let dependency = &self.packages[name];
        let parent = self
            .packages
            .values()
            .find(|package| package.manifest.dependencies.contains_key(name))
            .map(|package| package.manifest.name.as_str())
            .unwrap_or("a transitive dependency");
        Err(format!(
            "{name} is a dependency of {parent}, not of this project; run talia add {}",
            dependency.locked.git
        ))
    }

    fn root_description(&self) -> String {
        if self.display_root.as_os_str().is_empty() {
            ".".into()
        } else {
            self.display_root.to_string_lossy().into_owned()
        }
    }
}

pub(super) fn validate_disk_source_path(path: &str) -> std::result::Result<(), String> {
    if path.is_empty() || Path::new(path).is_absolute() {
        return Err(format!("path must be root-relative: {path}"));
    }
    if Path::new(path)
        .components()
        .any(|component| !matches!(component, Component::Normal(_)))
    {
        return Err(format!("path cannot contain `.` or `..` segments: {path}"));
    }
    if Path::new(path).extension().and_then(|value| value.to_str()) != Some("tal") {
        return Err(format!("expected .tal source: {path}"));
    }
    Ok(())
}

pub(super) fn absolute(path: &Path) -> std::result::Result<PathBuf, String> {
    if path.is_absolute() {
        Ok(path.to_path_buf())
    } else {
        std::env::current_dir()
            .map(|directory| directory.join(path))
            .map_err(|error| error.to_string())
    }
}

pub(super) fn ancestors(path: &Path) -> impl Iterator<Item = &Path> {
    path.ancestors()
}

pub(super) fn slash_path(path: &Path) -> std::result::Result<String, String> {
    let mut parts = Vec::new();
    for component in path.components() {
        match component {
            Component::Normal(value) => parts.push(
                value
                    .to_str()
                    .ok_or_else(|| format!("path is not UTF-8: {}", path.display()))?,
            ),
            _ => return Err(format!("path is not root-relative: {}", path.display())),
        }
    }
    Ok(parts.join("/"))
}

pub(super) fn case_exact(root: &Path, relative: &Path) -> std::result::Result<bool, String> {
    let mut directory = root.to_path_buf();
    for component in relative.components() {
        let Component::Normal(segment) = component else {
            return Ok(false);
        };
        let entries = match fs::read_dir(&directory) {
            Ok(entries) => entries,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(false),
            Err(error) => return Err(format!("{}: {error}", directory.display())),
        };
        if !entries
            .filter_map(std::result::Result::ok)
            .any(|entry| entry.file_name() == segment)
        {
            return Ok(false);
        }
        directory.push(segment);
    }
    Ok(true)
}
