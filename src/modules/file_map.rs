use super::*;

pub struct FileMapProvider {
    files: BTreeMap<String, String>,
    packages: BTreeSet<String>,
    manifests: BTreeMap<String, Manifest>,
    direct_dependencies: BTreeSet<String>,
    span_suffix: Option<String>,
}

impl FileMapProvider {
    pub fn new(files: BTreeMap<String, String>) -> std::result::Result<Self, String> {
        let mut normalized = BTreeMap::new();
        for (path, text) in files {
            let path = normalize_map_path(&path)?;
            if normalized.insert(path.clone(), text).is_some() {
                return Err(format!("duplicate file map path {path}"));
            }
        }
        let direct_dependencies = normalized
            .get("talia.toml")
            .map(|manifest| Manifest::parse("talia.toml", manifest))
            .transpose()?
            .map(|manifest| manifest.dependencies.into_keys().collect())
            .unwrap_or_default();
        let mut packages = BTreeSet::new();
        let mut manifests = BTreeMap::new();
        for (path, text) in &normalized {
            let Some(rest) = path.strip_prefix("@deps/") else {
                continue;
            };
            let Some((name, relative)) = rest.split_once('/') else {
                return Err(format!(
                    "dependency file-map key needs a package and path: {path}"
                ));
            };
            if relative == "talia.toml" {
                let manifest = Manifest::parse(path, text)?;
                if manifest.name != name {
                    return Err(format!(
                        "file-map dependency {name} declares project name {}",
                        manifest.name
                    ));
                }
                packages.insert(name.to_string());
                manifests.insert(name.to_string(), manifest);
            }
        }
        for name in &packages {
            let prefix = format!("{name}/");
            if normalized
                .range(prefix.clone()..)
                .next()
                .is_some_and(|(path, _)| path.starts_with(&prefix))
            {
                return Err(format!(
                    "dependency {name} clashes with top-level project directory {name}"
                ));
            }
        }
        Ok(Self {
            files: normalized,
            packages,
            manifests,
            direct_dependencies,
            span_suffix: None,
        })
    }

    pub(super) fn with_span_suffix(mut self, suffix: String) -> Self {
        self.span_suffix = Some(suffix);
        self
    }

    fn source_name(&self, path: &str) -> String {
        self.span_suffix
            .as_ref()
            .map_or_else(|| path.to_string(), |suffix| format!("{path}[{suffix}]"))
    }
}

impl SourceProvider for FileMapProvider {
    fn read(&self, path: &str) -> std::result::Result<Option<ProvidedSource>, String> {
        validate_source_path(path)?;
        if let Some(text) = self.files.get(path) {
            return Ok(Some(ProvidedSource {
                name: self.source_name(path),
                canonical: path.to_string(),
                text: text.clone(),
                watch_path: None,
                builtin: false,
                package: None,
            }));
        }
        if let Some((name, relative)) = path.split_once('/')
            && self.packages.contains(name)
        {
            let key = format!("@deps/{name}/{relative}");
            return Ok(self.files.get(&key).map(|text| ProvidedSource {
                name: self.source_name(path),
                canonical: key,
                text: text.clone(),
                watch_path: None,
                builtin: false,
                package: Some(name.to_string()),
            }));
        }
        if let Some((name, _)) = path.split_once('/')
            && !self
                .files
                .range(format!("{name}/")..)
                .next()
                .is_some_and(|(key, _)| key.starts_with(&format!("{name}/")))
        {
            return Err(format!(
                "{name} is not a dependency; run talia add <git-url>"
            ));
        }
        Ok(None)
    }

    fn inferred_root(&self) -> bool {
        !self.files.contains_key("talia.toml")
    }

    fn is_dependency(&self, name: &str) -> bool {
        self.packages.contains(name)
    }

    fn validate_dependency_import(
        &self,
        name: &str,
        from_package: Option<&str>,
    ) -> std::result::Result<(), String> {
        if let Some(package) = from_package {
            if package == name
                || self
                    .manifests
                    .get(package)
                    .is_some_and(|manifest| manifest.dependencies.contains_key(name))
            {
                return Ok(());
            }
            return Err(format!("{name} is not a dependency of {package}"));
        }
        if self.direct_dependencies.contains(name) {
            return Ok(());
        }
        let (parent, dependency) = self
            .manifests
            .values()
            .find_map(|manifest| {
                manifest
                    .dependencies
                    .get(name)
                    .map(|dependency| (manifest.name.as_str(), dependency))
            })
            .ok_or_else(|| format!("{name} is not a dependency of this project"))?;
        Err(format!(
            "{name} is a dependency of {parent}, not of this project; run talia add {}",
            dependency.git
        ))
    }

    fn root_description(&self) -> String {
        ".".into()
    }
}

pub(super) fn normalize_map_path(path: &str) -> std::result::Result<String, String> {
    if path.is_empty() || path.starts_with('/') || path.contains('\\') {
        return Err(format!("path must be root-relative and use `/`: {path}"));
    }
    if path
        .split('/')
        .any(|part| part.is_empty() || part == "." || part == "..")
    {
        return Err(format!(
            "path cannot contain empty, `.` or `..` segments: {path}"
        ));
    }
    Ok(path.to_string())
}

pub(super) fn validate_source_path(path: &str) -> std::result::Result<(), String> {
    normalize_map_path(path).map(|_| ())?;
    if !path.ends_with(".tal") {
        return Err(format!("expected .tal source: {path}"));
    }
    Ok(())
}
