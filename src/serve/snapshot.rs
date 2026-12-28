use super::*;
use std::{collections::BTreeMap, sync::OnceLock};

type Error = (String, String, Option<crate::ast::Span>);
type Stamps = Vec<(PathBuf, Option<(SystemTime, u64)>)>;

pub(super) struct RevisionCache {
    files: Mutex<Vec<PathBuf>>,
    opened: std::sync::atomic::AtomicU64,
    current: Mutex<Option<Arc<Snapshot>>>,
    #[cfg(test)]
    loads: std::sync::atomic::AtomicUsize,
}

pub(super) struct Snapshot {
    pub(super) revision: u64,
    watched: Stamps,
    entry: Option<PathBuf>,
    project: Result<modules::Project, Error>,
    cacheable: bool,
    checked: OnceLock<Result<check::Checked, Error>>,
    resolved: OnceLock<crate::ast::Result<backend::core::Model>>,
    compilation: OnceLock<Result<backend::Compilation, Error>>,
    model_json: OnceLock<String>,
    #[cfg(test)]
    checks: std::sync::atomic::AtomicUsize,
    #[cfg(test)]
    resolutions: std::sync::atomic::AtomicUsize,
}

fn stamps(paths: impl IntoIterator<Item = PathBuf>) -> Stamps {
    paths
        .into_iter()
        .map(|path| {
            let stamp = fs::metadata(&path)
                .ok()
                .and_then(|metadata| Some((metadata.modified().ok()?, metadata.len())));
            (path, stamp)
        })
        .collect()
}

impl RevisionCache {
    pub(super) fn new(files: Vec<PathBuf>) -> Self {
        Self {
            files: Mutex::new(files),
            opened: Default::default(),
            current: Mutex::new(None),
            #[cfg(test)]
            loads: Default::default(),
        }
    }

    pub(super) fn open(&self, entry: PathBuf) {
        let mut current = self.current.lock().unwrap();
        *self.files.lock().unwrap() = vec![entry];
        if let Some(snapshot) = current.as_mut() {
            let stale = Snapshot::empty(snapshot.revision);
            *snapshot = Arc::new(stale);
        }
        self.opened.fetch_add(1, Ordering::AcqRel);
    }

    pub(super) fn opened(&self) -> u64 {
        self.opened.load(Ordering::Acquire)
    }

    pub(super) fn has_entry(&self) -> bool {
        !self.files.lock().unwrap().is_empty()
    }

    pub(super) fn snapshot(&self) -> Arc<Snapshot> {
        let mut current = self.current.lock().unwrap();
        let files = self.files.lock().unwrap().clone();
        if let Some(snapshot) = current.as_ref()
            && snapshot.cacheable
            && stamps(snapshot.watched.iter().map(|(path, _)| path.clone())) == snapshot.watched
        {
            return snapshot.clone();
        }
        #[cfg(test)]
        self.loads.fetch_add(1, Ordering::Relaxed);
        let mut watched: BTreeMap<_, _> = stamps(files.iter().cloned()).into_iter().collect();
        let mut cacheable = false;
        let project = files
            .first()
            .ok_or_else(|| {
                (
                    "read".into(),
                    "no model is open: the agent opens one with the open tool".into(),
                    None,
                )
            })
            .and_then(|entry| {
                let provider = modules::DiskProvider::new(entry)
                    .map_err(|error| ("read".into(), error, None))?;
                let project = modules::load(&provider, provider.entry())
                    .map_err(|error| ("resolve".into(), error.message, Some(error.span)));
                watched.extend(provider.watch_stamps());
                cacheable = true;
                project
            });
        let watched: Stamps = watched.into_iter().collect();
        let revision = current.as_ref().map_or(0, |previous| {
            previous.revision
                + u64::from(
                    previous.watched != watched
                        || previous.project.as_ref().err() != project.as_ref().err(),
                )
        });
        let snapshot = Arc::new(Snapshot {
            revision,
            watched,
            entry: files.first().cloned(),
            project,
            cacheable,
            checked: OnceLock::new(),
            resolved: OnceLock::new(),
            compilation: OnceLock::new(),
            model_json: OnceLock::new(),
            #[cfg(test)]
            checks: Default::default(),
            #[cfg(test)]
            resolutions: Default::default(),
        });
        *current = Some(snapshot.clone());
        snapshot
    }
}

impl Snapshot {
    fn empty(revision: u64) -> Self {
        Self {
            revision,
            watched: Vec::new(),
            entry: None,
            project: Err(("open".into(), "another model was opened".into(), None)),
            cacheable: false,
            checked: OnceLock::new(),
            resolved: OnceLock::new(),
            compilation: OnceLock::new(),
            model_json: OnceLock::new(),
            #[cfg(test)]
            checks: Default::default(),
            #[cfg(test)]
            resolutions: Default::default(),
        }
    }

    pub(super) fn checked(&self) -> Result<&check::Checked, Error> {
        self.checked
            .get_or_init(|| {
                let project = self.project.as_ref().map_err(Clone::clone)?;
                #[cfg(test)]
                self.checks.fetch_add(1, Ordering::Relaxed);
                check::check_with_names(project.declarations.clone(), project.names.clone())
                    .map_err(|error| ("check".into(), error.message, Some(error.span)))
            })
            .as_ref()
            .map_err(Clone::clone)
    }

    fn resolved(&self, checked: &check::Checked) -> &crate::ast::Result<backend::core::Model> {
        self.resolved.get_or_init(|| {
            #[cfg(test)]
            self.resolutions.fetch_add(1, Ordering::Relaxed);
            backend::resolve::resolve(checked)
        })
    }

    pub(super) fn compiled(&self) -> Result<(&check::Checked, &backend::Compilation), Error> {
        let checked = self.checked()?;
        let compilation = self
            .compilation
            .get_or_init(|| {
                let resolved = self.resolved(checked).as_ref().map_err(|error| {
                    (
                        "compile".into(),
                        checked.names.translate_text(&error.message),
                        Some(error.span.clone()),
                    )
                })?;
                backend::compile_resolved(checked, "Model", resolved.clone())
                    .map_err(|error| ("compile".into(), error.message, Some(error.span)))
            })
            .as_ref()
            .map_err(Clone::clone)?;
        Ok((checked, compilation))
    }

    pub(super) fn files(&self) -> Vec<(&str, &str)> {
        self.project.as_ref().map_or(Vec::new(), |project| {
            project
                .sources
                .iter()
                .filter(|source| !source.builtin)
                .map(|source| (source.name.as_str(), source.text.as_str()))
                .collect()
        })
    }

    pub(super) fn model_json(&self) -> String {
        self.model_json
            .get_or_init(|| {
                let names = match &self.project {
                    Ok(project) => project
                        .sources
                        .iter()
                        .map(|source| source.name.clone())
                        .collect::<Vec<_>>(),
                    Err((stage, message, span)) => {
                        let names = if stage == "resolve" {
                            self.entry
                                .iter()
                                .map(|path| path.to_string_lossy().into_owned())
                                .collect()
                        } else {
                            Vec::new()
                        };
                        return model::model_error_json(&names, stage, message, span.as_ref());
                    }
                };
                let checked = match self.checked() {
                    Ok(checked) => checked,
                    Err((stage, message, span)) => {
                        return model::model_error_json(&names, &stage, &message, span.as_ref());
                    }
                };
                let project = self.project.as_ref().unwrap();
                let texts = project
                    .sources
                    .iter()
                    .map(|source| (source.name.as_str(), source.text.as_str()))
                    .collect::<Vec<_>>();
                model::model_json_checked(
                    names,
                    &texts,
                    &project.declarations,
                    checked,
                    self.resolved(checked).as_ref().ok(),
                )
            })
            .clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn audit12_serve_revision_shares_frontend_and_recovers_dependencies() {
        let directory = std::env::temp_dir().join(format!("talia-audit12-{}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        for i in 0..12 {
            let source = if i == 11 {
                "pub const value = 0\n".into()
            } else {
                format!("use lib{}\npub const value = lib{}.value\n", i + 1, i + 1)
            };
            fs::write(directory.join(format!("lib{i}.tal")), source).unwrap();
        }
        let entry = directory.join("main.tal");
        fs::write(&entry, "use lib0\nstate x: Int\ninit { x = lib0.value }\nstep { next {} }\ninvariant safe { x == x }\nspec main {}\n").unwrap();
        let cache = RevisionCache::new(vec![entry.clone()]);
        let first = cache.snapshot();
        let rendered = first.model_json();
        assert!(!rendered.contains("\"model\":null"), "{rendered}");
        for _ in 0..24 {
            assert!(Arc::ptr_eq(&first, &cache.snapshot()));
            assert_eq!(model_json_from_files(&cache), rendered);
            assert!(first.compiled().is_ok());
        }
        let session = Mutex::new(None);
        assert_eq!(
            step_start_json(&cache, "{\"scenario\":\"main\"}", &session).0,
            200
        );
        assert_eq!(
            step_successors_json(&cache, "{\"state\":\"0\"}", &session).0,
            200
        );
        assert_eq!(
            check_json_from_files(&cache, "{\"scenario\":[\"missing\"]}", Engine::Native).0,
            422
        );
        assert!(events::preview_json_from_files(&cache, &AtomicBool::new(true)).is_none());
        assert_eq!(cache.loads.load(Ordering::Relaxed), 1);
        assert_eq!(first.checks.load(Ordering::Relaxed), 1);
        assert_eq!(first.resolutions.load(Ordering::Relaxed), 1);
        let (checked, cached) = first.compiled().unwrap();
        let ordinary = backend::compile(checked, "Model").unwrap();
        assert_eq!(cached.artifacts.source, ordinary.artifacts.source);
        assert_eq!(cached.artifacts.modules, ordinary.artifacts.modules);
        assert_eq!(
            cached
                .artifacts
                .jobs
                .iter()
                .map(|job| &job.config)
                .collect::<Vec<_>>(),
            ordinary
                .artifacts
                .jobs
                .iter()
                .map(|job| &job.config)
                .collect::<Vec<_>>()
        );
        fs::write(directory.join("lib11.tal"), "pub const value = 123\n").unwrap();
        let changed = cache.snapshot();
        assert!(changed.revision > first.revision);
        for _ in 0..24 {
            assert!(Arc::ptr_eq(&changed, &cache.snapshot()));
            assert!(!changed.model_json().contains("\"model\":null"));
            assert!(changed.compiled().is_ok());
        }
        assert_eq!(changed.checks.load(Ordering::Relaxed), 1);
        assert_eq!(changed.resolutions.load(Ordering::Relaxed), 1);
        assert_eq!(cache.loads.load(Ordering::Relaxed), 2);
        assert_eq!(
            step_successors_json(&cache, "{\"state\":\"0\"}", &session).0,
            409
        );
        fs::write(
            directory.join("lib11.tal"),
            "use missing\npub const value = missing.value\n",
        )
        .unwrap();
        let broken = cache.snapshot();
        assert!(broken.project.is_err());
        let failed_loads = cache.loads.load(Ordering::Relaxed);
        for _ in 0..24 {
            assert!(Arc::ptr_eq(&broken, &cache.snapshot()));
        }
        assert_eq!(cache.loads.load(Ordering::Relaxed), failed_loads);
        assert!(
            broken
                .model_json()
                .contains(&entry.to_string_lossy().to_string())
        );
        fs::write(directory.join("missing.tal"), "pub const value = 7\n").unwrap();
        let recovered = cache.snapshot();
        assert!(recovered.revision > broken.revision);
        assert!(recovered.compiled().is_ok());
        fs::remove_file(directory.join("missing.tal")).unwrap();
        assert!(cache.snapshot().project.is_err());
        fs::write(directory.join("missing.tal"), "pub const value = 8\n").unwrap();
        assert!(cache.snapshot().compiled().is_ok());
        let provider = modules::DiskProvider::new(&entry).unwrap();
        modules::load(&provider, provider.entry()).unwrap();
        fs::write(directory.join("missing.tal"), "pub const value = 999\n").unwrap();
        let read_stamps = provider.watch_stamps();
        assert_ne!(
            read_stamps,
            stamps(read_stamps.iter().map(|(path, _)| path.clone()))
        );
        fs::remove_dir_all(directory).unwrap();
    }
}
