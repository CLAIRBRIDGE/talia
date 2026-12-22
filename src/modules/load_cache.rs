use super::*;
use std::{cell::RefCell, rc::Rc};

type TemplateKey = (String, Vec<(String, usize)>);

pub(super) struct Corpus {
    provider: FileMapProvider,
    marker: String,
    modules: BTreeMap<String, (usize, Vec<String>)>,
    dependencies: RefCell<BTreeMap<String, Vec<(String, usize)>>>,
}

#[derive(Default)]
pub(crate) struct LoadCache {
    parsed: RefCell<BTreeMap<String, (String, Result<parser::Module>)>>,
    templates: RefCell<BTreeMap<TemplateKey, (String, Result<Rc<TemplateProject>>)>>,
    source_ids: RefCell<BTreeMap<String, usize>>,
    next_source_id: std::cell::Cell<usize>,
    #[cfg(test)]
    eager: std::cell::Cell<bool>,
}

fn marker<'a>(values: impl Iterator<Item = &'a str>) -> String {
    let values = values.collect::<Vec<_>>();
    let mut marker = "$talia_cache_source$".to_string();
    while values.iter().any(|value| value.contains(&marker)) {
        marker.push('$');
    }
    marker
}

impl LoadCache {
    pub(super) fn defer_instances(&self) -> bool {
        #[cfg(test)]
        {
            !self.eager.get()
        }
        #[cfg(not(test))]
        {
            true
        }
    }

    #[cfg(any(feature = "native", test))]
    pub(crate) fn retain_sources(&self, project: &Project) {
        let texts = project
            .sources
            .iter()
            .map(|source| source.text.as_str())
            .collect::<BTreeSet<_>>();
        self.parsed
            .borrow_mut()
            .retain(|text, _| texts.contains(text.as_str()));
        let retained_ids = self
            .source_ids
            .borrow()
            .iter()
            .filter(|(text, _)| texts.contains(text.as_str()))
            .map(|(_, id)| *id)
            .collect::<BTreeSet<_>>();
        self.templates
            .borrow_mut()
            .retain(|(_, files), _| files.iter().all(|(_, id)| retained_ids.contains(id)));
        self.source_ids
            .borrow_mut()
            .retain(|text, _| texts.contains(text.as_str()));
    }

    pub(super) fn corpus(
        &self,
        modules: &BTreeMap<String, ModuleData>,
        span: &Span,
    ) -> Result<Rc<Corpus>> {
        let files = modules
            .iter()
            .filter(|(_, module)| !module.source.builtin)
            .map(|(key, module)| (key.clone(), module.source.text.clone()))
            .collect::<BTreeMap<_, _>>();
        let marker = marker(
            files
                .iter()
                .flat_map(|(path, text)| [path.as_str(), text.as_str()]),
        );
        let provider = FileMapProvider::new(files)
            .map_err(|message| span.error(message))?
            .with_span_suffix(marker.clone());
        let mut source_ids = self.source_ids.borrow_mut();
        let identities = modules
            .iter()
            .map(|(key, module)| {
                let id = *source_ids
                    .entry(module.source.text.clone())
                    .or_insert_with(|| {
                        let id = self.next_source_id.get();
                        self.next_source_id.set(id + 1);
                        id
                    });
                let imports = module
                    .parsed
                    .uses
                    .iter()
                    .map(|usage| import_target(&usage.path, None, &provider))
                    .collect();
                (key.clone(), (id, imports))
            })
            .collect();
        Ok(Rc::new(Corpus {
            provider,
            marker,
            modules: identities,
            dependencies: RefCell::new(BTreeMap::new()),
        }))
    }

    pub(super) fn parse(&self, name: &str, text: &str) -> Result<parser::Module> {
        let mut span = crate::observe::span("parse");
        if let Some(span) = &mut span {
            span.count("files", 1);
            span.count("source_bytes", text.len() as u64);
        }
        let cached = self.parsed.borrow().get(text).cloned();
        let (marker, mut parsed) = cached.unwrap_or_else(|| {
            let marker = marker(std::iter::once(text));
            let parsed = parser::parse_module(&marker, text);
            self.parsed
                .borrow_mut()
                .insert(text.to_string(), (marker.clone(), parsed.clone()));
            (marker, parsed)
        });
        match &mut parsed {
            Ok(module) => source_spans::module(module, &mut |span| {
                span.file = span.file.replace(&marker, name);
            }),
            Err(error) => rebase_error(error, &marker, name),
        }
        parsed
    }

    pub(super) fn template(
        self: &Rc<Self>,
        corpus: &Rc<Corpus>,
        target: &str,
        suffix: &str,
        _span: &Span,
        full: bool,
        bodies: bool,
    ) -> Result<TemplateProject> {
        let dependencies = corpus.dependencies.borrow().get(target).cloned();
        let dependencies = dependencies.unwrap_or_else(|| {
            let mut visited = BTreeSet::new();
            let mut pending = vec![target.to_string()];
            while let Some(key) = pending.pop() {
                if visited.insert(key.clone())
                    && let Some((_, imports)) = corpus.modules.get(&key)
                {
                    pending.extend(imports.iter().cloned());
                }
            }
            let result = visited
                .into_iter()
                .filter_map(|key| corpus.modules.get(&key).map(|(id, _)| (key, *id)))
                .collect::<Vec<_>>();
            corpus
                .dependencies
                .borrow_mut()
                .insert(target.to_string(), result.clone());
            result
        });
        let key = (target.to_string(), dependencies);
        let cached = self.templates.borrow().get(&key).cloned();
        let (marker, project) = if let Some(cached) = cached {
            cached
        } else {
            let marker = corpus.marker.clone();
            let project =
                loader::load_template(&corpus.provider, target, self.clone(), Some(corpus.clone()))
                    .map(|mut template| {
                        for source in &mut template.project.sources {
                            source.text = String::new();
                        }
                        Rc::new(template)
                    });
            self.templates
                .borrow_mut()
                .insert(key, (marker.clone(), project.clone()));
            (marker, project)
        };
        match project {
            Ok(project) => {
                project.relocated(&marker, suffix, full || !self.defer_instances(), bodies)
            }
            Err(mut error) => {
                rebase_error(&mut error, &marker, suffix);
                Err(error)
            }
        }
    }
}

fn rebase_error(error: &mut Diagnostic, marker: &str, name: &str) {
    error.span.file = error.span.file.replace(marker, name);
    error.message = error.message.replace(marker, name);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn instance_templates_composed_maps_match_eager_rewrites() {
        for root in [
            "tests/fixtures/modules",
            "tests/fixtures/instances",
            "tests/fixtures/refinement",
        ] {
            fn visit(root: &Path, directories: &mut Vec<PathBuf>) {
                directories.push(root.to_path_buf());
                for entry in fs::read_dir(root).unwrap() {
                    let entry = entry.unwrap();
                    if entry.file_type().unwrap().is_dir() {
                        visit(&entry.path(), directories);
                    }
                }
            }
            let mut directories = Vec::new();
            visit(Path::new(root), &mut directories);
            for directory in directories {
                let files = fs::read_dir(&directory)
                    .unwrap()
                    .map(|entry| entry.unwrap().path())
                    .filter(|path| path.extension().is_some_and(|ext| ext == "tal"))
                    .map(|path| {
                        (
                            path.file_name().unwrap().to_string_lossy().into_owned(),
                            fs::read_to_string(&path).unwrap(),
                        )
                    })
                    .collect::<BTreeMap<_, _>>();
                let entries = files.keys().cloned().collect::<Vec<_>>();
                let provider = FileMapProvider::new(files).unwrap();
                for entry in entries {
                    let eager = Rc::new(LoadCache::default());
                    eager.eager.set(true);
                    let actual_project = loader::load(&provider, &entry);
                    let expected_project = loader::load_cached(&provider, &entry, eager);
                    if let (Ok(actual), Ok(expected)) = (&actual_project, &expected_project) {
                        assert_eq!(
                            actual.names,
                            expected.names,
                            "{} / {entry}",
                            directory.display()
                        );
                    }
                    let actual = format!("{actual_project:?}");
                    let expected = format!("{expected_project:?}");
                    let first = actual
                        .bytes()
                        .zip(expected.bytes())
                        .position(|(a, b)| a != b)
                        .unwrap_or(actual.len().min(expected.len()));
                    assert!(
                        actual == expected,
                        "{} / {entry}: difference at byte {first}: actual {:?}, expected {:?}",
                        directory.display(),
                        actual.get(first.saturating_sub(80)..(first + 180).min(actual.len())),
                        expected.get(first.saturating_sub(80)..(first + 180).min(expected.len()))
                    );
                }
            }
        }
    }

    #[test]
    fn instance_templates_reuse_reachable_sources_and_invalidate_transitive_edits() {
        let mut files = BTreeMap::from([
            ("common.tal".into(), "pub const seed = 1\n".into()),
            (
                "cell.tal".into(),
                "use common { seed }\npub state value: Int\ninit { value = seed }\n".into(),
            ),
            ("unrelated.tal".into(), "pub const unused = 0\n".into()),
            (
                "main.tal".into(),
                "use cell\nuse unrelated\ninst c = cell()\nstep { next {} }\nspec main {}\n".into(),
            ),
        ]);
        let cache = Rc::new(LoadCache::default());
        let provider = FileMapProvider::new(files.clone()).unwrap();
        loader::load_cached(&provider, "main.tal", cache.clone()).unwrap();
        assert_eq!(cache.templates.borrow().len(), 1);
        let first = Rc::as_ptr(
            cache
                .templates
                .borrow()
                .values()
                .next()
                .unwrap()
                .1
                .as_ref()
                .unwrap(),
        );
        files.insert(
            "unrelated.tal".into(),
            "pub const unused = \"$talia_cache_source$\"\n".into(),
        );
        let provider = FileMapProvider::new(files.clone()).unwrap();
        let project = loader::load_cached(&provider, "main.tal", cache.clone()).unwrap();
        assert_eq!(
            cache.templates.borrow().len(),
            1,
            "unrelated edits must reuse the template"
        );
        assert_eq!(
            first,
            Rc::as_ptr(
                cache
                    .templates
                    .borrow()
                    .values()
                    .next()
                    .unwrap()
                    .1
                    .as_ref()
                    .unwrap()
            )
        );
        assert!(
            project
                .sources
                .iter()
                .any(|source| source.text.contains("$talia_cache_source$")),
            "public sources keep their full text"
        );
        files.insert("common.tal".into(), "pub const seed = 2\n".into());
        let provider = FileMapProvider::new(files).unwrap();
        let project = loader::load_cached(&provider, "main.tal", cache.clone()).unwrap();
        assert_eq!(
            cache.templates.borrow().len(),
            2,
            "transitive edits need a new template"
        );
        let eager = Rc::new(LoadCache::default());
        eager.eager.set(true);
        assert_eq!(
            format!("{project:?}"),
            format!(
                "{:?}",
                loader::load_cached(&provider, "main.tal", eager).unwrap()
            )
        );
        cache.retain_sources(&project);
        assert_eq!(
            cache.templates.borrow().len(),
            1,
            "drop obsolete dependency keys"
        );
    }

    #[test]
    fn instance_templates_depth_24_shared_imports_compile_once() {
        let mut files = BTreeMap::from([
            ("common.tal".to_string(), "pub const seed = 0\n".to_string()),
            ("m0.tal".to_string(), "use common { seed }\npub state value: Int\ninit { value = seed }\npub action tick { next { value' = value + 1 } }\n".to_string()),
        ]);
        for depth in 1..24 {
            files.insert(format!("m{depth}.tal"), format!(
                "use m{} as previous\nuse common {{ seed }}\ninst child = previous()\npub state local: Int\ninit {{ local = seed }}\n", depth - 1
            ));
        }
        files.insert(
            "main.tal".into(),
            "use m23\ninst root = m23()\nstep { next {} }\nspec main {}\n".into(),
        );
        let provider = FileMapProvider::new(files).unwrap();
        let cache = Rc::new(LoadCache::default());
        super::deferred::work::take();
        let start = crate::clock::Instant::now();
        let project = loader::load_cached(&provider, "main.tal", cache.clone()).unwrap();
        let [bodies, headers, symbols, planned] = super::deferred::work::take();
        let work = bodies + headers + symbols + planned;
        assert!(
            work <= 12 * 24 * 24,
            "depth-24 load did {work} units of template work: {bodies} bodies relocated, \
             {headers} headers relocated, {symbols} symbols copied, {planned} declarations planned"
        );
        assert_eq!(
            project
                .declarations
                .iter()
                .filter(|decl| matches!(decl.kind, DeclKind::State { .. }))
                .count(),
            24
        );
        let checked = crate::check::check_with_names(project.declarations, project.names).unwrap();
        crate::backend::compile(&checked, "Chain").unwrap();
        assert!(
            start.elapsed() < std::time::Duration::from_millis(500),
            "depth-24 compile took {:?}",
            start.elapsed()
        );
        let templates = cache.templates.borrow();
        assert_eq!(templates.len(), 24, "one template per reachable target");
        let mut unique = BTreeSet::new();
        let mut references = 0;
        for (_, result) in templates.values() {
            assert!(
                result
                    .as_ref()
                    .unwrap()
                    .sources
                    .iter()
                    .all(|source| source.text.is_empty())
            );
            for body in &result.as_ref().unwrap().bodies {
                unique.insert(body.identity());
                references += 1;
            }
        }
        assert!(
            references > unique.len() * 4,
            "nested templates must share bodies"
        );
    }

    #[test]
    fn instance_templates_compose_nested_names_and_source_spans() {
        let files = BTreeMap::from([
            ("cell.tal".into(), "pub state value: Int\ninit { value = 0 }\npub action tick { next { value' = value + 1 } }\n".into()),
            ("middle.tal".into(), "use cell\ninst inner = cell()\n".into()),
            ("main.tal".into(), "use middle\ninst left = middle()\ninst right = middle()\nstep { next {} }\nspec main {}\n".into()),
        ]);
        let provider = FileMapProvider::new(files).unwrap();
        let project = loader::load(&provider, "main.tal").unwrap();
        for side in ["left", "right"] {
            let state = project
                .declarations
                .iter()
                .find(|decl| decl.name == format!("{side}__inner__value"))
                .unwrap();
            assert_eq!(
                state.span.file,
                format!("cell.tal[middle.tal[main.tal::{side}]::inner]")
            );
            assert_eq!(
                project.names.display(&state.name),
                format!("{side}.inner.value")
            );
            let action = project
                .declarations
                .iter()
                .find(|decl| decl.name == format!("{side}__inner__tick"))
                .unwrap();
            let text = format!("{action:?}");
            assert!(text.contains(&format!("{side}__inner__value")));
            assert!(!text.contains("$talia_cache_source$"));
        }
        let checked = crate::check::check_with_names(project.declarations, project.names).unwrap();
        crate::backend::compile(&checked, "Nested").unwrap();
    }
}
