use super::*;

type FileStamp = Option<(std::time::SystemTime, u64)>;

pub(super) struct CachedSnapshot {
    revision: u64,
    watched: Vec<(PathBuf, FileStamp)>,
    result: ast::Result<std::rc::Rc<Snapshot>>,
}

struct Snapshot {
    checked: ast::Result<std::rc::Rc<Checked>>,
    sources: BTreeMap<String, SourceFile>,
    diagnostics: BTreeMap<String, Vec<Diagnostic>>,
    model: std::cell::RefCell<Option<Model>>,
    analysis: std::cell::OnceCell<Option<std::rc::Rc<Analysis>>>,
}

fn stamp(path: &Path) -> FileStamp {
    let metadata = fs::metadata(path).ok()?;
    Some((metadata.modified().ok()?, metadata.len()))
}

impl<W: Write> Server<W> {
    pub(super) fn source_for_path(&self, path: &Path) -> Option<SourceFile> {
        if let Some(document) = self
            .documents
            .values()
            .find(|document| document.path == path)
        {
            return Some(source_from_document(document));
        }
        let text = fs::read_to_string(path).ok()?;
        Some(SourceFile {
            index: Default::default(),
            uri: path_to_uri(path),
            key: path.to_string_lossy().into_owned(),
            text,
        })
    }

    pub(super) fn resolve_project(
        &self,
        uri: &str,
    ) -> std::result::Result<(modules::Project, BTreeMap<String, SourceFile>), ast::Diagnostic>
    {
        self.resolve_project_watched(uri)?.0
    }

    fn resolve_project_watched(
        &self,
        uri: &str,
    ) -> ast::Result<(
        ast::Result<(modules::Project, BTreeMap<String, SourceFile>)>,
        Vec<(PathBuf, FileStamp)>,
    )> {
        let primary = self
            .documents
            .get(uri)
            .ok_or_else(|| synthetic_diagnostic("<lsp>", "document is not open"))?;
        let overlays = self
            .documents
            .values()
            .map(|document| (document.path.clone(), document.text.clone()))
            .collect();
        let provider = modules::DiskProvider::with_overlays(&primary.path, overlays)
            .map_err(|message| synthetic_diagnostic(&primary.path.to_string_lossy(), message))?;
        let project = modules::load_cached(&provider, provider.entry(), self.load_cache.clone());
        let watched = provider.watch_stamps();
        let result = project.map(|project| {
            self.load_cache.retain_sources(&project);
            let sources = project
                .sources
                .iter()
                .map(|source| {
                    let uri = if source.builtin {
                        source.name.clone()
                    } else if let Some(path) = &source.watch_path {
                        path_to_uri(path)
                    } else {
                        path_to_uri(Path::new(&source.name))
                    };
                    (
                        source.name.clone(),
                        SourceFile {
                            index: Default::default(),
                            uri,
                            key: source.name.clone(),
                            text: source.text.clone(),
                        },
                    )
                })
                .collect();
            (project, sources)
        });
        Ok((result, watched))
    }

    fn snapshot(&self, uri: &str) -> ast::Result<std::rc::Rc<Snapshot>> {
        if let Some(snapshot) = self.snapshots.borrow().get(uri)
            && snapshot.revision == self.revision
            && snapshot
                .watched
                .iter()
                .all(|(path, previous)| stamp(path) == *previous)
        {
            return snapshot.result.clone();
        }
        #[cfg(test)]
        self.snapshot_builds.set(self.snapshot_builds.get() + 1);
        let (project, watched) = self.resolve_project_watched(uri)?;
        let result = project.map(|(project, sources)| {
            let declarations = project.declarations;
            let checked =
                check::check_with_names(declarations.clone(), project.names).map(std::rc::Rc::new);
            let mut diagnostics: BTreeMap<String, Vec<Diagnostic>> = sources
                .values()
                .map(|source| (source.uri.clone(), Vec::new()))
                .collect();
            let resolved = checked.as_ref().ok().map(|checked| {
                resolve::resolve(checked).map_err(|mut error| {
                    error.message = checked.names.translate_text(&error.message);
                    error
                })
            });
            let failure = match (&checked, &resolved) {
                (Err(error), _) | (_, Some(Err(error))) => Some(error),
                _ => None,
            };
            let library = !declarations.iter().any(|declaration| {
                matches!(
                    declaration.kind,
                    DeclKind::Init(_)
                        | DeclKind::Step(_)
                        | DeclKind::Spec { .. }
                        | DeclKind::Scenario { .. }
                )
            });
            let failure = failure.filter(|error| {
                !(library && error.message == "the input bundle requires one init and one step")
            });
            if let Some(error) = failure
                && let Some(source) = sources
                    .get(&error.span.file)
                    .or_else(|| sources.get(error.span.file.split('[').next().unwrap_or_default()))
            {
                diagnostics
                    .entry(source.uri.clone())
                    .or_default()
                    .push(diagnostic_json(error, source, &declarations, &sources));
            }
            std::rc::Rc::new(Snapshot {
                checked,
                sources,
                diagnostics,
                model: std::cell::RefCell::new(resolved.and_then(Result::ok)),
                analysis: Default::default(),
            })
        });
        self.snapshots.borrow_mut().insert(
            uri.to_owned(),
            CachedSnapshot {
                revision: self.revision,
                watched,
                result: result.clone(),
            },
        );
        result
    }

    pub(super) fn analyze(&self, uri: &str) -> Option<std::rc::Rc<Analysis>> {
        let snapshot = self.snapshot(uri).ok()?;
        snapshot
            .analysis
            .get_or_init(|| {
                let checked = snapshot.checked.as_ref().ok()?.clone();
                let model = snapshot.model.borrow_mut().take()?;
                let lookup = navigation::Lookup::new(&checked, &model);
                Some(std::rc::Rc::new(Analysis {
                    lookup,
                    checked,
                    model,
                    sources: snapshot.sources.clone(),
                }))
            })
            .clone()
    }

    pub(super) fn diagnostics(&self, uri: &str) -> BTreeMap<String, Vec<Diagnostic>> {
        let Some(primary) = self.documents.get(uri) else {
            return BTreeMap::new();
        };
        match self.snapshot(uri) {
            Ok(snapshot) => snapshot.diagnostics.clone(),
            Err(error) => {
                let fallback = source_from_document(primary);
                let source = if error.span.file == fallback.key {
                    fallback
                } else if error.span.file.starts_with("talia:") {
                    SourceFile {
                        index: Default::default(),
                        uri: error.span.file.clone(),
                        key: error.span.file.clone(),
                        text: String::new(),
                    }
                } else {
                    self.source_for_path(Path::new(&error.span.file))
                        .unwrap_or(fallback)
                };
                let sources = BTreeMap::from([(source.key.clone(), source.clone())]);
                BTreeMap::from([(
                    source.uri.clone(),
                    vec![diagnostic_json(&error, &source, &[], &sources)],
                )])
            }
        }
    }

    pub(super) fn publish_diagnostics(&mut self) -> Result<(), String> {
        let mut current: BTreeMap<String, BTreeSet<Diagnostic>> = BTreeMap::new();
        for uri in self.documents.keys() {
            for (source_uri, diagnostics) in self.diagnostics(uri) {
                current.entry(source_uri).or_default().extend(diagnostics);
            }
        }
        let uris: BTreeSet<_> = self
            .published
            .iter()
            .cloned()
            .chain(current.keys().cloned())
            .collect();
        for uri in uris {
            let diagnostics = current
                .get(&uri)
                .map(|values| values.iter().cloned().collect::<Vec<_>>())
                .unwrap_or_default();
            #[derive(Serialize)]
            struct Params<'a> {
                uri: &'a str,
                diagnostics: &'a [Diagnostic],
            }
            #[derive(Serialize)]
            struct Notification<'a> {
                jsonrpc: &'static str,
                method: &'static str,
                params: Params<'a>,
            }
            self.send(
                &serde_json::to_string(&Notification {
                    jsonrpc: "2.0",
                    method: "textDocument/publishDiagnostics",
                    params: Params {
                        uri: &uri,
                        diagnostics: &diagnostics,
                    },
                })
                .map_err(|error| error.to_string())?,
            )?;
        }
        self.published = current.keys().cloned().collect();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn audit13_lsp_requests_share_revision_and_check_results() {
        let directory = std::env::temp_dir().join(format!("talia-audit13-{}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        let path = directory.join("main.tal");
        let library = directory.join("lib.tal");
        let source =
            "use lib\nstate x: Int\ninit { x = lib.value }\nstep { next {} }\nspec main {}\n";
        fs::write(&path, source).unwrap();
        fs::write(&library, "pub const value = 0\n").unwrap();
        let uri = path_to_uri(&path);
        let mut server = Server {
            load_cache: Default::default(),
            revision: 0,
            snapshots: Default::default(),
            snapshot_builds: Default::default(),
            output: Vec::new(),
            documents: BTreeMap::new(),
            published: BTreeSet::new(),
            shutdown: false,
        };
        let open = serde_json::json!({"method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "text": source, "version": 1}}});
        server
            .handle(Value::parse(&open.to_string()).unwrap())
            .unwrap();
        let first = server.analyze(&uri).unwrap();
        let symbols_request = Value::parse(
            &serde_json::json!({"params": {"textDocument": {"uri": uri}}}).to_string(),
        )
        .unwrap();
        let symbols = serde_json::to_string(&server.document_symbols(&symbols_request)).unwrap();
        let diagnostics = server.diagnostics(&uri);
        for _ in 0..100 {
            assert!(std::rc::Rc::ptr_eq(&first, &server.analyze(&uri).unwrap()));
            assert_eq!(server.diagnostics(&uri), diagnostics);
            assert_eq!(
                serde_json::to_string(&server.document_symbols(&symbols_request)).unwrap(),
                symbols
            );
        }
        assert_eq!(server.snapshot_builds.get(), 1);
        assert!(server.documents[&uri].parsed.get().is_some());
        fs::write(&library, "pub const value = 123\n").unwrap();
        assert!(!std::rc::Rc::ptr_eq(&first, &server.analyze(&uri).unwrap()));
        assert_eq!(server.snapshot_builds.get(), 2);
        let broken = source.replace("lib.value", "True");
        let change = serde_json::json!({"method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 2}, "contentChanges": [{"text": broken}]}});
        server
            .handle(Value::parse(&change.to_string()).unwrap())
            .unwrap();
        let errors = server.diagnostics(&uri);
        assert!(errors.values().any(|values| !values.is_empty()));
        for _ in 0..24 {
            assert!(server.analyze(&uri).is_none());
            assert_eq!(server.diagnostics(&uri), errors);
        }
        assert_eq!(server.snapshot_builds.get(), 3);
        let change = serde_json::json!({"method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 3}, "contentChanges": [{"text": source}]}});
        server
            .handle(Value::parse(&change.to_string()).unwrap())
            .unwrap();
        fs::remove_file(&library).unwrap();
        assert!(server.analyze(&uri).is_none());
        let failed_loads = server.snapshot_builds.get();
        for _ in 0..24 {
            assert!(server.analyze(&uri).is_none());
        }
        assert_eq!(server.snapshot_builds.get(), failed_loads);
        fs::write(&library, "pub const value = 4\n").unwrap();
        assert!(server.analyze(&uri).is_some());
        fs::remove_dir_all(directory).unwrap();
    }
}
