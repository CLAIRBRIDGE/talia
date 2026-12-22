use super::*;

pub fn load(provider: &dyn SourceProvider, entry: &str) -> Result<Project> {
    load_cached(provider, entry, Default::default())
}

pub(crate) fn load_cached(
    provider: &dyn SourceProvider,
    entry: &str,
    cache: std::rc::Rc<load_cache::LoadCache>,
) -> Result<Project> {
    let mut project = load_template(provider, entry, cache, None)?.materialize()?;
    assert_jobs::account_mapped_asserts(&project)?;
    alone_check::warn_steps_outside_cells(&mut project);
    Ok(project)
}

pub(super) fn load_template(
    provider: &dyn SourceProvider,
    entry: &str,
    cache: std::rc::Rc<load_cache::LoadCache>,
    corpus: Option<std::rc::Rc<load_cache::Corpus>>,
) -> Result<TemplateProject> {
    if entry.is_empty() {
        return Err(synthetic(entry, "entry path cannot be empty"));
    }
    let entry = entry.to_string();
    let mut loader = Loader {
        provider,
        cache,
        corpus,
        reads: BTreeMap::new(),
        modules: BTreeMap::new(),
        canonical_keys: BTreeMap::new(),
        aliases: BTreeMap::new(),
        visiting: Vec::new(),
        visiting_indices: BTreeMap::new(),
        written_name_errors: Vec::new(),
        order: Vec::new(),
    };
    loader.visit(&entry, None)?;
    flatten_template(loader, &entry)
}

pub fn load_with_expression(
    provider: &dyn SourceProvider,
    entry: &str,
    expression: Expr,
) -> Result<(Project, String)> {
    if entry.is_empty() {
        return Err(synthetic(entry, "entry path cannot be empty"));
    }
    let entry = entry.to_string();
    let mut loader = Loader {
        provider,
        cache: Default::default(),
        corpus: None,
        reads: BTreeMap::new(),
        modules: BTreeMap::new(),
        canonical_keys: BTreeMap::new(),
        aliases: BTreeMap::new(),
        visiting: Vec::new(),
        visiting_indices: BTreeMap::new(),
        written_name_errors: Vec::new(),
        order: Vec::new(),
    };
    let entry_key = loader.visit(&entry, None)?;
    let module = loader
        .modules
        .get_mut(&entry_key)
        .expect("loaded entry module");
    let occupied = module
        .parsed
        .declarations
        .iter()
        .flat_map(|declaration| {
            std::iter::once(declaration.name.as_str()).chain(match &declaration.kind {
                DeclKind::Enum(constructors) => constructors.iter().map(String::as_str).collect(),
                DeclKind::Record { constructor, .. } => vec![constructor.as_str()],
                DeclKind::Message(constructors) => constructors
                    .iter()
                    .map(|constructor| constructor.name.as_str())
                    .collect(),
                _ => Vec::new(),
            })
        })
        .collect::<BTreeSet<_>>();
    let name = (0..)
        .map(|suffix| {
            if suffix == 0 {
                "_talia_eval_expression".to_string()
            } else {
                format!("_talia_eval_expression_{suffix}")
            }
        })
        .find(|candidate| !occupied.contains(candidate.as_str()))
        .expect("finite entry module has an unused eval name");
    module.parsed.declarations.push(Decl {
        name: name.clone(),
        name_span: expression.span.clone(),
        type_parameters: Vec::new(),
        span: expression.span.clone(),
        kind: DeclKind::Const(expression, None),
        public: false,
        expectations: Vec::new(),
        allowances: Vec::new(),
        env: false,
        synthetic_eval: true,
        process: None,
    });
    Ok((flatten(loader, &entry)?, name))
}

pub(super) struct Loader<'a> {
    pub(super) corpus: Option<std::rc::Rc<load_cache::Corpus>>,
    pub(super) cache: std::rc::Rc<load_cache::LoadCache>,
    reads: BTreeMap<String, std::rc::Rc<ProvidedSource>>,
    pub(super) provider: &'a dyn SourceProvider,
    pub(super) modules: BTreeMap<String, ModuleData>,
    pub(super) canonical_keys: BTreeMap<String, String>,
    pub(super) aliases: BTreeMap<String, String>,
    pub(super) visiting: Vec<(String, String)>,
    visiting_indices: BTreeMap<String, usize>,
    pub(super) order: Vec<String>,
    pub(super) written_name_errors: Vec<crate::ast::Diagnostic>,
}

impl Loader<'_> {
    pub(super) fn visit(&mut self, requested: &str, import: Option<&UseSite>) -> Result<String> {
        if requested.starts_with("talia:") {
            return self.visit_builtin(requested, import);
        }
        if let Some(import) = import
            && let Some((name, _)) = requested.split_once('/')
            && self.provider.is_dependency(name)
        {
            self.provider
                .validate_dependency_import(name, import.package.as_deref())
                .map_err(|message| import.span.error(message))?;
        }
        let source = if let Some(source) = self.reads.get(requested) {
            Some(source.clone())
        } else {
            let source = self
                .provider
                .read(requested)
                .map_err(|message| import_span(import, requested).error(message))?
                .map(std::rc::Rc::new);
            if let Some(source) = &source {
                self.reads.insert(requested.to_string(), source.clone());
            }
            source
        };
        let Some(source) = source else {
            let mut message = format!(
                "module {requested} was not found under root {}",
                self.provider.root_description()
            );
            if self.provider.inferred_root() {
                message.push_str(&format!(
                    "; run `talia init` in {} to define a project root",
                    self.provider.root_description()
                ));
            }
            return Err(import_span(import, requested).error(message));
        };
        if let Some(existing) = self.canonical_keys.get(&source.canonical) {
            if let Some(&start) = self.visiting_indices.get(&source.canonical) {
                return Err(cycle_error(import, &self.visiting[start..], requested));
            }
            let existing = existing.clone();
            self.aliases.insert(requested.to_string(), existing.clone());
            return Ok(existing);
        }
        self.load_source(requested, (*source).clone(), import)
    }

    pub(super) fn visit_builtin(
        &mut self,
        requested: &str,
        import: Option<&UseSite>,
    ) -> Result<String> {
        let text = match requested {
            "talia:option" => {
                return Err(import_span(import, requested).error(
                    "Talia includes talia:option in the prelude; remove this use declaration",
                ));
            }
            "talia:functions" => FUNCTIONS,
            "talia:channel" => CHANNEL,
            "talia:bits" => BITS,
            "talia:bags" => BAGS,
            "talia:dyadic" => DYADIC,
            "talia:graphs" => GRAPHS,
            "talia:relation" => RELATION,
            _ => {
                return Err(import_span(import, requested)
                    .error(format!("built-in library {requested} was not found")));
            }
        };
        if self.modules.contains_key(requested) {
            self.aliases
                .insert(requested.to_string(), requested.to_string());
            return Ok(requested.to_string());
        }
        let source = ProvidedSource {
            name: requested.to_string(),
            canonical: requested.to_string(),
            text: text.to_string(),
            watch_path: None,
            builtin: true,
            package: Some("talia".into()),
        };
        self.load_source(requested, source, import)
    }

    pub(super) fn load_source(
        &mut self,
        key: &str,
        source: ProvidedSource,
        import: Option<&UseSite>,
    ) -> Result<String> {
        if let Some(&start) = self.visiting_indices.get(&source.canonical) {
            return Err(cycle_error(import, &self.visiting[start..], key));
        }
        let parsed = self.cache.parse(&source.name, &source.text)?;
        if !source.builtin
            && let Err(error) = crate::check::validate_written_names(&parsed)
        {
            self.written_name_errors.push(error);
        }
        let canonical = source.canonical.clone();
        self.visiting_indices
            .insert(canonical.clone(), self.visiting.len());
        self.visiting.push((canonical.clone(), key.to_string()));
        self.canonical_keys
            .insert(canonical.clone(), key.to_string());
        let mut namespaces: BTreeMap<String, Span> = BTreeMap::new();
        let mut imports = Vec::new();
        for use_decl in &parsed.uses {
            if !use_decl.aliased && !identifier(&use_decl.namespace) {
                return Err(use_decl.span.error(format!(
                    "module path {} is not an identifier; add `as <name>` for qualified access",
                    use_decl.path
                )));
            }
            if let Some(previous) =
                namespaces.insert(use_decl.namespace.clone(), use_decl.span.clone())
            {
                return Err(use_decl.span.error(format!(
                    "namespace {} clashes with an earlier use at {}:{}:{}; use `as` to rename one",
                    use_decl.namespace, previous.file, previous.line, previous.column
                )));
            }
            let target = import_target(&use_decl.path, source.package.as_deref(), self.provider);
            self.visit(
                &target,
                Some(&UseSite {
                    span: use_decl.span.clone(),
                    package: source.package.clone(),
                }),
            )?;
            imports.push(target);
        }
        self.visiting.pop();
        self.visiting_indices.remove(&canonical);
        self.modules.insert(
            key.to_string(),
            ModuleData {
                type_dependencies: Default::default(),
                key: key.to_string(),
                source,
                parsed,
                imports,
            },
        );
        self.aliases.insert(key.to_string(), key.to_string());
        self.order.push(key.to_string());
        Ok(key.to_string())
    }
}
