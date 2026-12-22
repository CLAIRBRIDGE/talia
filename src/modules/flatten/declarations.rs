use super::*;

impl FlattenContext<'_, '_> {
    pub(super) fn rewrite_declarations(&mut self) -> Result<Vec<Decl>> {
        let mut declarations: Vec<Placed> = Vec::new();
        let mut later = ReadLater::default();
        let mut singleton: BTreeMap<&'static str, Span> = BTreeMap::new();
        let template_targets = &self.template_targets;
        let mapped_template_targets = self
            .instance_plans
            .iter()
            .filter(|plan| plan.parsed.mapped)
            .map(|plan| plan.target.clone())
            .collect::<BTreeSet<_>>();
        let mapped_template_sources = self
            .instance_plans
            .iter()
            .filter(|plan| plan.parsed.mapped)
            .flat_map(|plan| plan.template_sources.iter().cloned())
            .collect::<BTreeSet<_>>();
        let template_sources_needed_outside = self
            .loader
            .modules
            .values()
            .filter(|module| !mapped_template_sources.contains(&module.source.name))
            .flat_map(|module| module.imports.iter())
            .map(|imported| {
                self.loader
                    .aliases
                    .get(imported)
                    .cloned()
                    .unwrap_or_else(|| imported.clone())
            })
            .collect::<BTreeSet<_>>();
        let mut outer_template_symbols = BTreeSet::new();
        for module in self.loader.modules.values() {
            for (use_decl, imported) in module.parsed.uses.iter().zip(&module.imports) {
                let target = self
                    .loader
                    .aliases
                    .get(imported)
                    .cloned()
                    .unwrap_or_else(|| imported.clone());
                if !template_targets.contains(&target) {
                    continue;
                }
                let selected = match &use_decl.selection {
                    UseSelection::Qualified => Vec::new(),
                    UseSelection::Names(names) => names.clone(),
                    UseSelection::All => self.symbols[&target].keys().cloned().collect(),
                };
                for name in selected {
                    if self.loader.modules[&target]
                        .parsed
                        .declarations
                        .iter()
                        .any(|declaration| {
                            declaration.name == name
                                && matches!(
                                    declaration.kind,
                                    DeclKind::Const(..) | DeclKind::Fn(..)
                                )
                        })
                    {
                        outer_template_symbols.insert((target.clone(), name));
                    }
                }
            }
        }
        for target in &self.template_files(&mapped_template_targets) {
            for declaration in self.loader.modules[target]
                .parsed
                .declarations
                .iter()
                .filter(|declaration| {
                    matches!(
                        declaration.kind,
                        DeclKind::Spec { .. } | DeclKind::Scenario { .. }
                    )
                })
            {
                if let Some(symbol) = self.symbols[target].get(&declaration.name) {
                    self.names.remove_name(&symbol.generated);
                }
            }
        }
        debug_assert_eq!(
            self.loader.order.last().map(String::as_str),
            Some(self.entry)
        );
        let mut built_in_calls = BTreeSet::new();
        for (position, key) in self.loader.order.iter().enumerate() {
            let module = &self.loader.modules[key];
            if key == self.entry {
                let symbols = self.symbols.get_mut(key).expect("entry symbols");
                hide_entry_names(module, symbols, &mut self.names, &built_in_calls);
            }
            let is_stateful_builtin = module.source.builtin
                && module
                    .parsed
                    .declarations
                    .iter()
                    .any(|declaration| matches!(declaration.kind, DeclKind::State { .. }));
            let template_only = is_stateful_builtin
                || template_targets.contains(key)
                || (!module.source.builtin && !self.entry_parts.contains(key))
                || (mapped_template_sources.contains(&module.source.name)
                    && !template_sources_needed_outside.contains(key));
            let mut environment = environment(
                module,
                &self.loader.modules,
                &self.loader.aliases,
                &self.symbols,
            )?;
            environment.instances = self
                .instances_by_owner
                .get(key)
                .cloned()
                .unwrap_or_default();
            if key != self.entry {
                check_constructor_patterns(module, &environment)?;
                if !module.source.builtin {
                    built_in_calls.extend(check_module_scope(
                        module,
                        &mut environment,
                        &self.symbols[self.entry],
                    )?);
                }
            }
            if template_only {
                let dependencies = module_type_dependencies(module);
                let parameter_types = module
                    .parsed
                    .declarations
                    .iter()
                    .filter_map(|declaration| match &declaration.kind {
                        DeclKind::Param(Some(annotation))
                            if annotation.name == "Type" && annotation.args.is_empty() =>
                        {
                            Some((
                                declaration.name.clone(),
                                TypeSyntax {
                                    name: declaration.name.clone(),
                                    args: Vec::new(),
                                    range: None,
                                    span: declaration.span.clone(),
                                },
                            ))
                        }
                        _ => None,
                    })
                    .collect::<BTreeMap<_, _>>();
                let mut replacements = parameter_types.clone();
                replacements.extend(module_type_replacements(
                    dependencies,
                    &self.symbols[key],
                    &parameter_types,
                ));
                for (index, declaration) in module.parsed.declarations.iter().enumerate() {
                    if !type_declaration(declaration)
                        && !outer_template_symbols
                            .contains(&(key.clone(), declaration.name.clone()))
                    {
                        if !module.source.builtin
                            && !template_targets.contains(key)
                            && matches!(declaration.kind, DeclKind::Const(..) | DeclKind::Fn(..))
                        {
                            let generated = self.symbols[key][&declaration.name].generated.clone();
                            later.candidates.insert(generated, (position, index));
                        }
                        continue;
                    }
                    let mut declaration = declaration.clone();
                    let hidden = dependencies
                        .get(&declaration.name)
                        .into_iter()
                        .flatten()
                        .map(|name| SpannedName {
                            name: name.clone(),
                            span: parameter_types[name].span.clone(),
                        })
                        .collect::<Vec<_>>();
                    declaration.type_parameters.splice(0..0, hidden);
                    later.emitted.push(declarations.len());
                    declarations.push((
                        (position, index),
                        rewrite_declaration_configured(
                            declaration,
                            &environment,
                            &BTreeMap::new(),
                            &replacements,
                            None,
                            &IndexLift::default(),
                        )?,
                    ));
                }
                later.types.insert(position, replacements);
                continue;
            }
            for (index, declaration) in module.parsed.declarations.iter().cloned().enumerate() {
                let singleton_name = match declaration.kind {
                    DeclKind::Init(_) => Some("init"),
                    DeclKind::Step(_) => Some("step"),
                    _ => None,
                };
                if let Some(name) = singleton_name
                    && let Some(first) = singleton.insert(name, declaration.span.clone())
                {
                    return Err(declaration.span.error(format!(
                        "second {name}; first {name} is at {}:{}:{}",
                        first.file, first.line, first.column
                    )));
                }
                declarations.push((
                    (position, index),
                    rewrite_declaration(declaration, &environment)?,
                ));
            }
        }
        self.emit_read_declarations(&mut declarations, later)?;
        Ok(declarations
            .into_iter()
            .map(|(_, declaration)| declaration)
            .collect())
    }
}
