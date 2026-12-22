use super::*;

impl<'provider, 'entry> FlattenContext<'provider, 'entry> {
    pub(super) fn register_symbols(loader: Loader<'provider>, entry: &'entry str) -> Result<Self> {
        let mut prefixes: BTreeMap<String, (String, String)> = BTreeMap::new();
        for key in &loader.order {
            let module = &loader.modules[key];
            let prefix = module_prefix(key);
            if let Some((first_key, first_file)) =
                prefixes.insert(prefix.clone(), (key.clone(), module.source.name.clone()))
            {
                return Err(synthetic(
                    &module.source.name,
                    format!(
                        "modules {first_file} ({first_key}) and {} ({key}) have the same generated prefix {prefix}",
                        module.source.name
                    ),
                ));
            }
        }

        let mut names = NameTable::default();
        names.written_names_checked = true;
        names.written_name_errors = loader
            .written_name_errors
            .iter()
            .map(|error| (error.span.clone(), error.message.clone()))
            .collect();
        let mut authored_precedence_rewrites = Vec::new();
        for key in &loader.order {
            authored_precedence_rewrites.extend(crate::check::authored_precedence_rewrites(
                &loader.modules[key].parsed,
            )?);
        }
        names.authored_precedence_rewrites = Some(authored_precedence_rewrites);
        let mut symbols: BTreeMap<String, BTreeMap<String, Symbol>> = BTreeMap::new();
        for key in &loader.order {
            let module = &loader.modules[key];
            let mut own = BTreeMap::new();
            for declaration in &module.parsed.declarations {
                reject_reserved_separator(&declaration.name, &declaration.span)?;
                if matches!(declaration.kind, DeclKind::Init(_) | DeclKind::Step(_)) {
                    continue;
                }
                let generated = if key == entry {
                    declaration.name.clone()
                } else if matches!(
                    &declaration.kind,
                    DeclKind::Record { constructor, .. } if constructor == &declaration.name
                ) || matches!(
                    &declaration.kind,
                    DeclKind::Message(constructors)
                        if constructors.iter().any(|constructor| constructor.name == declaration.name)
                ) {
                    format!("{}__{}", constructor_prefix(key), declaration.name)
                } else {
                    format!("{}__{}", module_prefix(key), declaration.name)
                };
                insert_symbol(
                    &mut own,
                    &declaration.name,
                    generated.clone(),
                    declaration.public,
                    &declaration.span,
                )?;
                names.insert(
                    generated.clone(),
                    declaration.name.clone(),
                    qualified_name(key, &declaration.name),
                );
                match &declaration.kind {
                    DeclKind::Enum(constructors) => {
                        for constructor in constructors {
                            reject_reserved_separator(constructor, &declaration.span)?;
                            let constructor_generated = if key == entry {
                                constructor.clone()
                            } else {
                                format!("{}__{}", constructor_prefix(key), constructor)
                            };
                            insert_symbol(
                                &mut own,
                                constructor,
                                constructor_generated.clone(),
                                declaration.public,
                                &declaration.span,
                            )?;
                            names.insert(
                                constructor_generated,
                                constructor.clone(),
                                qualified_name(key, constructor),
                            );
                        }
                    }
                    DeclKind::Record { constructor, .. } if constructor != &declaration.name => {
                        reject_reserved_separator(constructor, &declaration.span)?;
                        let constructor_generated = if key == entry {
                            constructor.clone()
                        } else {
                            format!("{}__{}", constructor_prefix(key), constructor)
                        };
                        insert_symbol(
                            &mut own,
                            constructor,
                            constructor_generated.clone(),
                            declaration.public,
                            &declaration.span,
                        )?;
                        names.insert(
                            constructor_generated,
                            constructor.clone(),
                            qualified_name(key, constructor),
                        );
                    }
                    DeclKind::Message(constructors) => {
                        for constructor in constructors {
                            reject_reserved_separator(&constructor.name, &constructor.span)?;
                            if constructor.name == declaration.name {
                                continue;
                            }
                            let constructor_generated = if key == entry {
                                constructor.name.clone()
                            } else {
                                format!("{}__{}", constructor_prefix(key), constructor.name)
                            };
                            insert_symbol(
                                &mut own,
                                &constructor.name,
                                constructor_generated.clone(),
                                declaration.public,
                                &constructor.span,
                            )?;
                            names.insert(
                                constructor_generated,
                                constructor.name.clone(),
                                qualified_name(key, &constructor.name),
                            );
                        }
                    }
                    _ => {}
                }
            }
            symbols.insert(key.clone(), own);
        }

        let instance_plans = Vec::new();
        let instances_by_owner: BTreeMap<String, BTreeMap<String, InstanceRef>> = BTreeMap::new();
        Ok(Self {
            loader,
            entry,
            names,
            symbols,
            instance_plans,
            instances_by_owner,
            template_targets: BTreeSet::new(),
            entry_parts: BTreeSet::new(),
        })
    }
}
