use super::*;

impl FlattenContext<'_, '_> {
    pub(super) fn instance_targets(&self) -> BTreeSet<String> {
        self.loader
            .order
            .iter()
            .flat_map(|key| {
                let module = &self.loader.modules[key];
                module.parsed.instances.iter().filter_map(|instance| {
                    let use_decl = module
                        .parsed
                        .uses
                        .iter()
                        .find(|use_decl| use_decl.namespace == instance.module)?;
                    let requested = import_target(
                        &use_decl.path,
                        module.source.package.as_deref(),
                        self.loader.provider,
                    );
                    Some(
                        self.loader
                            .aliases
                            .get(&requested)
                            .cloned()
                            .unwrap_or(requested),
                    )
                })
            })
            .collect()
    }

    pub(super) fn target_needs_full_template(&self, target: &str) -> bool {
        let resolve = |key: &String| self.loader.aliases.get(key).unwrap_or(key).clone();
        let mut loaded = BTreeSet::new();
        let mut instance_targets = BTreeSet::new();
        let mut pending = vec![target.to_string()];
        while let Some(key) = pending.pop() {
            let Some(module) = self.loader.modules.get(&key) else {
                continue;
            };
            if (module.source.builtin && key != target) || !loaded.insert(key) {
                continue;
            }
            for (use_decl, imported) in module.parsed.uses.iter().zip(&module.imports) {
                let instance_target = module
                    .parsed
                    .instances
                    .iter()
                    .any(|instance| instance.module == use_decl.namespace);
                if instance_target {
                    instance_targets.insert(resolve(imported));
                }
                pending.push(resolve(imported));
            }
        }
        let files = loaded
            .iter()
            .filter(|key| key.as_str() == target || !instance_targets.contains(*key))
            .map(|key| &self.loader.modules[key])
            .collect::<Vec<_>>();
        let declares = |module: &ModuleData, wanted: &dyn Fn(&Decl) -> bool| {
            module.parsed.declarations.iter().any(wanted)
        };
        let invariant = |declaration: &Decl| matches!(&declaration.kind, DeclKind::Property(kind, _) if kind == "invariant");
        let action = |declaration: &Decl| {
            matches!(
                declaration.kind,
                DeclKind::Action(..) | DeclKind::Branch(..)
            )
        };
        let actions = loaded
            .iter()
            .flat_map(|key| &self.loader.modules[key].parsed.declarations)
            .filter(|declaration| action(declaration))
            .map(|declaration| declaration.name.as_str())
            .collect::<BTreeSet<_>>();
        files.iter().any(|module| needs_full_template(module))
            || files
                .iter()
                .any(|module| temporal_names_action(module, &actions))
            || files.iter().enumerate().any(|(position, module)| {
                declares(module, &invariant)
                    && files
                        .iter()
                        .enumerate()
                        .any(|(other, module)| other != position && declares(module, &action))
            })
    }

    pub(super) fn nested_owners_without_effect(&self) -> BTreeSet<String> {
        let template_load = self.loader.corpus.is_some();
        let mapped = self.loader.modules.values().any(|module| {
            module
                .parsed
                .instances
                .iter()
                .any(|instance| instance.mapped)
        });
        if !template_load || mapped {
            return BTreeSet::new();
        }
        let mut emitting = BTreeSet::new();
        for module in self.loader.modules.values() {
            for (use_decl, imported) in module.parsed.uses.iter().zip(&module.imports) {
                let target = self.loader.aliases.get(imported).unwrap_or(imported);
                let Some(target_module) = self.loader.modules.get(target) else {
                    continue;
                };
                let selects = |name: &str| {
                    target_module.parsed.declarations.iter().any(|declaration| {
                        declaration.name == name
                            && matches!(declaration.kind, DeclKind::Const(..) | DeclKind::Fn(..))
                    })
                };
                let selected = match &use_decl.selection {
                    UseSelection::Qualified => false,
                    UseSelection::Names(names) => names.iter().any(|name| selects(name)),
                    UseSelection::All => {
                        target_module.parsed.declarations.iter().any(|declaration| {
                            matches!(declaration.kind, DeclKind::Const(..) | DeclKind::Fn(..))
                        })
                    }
                };
                if selected {
                    emitting.insert(target.clone());
                }
            }
        }
        self.template_targets
            .iter()
            .filter(|target| {
                !emitting.contains(*target)
                    && self.loader.modules.get(*target).is_some_and(|module| {
                        !module.parsed.instances.is_empty()
                            && !module.parsed.declarations.iter().any(type_declaration)
                    })
            })
            .cloned()
            .collect()
    }
}
