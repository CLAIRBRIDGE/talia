use super::*;

pub(super) type Placed = ((usize, usize), Decl);

#[derive(Default)]
pub(super) struct ReadLater {
    pub(super) candidates: BTreeMap<String, (usize, usize)>,
    pub(super) types: BTreeMap<usize, BTreeMap<String, TypeSyntax>>,
    pub(super) emitted: Vec<usize>,
}

impl FlattenContext<'_, '_> {
    pub(super) fn find_instance_targets(&mut self) {
        self.template_targets = self.instance_targets();
        let mut parts = BTreeSet::new();
        let mut pending = vec![self.entry.to_string()];
        while let Some(key) = pending.pop() {
            let Some(module) = self.loader.modules.get(&key) else {
                continue;
            };
            if !parts.insert(key) {
                continue;
            }
            for imported in &module.imports {
                let target = self.loader.aliases.get(imported).unwrap_or(imported);
                if !self.template_targets.contains(target) {
                    pending.push(target.clone());
                }
            }
        }
        self.entry_parts = parts;
    }

    pub(super) fn template_files(&self, targets: &BTreeSet<String>) -> BTreeSet<String> {
        let mut files = BTreeSet::new();
        let mut pending = targets.iter().cloned().collect::<Vec<_>>();
        while let Some(key) = pending.pop() {
            let Some(module) = self.loader.modules.get(&key) else {
                continue;
            };
            let inner = !self.entry_parts.contains(&key) && !self.template_targets.contains(&key);
            if !(targets.contains(&key) || inner) || !files.insert(key) {
                continue;
            }
            for imported in &module.imports {
                pending.push(
                    self.loader
                        .aliases
                        .get(imported)
                        .unwrap_or(imported)
                        .clone(),
                );
            }
        }
        files
    }

    pub(super) fn emit_read_declarations(
        &self,
        declarations: &mut Vec<Placed>,
        mut later: ReadLater,
    ) -> Result<()> {
        while let Some(position) = later.emitted.pop() {
            let mut read = Vec::new();
            debug_assert!(
                type_declaration(&declarations[position].1)
                    || matches!(
                        declarations[position].1.kind,
                        DeclKind::Const(..) | DeclKind::Fn(..)
                    )
            );
            crate::check::visit_declaration_parts(&declarations[position].1, &mut |value| {
                if let ExprKind::Name(name) = &value.kind
                    && let Some(place) = later.candidates.remove(name)
                {
                    read.push(place);
                }
            });
            for (module_position, index) in read {
                let key = &self.loader.order[module_position];
                let module = &self.loader.modules[key];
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
                let declaration = rewrite_declaration_configured(
                    module.parsed.declarations[index].clone(),
                    &environment,
                    &BTreeMap::new(),
                    &later.types[&module_position],
                    None,
                    &IndexLift::default(),
                )?;
                later.emitted.push(declarations.len());
                declarations.push(((module_position, index), declaration));
            }
        }
        declarations.sort_by_key(|(place, _)| *place);
        Ok(())
    }
}
