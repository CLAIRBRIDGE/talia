use super::*;

impl FlattenContext<'_, '_> {
    pub(super) fn instantiate(&mut self) -> Result<Vec<DeferredDecl>> {
        let mut declarations = Vec::new();
        for plan in &self.instance_plans {
            if !self.entry_parts.contains(&plan.owner) {
                continue;
            }
            let owner_module = &self.loader.modules[&plan.owner];
            let target_module = &self.loader.modules[&plan.target];
            let mut owner_environment = environment(
                owner_module,
                &self.loader.modules,
                &self.loader.aliases,
                &self.symbols,
            )?;
            owner_environment.instances = self
                .instances_by_owner
                .get(&plan.owner)
                .cloned()
                .unwrap_or_default();
            let instantiated = if !plan.parsed.mapped {
                instantiate(
                    plan,
                    target_module,
                    &self.loader.modules,
                    &self.loader.aliases,
                    &self.symbols,
                    &owner_environment,
                    &mut self.names,
                )?
            } else {
                instantiate_mapped(
                    plan,
                    target_module,
                    &self.loader.modules,
                    &self.loader.aliases,
                    &self.symbols,
                    &owner_environment,
                    &mut self.names,
                )?
                .into_iter()
                .map(|declaration| {
                    let mut body = DeferredDecl::new(declaration);
                    body.instance_init = matches!(body.header().kind, DeclKind::Init(_));
                    body
                })
                .collect()
            };
            record_instance_assumptions(&mut self.names, plan, target_module);
            record_alone_steps(&mut self.names, plan, target_module, &owner_environment)?;
            declarations.extend(instantiated);
        }
        Ok(declarations)
    }
}
