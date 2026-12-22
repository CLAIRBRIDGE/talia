use super::*;

impl FlattenContext<'_, '_> {
    pub(super) fn record_instance_levels(&mut self) {
        let modules = &self.loader.modules;
        for plan in &mut self.instance_plans {
            let inner = plan
                .template_names
                .as_ref()
                .map(|names| names.instance_levels.clone())
                .unwrap_or_default();
            let parameters = action_parameters(plan, template_of(plan, &modules[&plan.target]));
            plan.reference.index = plan.parsed.index.clone();
            plan.reference.inner_indexed = inner.clone();
            plan.reference.parameters = parameters.clone();
            if let Some(reference) = self
                .instances_by_owner
                .get_mut(&plan.owner)
                .and_then(|instances| instances.get_mut(&plan.parsed.name))
            {
                reference.index = plan.parsed.index.clone();
                reference.inner_indexed = inner.clone();
                reference.parameters = parameters;
            }
            if !self.entry_parts.contains(&plan.owner) {
                continue;
            }
            let name = &plan.parsed.name;
            let levels = &mut self.names.instance_levels;
            levels.insert(name.clone(), plan.parsed.index.is_some());
            for (path, indexed) in inner {
                levels.insert(format!("{name}.{path}"), indexed);
            }
        }
    }
}

fn action_parameters(plan: &InstancePlan, template: &[Decl]) -> BTreeMap<String, Vec<String>> {
    let mut actions = BTreeMap::new();
    for declaration in template {
        let (DeclKind::Action(parameters, _) | DeclKind::Branch(parameters, _)) = &declaration.kind
        else {
            continue;
        };
        let Some(symbol) = plan.reference.members.get(&declaration.name) else {
            continue;
        };
        let indices = plan
            .template_names
            .as_ref()
            .and_then(|names| names.action_path(&declaration.name))
            .map_or(0, |path| path.indices().count());
        let names = parameters
            .iter()
            .skip(indices)
            .map(|parameter| authored_name(&parameter.name).to_string())
            .collect();
        actions.insert(symbol.generated.clone(), names);
    }
    actions
}
