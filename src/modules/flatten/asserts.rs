use super::*;

impl FlattenContext<'_, '_> {
    pub(super) fn plan_asserts(&mut self) {
        for plan in &mut self.instance_plans {
            if plan.parsed.mapped {
                continue;
            }
            let instance = &plan.parsed.name;
            let template = match &plan.template_names {
                Some(names) => names.assert_labels(),
                None => action_asserts(&self.loader.modules[&plan.target].parsed.declarations)
                    .into_iter()
                    .map(|name| (name.clone(), name))
                    .collect(),
            };
            let emitted = self.entry_parts.contains(&plan.owner);
            let index = if plan.parsed.index.is_some() {
                "[]"
            } else {
                ""
            };
            let mut members = Vec::new();
            for (name, label) in template {
                let generated = format!("{instance}__{name}");
                let symbol = |generated: String| Symbol {
                    generated,
                    public: true,
                    span: plan.parsed.span.clone(),
                };
                plan.symbols
                    .insert(assert_key(&name), symbol(assert_key(&generated)));
                let member = label.replace("[]", "");
                if !plan.reference.members.contains_key(&member) {
                    members.push((member.clone(), symbol(generated.clone())));
                }
                if emitted {
                    let display = format!("{instance}.{member}");
                    self.names
                        .insert(generated.clone(), display.clone(), display);
                    self.names
                        .assertions
                        .insert(generated, format!("{instance}{index}.{label}"));
                }
            }
            if let Some(reference) = self
                .instances_by_owner
                .get_mut(&plan.owner)
                .and_then(|instances| instances.get_mut(instance))
            {
                reference.members.extend(members.iter().cloned());
            }
            plan.reference.members.extend(members);
        }
    }
}
