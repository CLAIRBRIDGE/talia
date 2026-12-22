use super::*;
use crate::modules::assert_jobs::{add_mapped_assert_jobs, module_parameters};

impl FlattenContext<'_, '_> {
    pub(super) fn plan_instances(&mut self) -> Result<()> {
        self.find_instance_targets();
        let skipped = self.nested_owners_without_effect();
        for key in &self.loader.order {
            if skipped.contains(key) {
                continue;
            }
            let module = &self.loader.modules[key];
            let emitted = self.entry_parts.contains(key);
            for instance in &module.parsed.instances {
                reject_reserved_separator(&instance.name, &instance.span)?;
                self.names
                    .insert_instance(instance.name.clone(), instance.name_span.clone());
                let Some(use_decl) = module
                    .parsed
                    .uses
                    .iter()
                    .find(|use_decl| use_decl.namespace == instance.module)
                else {
                    return Err(instance
                        .span
                        .error(format!("unknown module {}", instance.module)));
                };
                let requested = import_target(
                    &use_decl.path,
                    module.source.package.as_deref(),
                    self.loader.provider,
                );
                let target = self
                    .loader
                    .aliases
                    .get(&requested)
                    .cloned()
                    .unwrap_or(requested);
                let target_module = &self.loader.modules[&target];
                let mut expanded = if target_module.source.builtin {
                    None
                } else {
                    if self.loader.corpus.is_none() {
                        self.loader.corpus = Some(
                            self.loader
                                .cache
                                .corpus(&self.loader.modules, &instance.span)?,
                        );
                    }
                    let suffix = format!(
                        "{}::{}",
                        self.loader.modules[self.entry].source.name, instance.name
                    );
                    let full = instance.mapped
                        || instance.index.is_some()
                        || !instance.arguments.is_empty()
                        || self.target_needs_full_template(&target);
                    let project = self.loader.cache.template(
                        self.loader.corpus.as_ref().expect("instance corpus"),
                        &target,
                        &suffix,
                        &instance.span,
                        full,
                        emitted,
                    )?;
                    Some(project)
                };
                let assert_jobs = add_mapped_assert_jobs(instance, expanded.as_mut())?;
                let template_declarations = expanded
                    .as_ref()
                    .map_or(target_module.parsed.declarations.as_slice(), |project| {
                        project.declarations.as_slice()
                    });
                if !template_declarations
                    .iter()
                    .any(|declaration| matches!(declaration.kind, DeclKind::State { .. }))
                {
                    return Err(instance
                        .span
                        .error(format!("{} has no state to instantiate", instance.module)));
                }
                #[cfg(test)]
                super::super::deferred::work::add(
                    super::super::deferred::work::DECLARATIONS_PLANNED,
                    template_declarations.len(),
                );
                let template_steps = if instance.mapped || instance.index.is_some() {
                    let template_names = expanded
                        .as_ref()
                        .map_or_else(NameTable::default, |project| project.names.clone());
                    crate::check::step_names(template_declarations, &template_names)
                } else {
                    BTreeSet::new()
                };
                let mut own = BTreeMap::new();
                let mut shared = BTreeSet::new();
                let mut states = BTreeSet::new();
                let mut actions = BTreeSet::new();
                let mut functions = BTreeSet::new();
                let mut updates = BTreeSet::new();
                let mut callables = BTreeSet::new();
                for declaration in template_declarations {
                    if matches!(
                        declaration.kind,
                        DeclKind::Param(_)
                            | DeclKind::Init(_)
                            | DeclKind::Step(_)
                            | DeclKind::Spec { .. }
                            | DeclKind::Scenario { .. }
                    ) {
                        continue;
                    }
                    let authored = expanded
                        .as_ref()
                        .map_or(declaration.name.as_str(), |project| {
                            project.names.display(&declaration.name)
                        });
                    let range_record = declaration.name.contains(MAPPED_RANGE_MARKER);
                    let shared_declaration = (type_declaration(declaration) && !range_record)
                        || expanded.as_ref().is_some_and(|project| {
                            project
                                .names
                                .qualified(&declaration.name)
                                .starts_with("talia.")
                        });
                    let generated = if shared_declaration {
                        expanded
                            .as_ref()
                            .and_then(|project| {
                                shared_template_symbol(&declaration.name, project, &self.names)
                            })
                            .or_else(|| {
                                self.symbols[&target]
                                    .get(&declaration.name)
                                    .map(|symbol| symbol.generated.clone())
                            })
                            .expect("loaded type declaration has an outer symbol")
                    } else {
                        format!("{}__{}", instance.name, declaration.name)
                    };
                    insert_symbol(
                        &mut own,
                        &declaration.name,
                        generated.clone(),
                        declaration.public,
                        &declaration.span,
                    )?;
                    if authored != declaration.name
                        && !declaration.name.ends_with(INDEXED_JOB_SUFFIX)
                    {
                        insert_symbol(
                            &mut own,
                            authored,
                            generated.clone(),
                            declaration.public,
                            &declaration.span,
                        )?;
                    }
                    if shared_declaration {
                        shared.insert(generated.clone());
                    } else {
                        self.names.insert(
                            generated.clone(),
                            format!("{}.{authored}", instance.name),
                            format!("{}.{authored}", instance.name),
                        );
                    }
                    if matches!(declaration.kind, DeclKind::State { .. }) {
                        states.insert(generated.clone());
                    }
                    if matches!(
                        declaration.kind,
                        DeclKind::Action(..) | DeclKind::Update(..) | DeclKind::Branch(..)
                    ) {
                        actions.insert(generated.clone());
                        if !shared_declaration {
                            self.names.record_action_path(
                                generated.clone(),
                                &instance.name,
                                instance.index.as_ref().map(|(index, _)| index.as_str()),
                                expanded.as_ref().and_then(|project| {
                                    project.names.action_path(&declaration.name)
                                }),
                                authored,
                            );
                        }
                        if let Some((index, _)) = &instance.index {
                            self.names.indexed_action_names.insert(
                                generated.clone(),
                                format!("{}[{index}].{authored}", instance.name),
                            );
                        }
                        if instance.mapped {
                            self.names.insert_action_predicate(generated.clone());
                        }
                    }
                    let inner_property = expanded.as_ref().is_some_and(|project| {
                        project.names.is_indexed_property(&declaration.name)
                            || project.names.is_mapped_property(&declaration.name)
                    });
                    if matches!(declaration.kind, DeclKind::Fn(..)) {
                        functions.insert(generated.clone());
                        if inner_property {
                            callables.insert(generated.clone());
                        }
                    }
                    if matches!(declaration.kind, DeclKind::Update(..)) {
                        updates.insert(generated.clone());
                    }
                    if matches!(declaration.kind, DeclKind::Property(..))
                        && (instance.mapped || instance.index.is_some())
                    {
                        callables.insert(generated.clone());
                        let step = template_steps.contains(&declaration.name);
                        let (mapped, indexed) = (instance.mapped, instance.index.is_some());
                        let names = &mut self.names;
                        match assert_jobs.get(&declaration.name) {
                            Some(job) => names.record_mapped_assert(&generated, job, step, emitted),
                            None => function_property(
                                names,
                                declaration,
                                &generated,
                                mapped,
                                indexed,
                                step,
                            ),
                        }
                    }
                    match &declaration.kind {
                        DeclKind::Enum(constructors) => {
                            for constructor in constructors {
                                let generated = expanded
                                    .as_ref()
                                    .and_then(|project| {
                                        shared_template_symbol(constructor, project, &self.names)
                                    })
                                    .or_else(|| {
                                        self.symbols[&target]
                                            .get(constructor)
                                            .map(|symbol| symbol.generated.clone())
                                    })
                                    .expect("loaded enum constructor has an outer symbol");
                                insert_symbol(
                                    &mut own,
                                    constructor,
                                    generated.clone(),
                                    declaration.public,
                                    &declaration.span,
                                )?;
                                shared.insert(generated);
                            }
                        }
                        DeclKind::Record { constructor, .. } if range_record => {
                            let generated = format!("Talia__{}__{constructor}", instance.name);
                            self.names.insert(
                                generated.clone(),
                                authored.to_string(),
                                authored.to_string(),
                            );
                            insert_symbol(
                                &mut own,
                                constructor,
                                generated,
                                declaration.public,
                                &declaration.span,
                            )?;
                        }
                        DeclKind::Record { constructor, .. }
                            if constructor != &declaration.name =>
                        {
                            let generated = expanded
                                .as_ref()
                                .and_then(|project| {
                                    shared_template_symbol(constructor, project, &self.names)
                                })
                                .or_else(|| {
                                    self.symbols[&target]
                                        .get(constructor)
                                        .map(|symbol| symbol.generated.clone())
                                })
                                .expect("loaded record constructor has an outer symbol");
                            insert_symbol(
                                &mut own,
                                constructor,
                                generated.clone(),
                                declaration.public,
                                &declaration.span,
                            )?;
                            shared.insert(generated);
                        }
                        DeclKind::Message(constructors) => {
                            for constructor in constructors {
                                if constructor.name == declaration.name {
                                    continue;
                                }
                                let generated = expanded
                                    .as_ref()
                                    .and_then(|project| {
                                        shared_template_symbol(
                                            &constructor.name,
                                            project,
                                            &self.names,
                                        )
                                    })
                                    .or_else(|| {
                                        self.symbols[&target]
                                            .get(&constructor.name)
                                            .map(|symbol| symbol.generated.clone())
                                    })
                                    .expect("loaded message constructor has an outer symbol");
                                insert_symbol(
                                    &mut own,
                                    &constructor.name,
                                    generated.clone(),
                                    declaration.public,
                                    &constructor.span,
                                )?;
                                shared.insert(generated);
                            }
                        }
                        _ => {}
                    }
                }
                let reference = InstanceRef {
                    module_parameters: module_parameters(template_declarations),
                    members: own.clone(),
                    shared,
                    states,
                    actions,
                    functions,
                    updates,
                    callables,
                    indexed: instance.index.is_some(),
                    mapped: instance.mapped,
                    external: module.source.package != target_module.source.package
                        || target_module.source.builtin,
                    ..Default::default()
                };
                if let Some(project) = &expanded {
                    let remap = |generated: &str| {
                        own.get(generated)
                            .map(|symbol| symbol.generated.clone())
                            .unwrap_or_else(|| generated.to_string())
                    };
                    self.names
                        .carry_mapped_asserts(&project.names, &remap, emitted);
                    for (property, frame) in &project.names.mapped_step_frames {
                        self.names
                            .mapped_step_frames
                            .insert(remap(property), remap(frame));
                    }
                    let indexed = instance.index.is_some();
                    let names = &mut self.names;
                    names.carry_indexed_jobs(&project.names, &instance.name, indexed, remap);
                    let (outer, inner) = (&mut *self.names, &project.names);
                    for (outer, inner) in [
                        (&mut outer.mapped_properties, &inner.mapped_properties),
                        (&mut outer.indexed_properties, &inner.indexed_properties),
                        (&mut outer.action_predicates, &inner.action_predicates),
                        (&mut outer.reach_functions, &inner.reach_functions),
                        (
                            &mut outer.indexed_temporal_functions,
                            &inner.indexed_temporal_functions,
                        ),
                    ] {
                        outer.extend(inner.iter().map(|name| remap(name)));
                    }
                    for (span, read) in &project.names.instance_arguments {
                        self.names
                            .instance_arguments
                            .push((span.clone(), read.iter().map(|name| remap(name)).collect()));
                    }
                    for (nested_name, nested) in
                        project.names.mapped_instances.iter().filter(|_| emitted)
                    {
                        let mut nested = nested.clone();
                        nested.indexed.insert(0, instance.index.is_some());
                        for (_, _, generated) in &mut nested.states {
                            *generated = remap(generated);
                        }
                        for (_, _, generated) in &mut nested.parameters {
                            *generated = remap(generated);
                        }
                        self.names
                            .mapped_instances
                            .insert(format!("{}.{}", instance.name, nested_name), nested);
                    }
                }
                if instance.mapped && emitted {
                    self.names.mapped_instances.insert(
                        instance.name.clone(),
                        MappedTraceInstance {
                            indexed: vec![instance.index.is_some()],
                            states: template_declarations
                                .iter()
                                .filter(|declaration| {
                                    matches!(declaration.kind, DeclKind::State { .. })
                                })
                                .map(|declaration| {
                                    let authored = expanded
                                        .as_ref()
                                        .map_or(declaration.name.as_str(), |project| {
                                            project.names.display(&declaration.name)
                                        });
                                    (
                                        authored.to_string(),
                                        declaration.name.clone(),
                                        format!("{}__{}", instance.name, declaration.name),
                                    )
                                })
                                .collect(),
                            parameters: template_declarations
                                .iter()
                                .filter_map(|declaration| match &declaration.kind {
                                    DeclKind::Param(Some(annotation))
                                        if annotation.name == "Type"
                                            && annotation.args.is_empty() =>
                                    {
                                        None
                                    }
                                    DeclKind::Param(_) => Some((
                                        declaration.name.clone(),
                                        declaration.name.clone(),
                                        format!(
                                            "{}__talia_refinement_param_{}",
                                            instance.name, declaration.name
                                        ),
                                    )),
                                    _ => None,
                                })
                                .collect(),
                            tla_declarations: template_declarations.to_vec().into(),
                            tla_names: expanded.as_ref().map_or_else(
                                || NameTable::identity(template_declarations),
                                |project| project.names.clone(),
                            ),
                            symmetry_mappings: Vec::new(),
                            symmetry_fairness: BTreeMap::new(),
                        },
                    );
                }
                if self
                    .instances_by_owner
                    .entry(key.clone())
                    .or_default()
                    .insert(instance.name.clone(), reference.clone())
                    .is_some()
                {
                    return Err(instance
                        .span
                        .error(format!("duplicate instance {}", instance.name)));
                }
                let deferred = emitted
                    && self.loader.cache.defer_instances()
                    && !instance.mapped
                    && instance.index.is_none()
                    && instance.arguments.is_empty()
                    && !self.target_needs_full_template(&target);
                let template_sources = expanded
                    .as_ref()
                    .map(|project| {
                        project
                            .sources
                            .iter()
                            .map(|source| source.name.clone())
                            .collect()
                    })
                    .unwrap_or_default();
                let (template_declarations, template_bodies, template_names) = match expanded {
                    Some(TemplateProject { project, bodies }) => (
                        Some(project.declarations),
                        deferred.then_some(bodies),
                        Some(project.names),
                    ),
                    None => (None, None, None),
                };
                self.instance_plans.push(InstancePlan {
                    owner: key.clone(),
                    target,
                    parsed: instance.clone(),
                    symbols: own,
                    reference,
                    template_declarations,
                    template_bodies,
                    template_names,
                    template_sources,
                });
            }
        }
        Ok(())
    }
}
