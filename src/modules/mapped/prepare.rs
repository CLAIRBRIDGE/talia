use super::*;

impl<'a> MappedContext<'a> {
    pub(super) fn prepare(
        plan: &'a InstancePlan,
        target: &'a ModuleData,
        modules: &BTreeMap<String, ModuleData>,
        aliases: &BTreeMap<String, String>,
        symbols: &'a BTreeMap<String, BTreeMap<String, Symbol>>,
        owner_environment: &Environment,
        names: &'a mut NameTable,
    ) -> Result<(Self, BTreeMap<String, Expr>)> {
        let template_declarations = plan
            .template_declarations
            .as_deref()
            .unwrap_or(&target.parsed.declarations);
        let parameters = template_declarations
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                DeclKind::Param(annotation) => Some((declaration.name.clone(), annotation.clone())),
                _ => None,
            })
            .collect::<Vec<_>>();
        let mut supplied = BTreeMap::new();
        for (name, value) in &plan.parsed.arguments {
            if supplied.insert(name.clone(), value.clone()).is_some() {
                return Err(value
                    .span
                    .error(format!("instance parameter {name} is bound twice")));
            }
        }
        for name in supplied.keys() {
            if !parameters.iter().any(|(parameter, _)| parameter == name) {
                return Err(plan
                    .parsed
                    .span
                    .error(format!("{} has no parameter {name}", plan.parsed.module)));
            }
        }
        for (name, _) in &parameters {
            if !supplied.contains_key(name) {
                return Err(plan.parsed.span.error(format!(
                    "instance {} must bind parameter {name}",
                    plan.parsed.name
                )));
            }
        }

        let index_name = plan.parsed.index.as_ref().map(|(name, _)| name.clone());
        let mut owner_rewriter = Rewriter {
            environment: owner_environment,
            locals: LocalNames::default(),
            type_variables: BTreeSet::new(),
            values: &BTreeMap::new(),
            types: &BTreeMap::new(),
            current_index: None,
            lift: &IndexLift::default(),
            write_target: false,
            initial_write: false,
            fairness_target: false,
            value_names: None,
        };
        let index_domain = if let Some((_, domain)) = &plan.parsed.index {
            if !finite_instance_domain(domain, &modules[&plan.owner]) {
                return Err(domain
                    .span
                    .error("indexed instance domain must be a finite param set, enum, or range"));
            }
            let mut domain = domain.clone();
            owner_rewriter.expr(&mut domain)?;
            Some(domain)
        } else {
            None
        };
        owner_rewriter.locals.extend(index_name.iter().cloned());
        let index_type = match &plan.parsed.index {
            Some((_, domain)) => {
                lifted_index_type(domain, &modules[&plan.owner], &mut owner_rewriter)?
            }
            None => None,
        };
        let mut values = BTreeMap::new();
        let mut types = BTreeMap::new();
        for (name, annotation) in parameters {
            let mut value = supplied.remove(&name).unwrap();
            owner_rewriter.expr(&mut value)?;
            if annotation
                .as_ref()
                .is_some_and(|annotation| annotation.name == "Type" && annotation.args.is_empty())
            {
                types.insert(name, expression_type(&value)?);
            } else {
                values.insert(name, value);
            }
        }
        names.record_instance_arguments(values.values(), index_name.as_deref());
        let dependencies = module_type_dependencies(target);
        let replacements = module_type_replacements(dependencies, &symbols[&plan.target], &types);
        types.extend(replacements);

        let state_names = template_declarations
            .iter()
            .filter(|&declaration| matches!(declaration.kind, DeclKind::State { .. }))
            .map(|declaration| declaration.name.clone())
            .collect::<BTreeSet<_>>();
        let state_domains = template_declarations
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                DeclKind::State {
                    domain: Some(domain),
                    ..
                } => Some((declaration.name.clone(), domain.clone())),
                _ => None,
            })
            .collect::<BTreeMap<_, _>>();
        let update_templates = template_declarations
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                DeclKind::Update(parameters, statements) => Some((
                    declaration.name.clone(),
                    (parameters.clone(), statements.clone()),
                )),
                _ => None,
            })
            .collect::<UpdateTemplates>();
        let mut explicit = BTreeMap::new();
        for (name, expression) in &plan.parsed.mappings {
            let resolved = state_names.iter().find(|state| {
                *state == name
                    || plan
                        .template_names
                        .as_ref()
                        .is_some_and(|names| names.display(state) == name)
            });
            let Some(resolved) = resolved else {
                return Err(expression.span.error(format!(
                    "{} has no state {name}; map one of: {}",
                    plan.parsed.module,
                    state_names
                        .iter()
                        .map(|state| plan
                            .template_names
                            .as_ref()
                            .map_or(state.as_str(), |names| names.display(state)))
                        .collect::<Vec<_>>()
                        .join(", ")
                )));
            };
            if explicit
                .insert(resolved.clone(), expression.clone())
                .is_some()
            {
                return Err(expression
                    .span
                    .error(format!("mapped state {name} is written twice")));
            }
        }
        let mut mappings = BTreeMap::new();
        for state in &state_names {
            let authored = plan
                .template_names
                .as_ref()
                .map_or(state.as_str(), |names| names.display(state));
            let mut expression = if let Some(expression) = explicit.remove(state) {
                expression
            } else if !authored.contains('.') && owner_environment.globals.contains_key(authored) {
                Expr {
                    kind: ExprKind::Name(authored.into()),
                    span: plan.parsed.span.clone(),
                }
            } else {
                return Err(plan.parsed.span.error(format!(
                    "mapped instance {} must map state {authored}; write {authored} = <expression>",
                    plan.parsed.name
                )));
            };
            owner_rewriter.expr(&mut expression)?;
            mappings.insert(state.clone(), expression);
        }
        names
            .mapped_instances
            .get_mut(&plan.parsed.name)
            .expect("mapped instance metadata")
            .symmetry_mappings
            .extend(mappings.values().cloned());

        let mut environment = if plan.template_declarations.is_some() {
            Environment {
                globals: template_declarations
                    .iter()
                    .filter_map(|declaration| {
                        plan.symbols.get(&declaration.name).map(|symbol| {
                            (
                                declaration.name.clone(),
                                Symbol {
                                    generated: symbol.generated.clone(),
                                    public: declaration.public,
                                    span: declaration.span.clone(),
                                },
                            )
                        })
                    })
                    .collect(),
                namespaces: BTreeMap::new(),
                instances: BTreeMap::new(),
                hidden: None,
                star_built_ins: BTreeMap::new(),
            }
        } else {
            environment(target, modules, aliases, symbols)?
        };
        for (name, symbol) in plan.template_scope() {
            environment.globals.insert(name, symbol);
        }
        {
            let mut metadata_declarations = template_declarations.to_vec();
            let mut referenced = BTreeSet::new();
            for syntax in types.values() {
                referenced_type_names(syntax, &mut referenced);
            }
            let present = template_declarations
                .iter()
                .filter(|declaration| type_declaration(declaration))
                .filter_map(|declaration| plan.symbols.get(&declaration.name))
                .map(|symbol| symbol.generated.clone())
                .collect::<BTreeSet<_>>();
            for (key, module) in modules {
                let needed = module.parsed.declarations.iter().filter(|declaration| {
                    type_declaration(declaration)
                        && symbols[key].get(&declaration.name).is_some_and(|symbol| {
                            referenced.contains(&symbol.generated)
                                && !present.contains(&symbol.generated)
                        })
                });
                let module_environment =
                    crate::modules::environment(module, modules, aliases, symbols)?;
                for declaration in needed.cloned() {
                    metadata_declarations
                        .push(rewrite_declaration(declaration, &module_environment)?);
                }
            }

            let mut globals = BTreeMap::new();
            for declaration in &metadata_declarations {
                let mut insert = |name: &str, span: &Span| {
                    globals.insert(
                        name.to_string(),
                        Symbol {
                            generated: name.to_string(),
                            public: declaration.public,
                            span: span.clone(),
                        },
                    );
                };
                insert(&declaration.name, &declaration.span);
                match &declaration.kind {
                    DeclKind::Enum(constructors) => {
                        for constructor in constructors {
                            insert(constructor, &declaration.span);
                        }
                    }
                    DeclKind::Record { constructor, .. } => insert(constructor, &declaration.span),
                    DeclKind::Message(constructors) => {
                        for constructor in constructors {
                            insert(&constructor.name, &constructor.span);
                        }
                    }
                    _ => {}
                }
            }
            for declaration in template_declarations
                .iter()
                .filter(|declaration| type_declaration(declaration))
            {
                let mut share = |name: &str| {
                    if let Some(symbol) = plan.symbols.get(name) {
                        globals.insert(name.to_string(), symbol.clone());
                    }
                };
                share(&declaration.name);
                match &declaration.kind {
                    DeclKind::Enum(constructors) => {
                        for constructor in constructors {
                            share(constructor);
                        }
                    }
                    DeclKind::Record { constructor, .. } => share(constructor),
                    DeclKind::Message(constructors) => {
                        for constructor in constructors {
                            share(&constructor.name);
                        }
                    }
                    _ => unreachable!(),
                }
            }
            let alone_globals = globals.clone();
            let alone_declarations = metadata_declarations.clone();
            let metadata_environment = Environment {
                globals: globals.into(),
                namespaces: BTreeMap::new(),
                instances: BTreeMap::new(),
                hidden: None,
                star_built_ins: BTreeMap::new(),
            };
            let specialized = metadata_declarations
                .into_iter()
                .filter(|declaration| {
                    !matches!(
                        &declaration.kind,
                        DeclKind::Param(Some(annotation))
                            if annotation.name == "Type" && annotation.args.is_empty()
                    )
                })
                .map(|declaration| {
                    rewrite_declaration_configured(
                        declaration,
                        &metadata_environment,
                        &BTreeMap::new(),
                        &types,
                        None,
                        &IndexLift::default(),
                    )
                })
                .collect::<Result<Vec<_>>>()?;
            let mut metadata_names = names.without_mapped_instances();
            if let Some(template_names) = &plan.template_names {
                metadata_names.include_generated_names(template_names);
            }
            check_alone(
                plan,
                alone_declarations,
                alone_globals,
                &types,
                &metadata_names,
            )?;
            let mapped = names
                .mapped_instances
                .get_mut(&plan.parsed.name)
                .expect("mapped instance metadata");
            mapped.tla_declarations = specialized.into();
            mapped.tla_names = metadata_names;
        }
        let mut lift = lifted_names(plan, template_declarations);
        lift.relations = mapped_relations(plan);
        lift.enabled = plan.reference.enabled.clone();
        let parameter_values = values.clone();
        let lifted_index = index_name
            .as_ref()
            .map(|index| lifted_index_name(index, template_declarations, values.values()));
        let mut substitutions = values;
        if let (Some(index), Some(lifted)) = (&index_name, &lifted_index)
            && index != lifted
        {
            for value in substitutions.values_mut() {
                rename_index(value, index, lifted);
            }
        }
        substitutions.extend(mappings.iter().map(|(state, mapping)| {
            let generated_span = |label: &str| Span {
                start: mapping.span.end,
                ..mapping
                    .span
                    .generated(format_args!("mapped:{state}:{label}"))
            };
            let mut value = Expr {
                kind: ExprKind::Name(plan.symbols[state].generated.clone()),
                span: generated_span("value"),
            };
            if let Some(index) = &lifted_index {
                value = Expr {
                    kind: ExprKind::Index(
                        Box::new(value),
                        Box::new(Expr {
                            kind: ExprKind::Name(index.clone()),
                            span: generated_span("index"),
                        }),
                    ),
                    span: generated_span("indexed"),
                };
            }
            (state.clone(), value)
        }));
        let declarations = Vec::new();
        Ok((
            Self {
                plan,
                names,
                template_declarations,
                index_name: lifted_index,
                owner_index: index_name,
                index_domain,
                index_type,
                types,
                state_names,
                state_domains,
                update_templates,
                mappings,
                environment,
                lift,
                substitutions,
                declarations,
            },
            parameter_values,
        ))
    }
}
