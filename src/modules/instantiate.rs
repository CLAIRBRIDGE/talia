use super::*;

impl InstancePlan {
    pub(super) fn template_scope(&self) -> BTreeMap<String, Symbol> {
        let Some(declarations) = &self.template_declarations else {
            return self.symbols.clone();
        };
        let mut declared = BTreeSet::new();
        for declaration in declarations {
            declared.insert(declaration.name.as_str());
            match &declaration.kind {
                DeclKind::Enum(constructors) => {
                    declared.extend(constructors.iter().map(String::as_str));
                }
                DeclKind::Record { constructor, .. } => {
                    declared.insert(constructor.as_str());
                }
                DeclKind::Message(constructors) => {
                    declared.extend(constructors.iter().map(|item| item.name.as_str()));
                }
                _ => {}
            }
        }
        self.symbols
            .iter()
            .filter(|(name, _)| declared.contains(name.as_str()) || name.starts_with(ASSERT_KEY))
            .map(|(name, symbol)| (name.clone(), symbol.clone()))
            .collect()
    }
}

pub(super) fn instantiate(
    plan: &InstancePlan,
    target: &ModuleData,
    modules: &BTreeMap<String, ModuleData>,
    aliases: &BTreeMap<String, String>,
    symbols: &BTreeMap<String, BTreeMap<String, Symbol>>,
    owner_environment: &Environment,
    names: &mut NameTable,
) -> Result<Vec<DeferredDecl>> {
    let template_declarations = plan
        .template_declarations
        .as_deref()
        .unwrap_or(&target.parsed.declarations);
    let parameters = template_declarations
        .iter()
        .filter_map(|declaration| {
            if let DeclKind::Param(annotation) = &declaration.kind {
                Some((
                    declaration.name.clone(),
                    annotation.clone(),
                    declaration.span.clone(),
                ))
            } else {
                None
            }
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
        if !parameters.iter().any(|(parameter, _, _)| parameter == name) {
            return Err(plan
                .parsed
                .span
                .error(format!("{} has no parameter {name}", plan.parsed.module)));
        }
    }
    for (name, _, _) in &parameters {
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
    let mut values = BTreeMap::new();
    let mut types = BTreeMap::new();
    for (name, annotation, _) in parameters {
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
    let index_type = match &plan.parsed.index {
        Some((_, domain)) => lifted_index_type(domain, &modules[&plan.owner], &mut owner_rewriter)?,
        None => None,
    };
    let authored_index = index_name;
    let index_name = authored_index
        .as_ref()
        .map(|index| lifted_index_name(index, template_declarations, values.values()));
    if let (Some(index), Some(lifted)) = (&authored_index, &index_name)
        && index != lifted
    {
        for value in values.values_mut() {
            rename_index(value, index, lifted);
        }
    }
    let dependencies = module_type_dependencies(target);
    let replacements = module_type_replacements(dependencies, &symbols[&plan.target], &types);
    types.extend(replacements);

    let mut environment = environment(target, modules, aliases, symbols)?;
    let scope = plan.template_scope();
    if plan.template_declarations.is_some() {
        environment.globals = SymbolScope::new();
        environment.star_built_ins.clear();
    }
    for (name, symbol) in &scope {
        environment.globals.insert(name.clone(), symbol.clone());
    }
    if let Some(bodies) = &plan.template_bodies {
        let eligible = bodies
            .iter()
            .filter(|body| {
                let declaration = body.header();
                !matches!(
                    declaration.kind,
                    DeclKind::Param(_)
                        | DeclKind::Step(_)
                        | DeclKind::Spec { .. }
                        | DeclKind::Scenario { .. }
                        | DeclKind::Enum(_)
                        | DeclKind::Message(_)
                ) && (!matches!(declaration.kind, DeclKind::Record { .. })
                    || declaration.name.contains(MAPPED_RANGE_MARKER))
                    && !plan
                        .symbols
                        .get(&declaration.name)
                        .is_some_and(|symbol| plan.reference.shared.contains(&symbol.generated))
            })
            .cloned()
            .collect::<Vec<_>>();
        return DeferredDecl::rewrite_all(&eligible, &scope, &values, &types);
    }
    let lift = lifted_names(plan, template_declarations);
    let mut indexed_inner_domains = BTreeMap::new();
    let mut declarations = Vec::new();
    let mut source_declarations = if plan.template_declarations.is_some() {
        template_declarations.to_vec()
    } else {
        let mut parsed = target.parsed.clone();
        source_spans::module(&mut parsed, &mut |span| {
            span.file = format!("{}[{}]", target.source.name, plan.parsed.name);
        });
        parsed.declarations
    };
    frame_step_invariants(&mut source_declarations, plan.template_names.as_ref())?;
    for mut declaration in source_declarations {
        if matches!(
            declaration.kind,
            DeclKind::Param(_)
                | DeclKind::Step(_)
                | DeclKind::Spec { .. }
                | DeclKind::Scenario { .. }
                | DeclKind::Enum(_)
                | DeclKind::Message(_)
        ) || (matches!(declaration.kind, DeclKind::Record { .. })
            && !declaration.name.contains(MAPPED_RANGE_MARKER))
            || plan
                .symbols
                .get(&declaration.name)
                .is_some_and(|symbol| plan.reference.shared.contains(&symbol.generated))
        {
            continue;
        }
        let mut current_index = None;
        let original_name = declaration.name.clone();
        let nested = nested_refinement_property(plan, &declaration);
        if let Some(index) = &index_name {
            match &mut declaration.kind {
                DeclKind::Property(..) if nested => current_index = Some(index.clone()),
                DeclKind::State { domain, annotation } => {
                    if let Some(mut inner_domain) = domain.take() {
                        let key_type = domain_element_type(Some(&inner_domain), target);
                        let mut rewrite = Rewriter {
                            environment: &environment,
                            locals: LocalNames::default(),
                            type_variables: BTreeSet::new(),
                            values: &values,
                            types: &types,
                            current_index: None,
                            lift: &IndexLift::default(),
                            write_target: false,
                            initial_write: false,
                            fairness_target: false,
                            value_names: None,
                        };
                        rewrite.expr(&mut inner_domain)?;
                        indexed_inner_domains
                            .insert(plan.symbols[&original_name].generated.clone(), inner_domain);
                        if let Some(key) = key_type
                            && let Some(value) = annotation.take()
                        {
                            *annotation = Some(TypeSyntax {
                                name: "Map".into(),
                                args: vec![key, value],
                                range: None,
                                span: declaration.span.clone(),
                            });
                        }
                    }
                }
                DeclKind::Action(parameters, _)
                | DeclKind::Update(parameters, _)
                | DeclKind::Branch(parameters, _) => {
                    parameters.insert(
                        0,
                        Param {
                            name: index.clone(),
                            annotation: None,
                            span: plan.parsed.span.clone(),
                        },
                    );
                    current_index = Some(index.clone());
                    if let Some(symbol) = plan.symbols.get(&original_name) {
                        names.record_lifted_index(&symbol.generated, index);
                    }
                }
                DeclKind::Fn(function) => {
                    function.parameters.insert(
                        0,
                        Param {
                            name: index.clone(),
                            annotation: None,
                            span: plan.parsed.span.clone(),
                        },
                    );
                    current_index = Some(index.clone());
                }
                DeclKind::Derived(_) | DeclKind::Assume(_) => current_index = Some(index.clone()),
                DeclKind::Property(_, body) => {
                    declaration.kind = DeclKind::Fn(Function {
                        parameters: vec![Param {
                            name: index.clone(),
                            annotation: None,
                            span: plan.parsed.span.clone(),
                        }],
                        result: Some(TypeSyntax {
                            name: "Bool".into(),
                            args: Vec::new(),
                            range: None,
                            span: declaration.span.clone(),
                        }),
                        requires: None,
                        decreases: None,
                        body: body.clone(),
                    });
                    current_index = Some(index.clone());
                }
                _ => {}
            }
        }
        let mut declaration = rewrite_declaration_configured(
            declaration,
            &environment,
            &values,
            &types,
            current_index,
            &lift,
        )?;
        if let DeclKind::State { domain, .. } = &mut declaration.kind
            && index_domain.is_some()
        {
            *domain = index_domain.clone();
        }
        if let (Some(index), Some(syntax)) = (&index_name, &index_type) {
            type_index_parameter(&mut declaration, index, syntax);
        }
        if index_name.is_some()
            && let DeclKind::Init(statements) = &mut declaration.kind
        {
            make_indexed_init_uniform(
                statements,
                &lift.reads,
                &indexed_inner_domains,
                index_name.as_ref().unwrap(),
                index_domain.as_ref().unwrap(),
            );
        }
        if let (Some(index), Some(domain)) = (&index_name, &index_domain) {
            lift_declaration(&mut declaration, index, domain, nested);
        }
        declarations.push(declaration);
    }
    if let (Some(index), Some(domain)) = (&index_name, &index_domain) {
        let jobs = indexed_jobs(plan, template_declarations, index, domain, names);
        declarations.extend(jobs);
    }
    Ok(declarations
        .into_iter()
        .map(|declaration| {
            let mut body = DeferredDecl::new(declaration);
            body.instance_init = matches!(body.header().kind, DeclKind::Init(_));
            body
        })
        .collect())
}

pub(super) fn make_indexed_init_uniform(
    statements: &mut [Stmt],
    states: &BTreeSet<String>,
    inner_domains: &BTreeMap<String, Expr>,
    index: &str,
    domain: &Expr,
) {
    for statement in statements {
        match &mut statement.kind {
            StmtKind::Init(update) => {
                if let ExprKind::Name(name) = &update.target.kind
                    && states.contains(name)
                {
                    if update.uniform
                        && let Some(domain) = inner_domains.get(name)
                    {
                        let value = update.value.clone();
                        update.value = Expr {
                            kind: ExprKind::Map {
                                binders: vec![Binder {
                                    name: "$instance_key".into(),
                                    span: update.span.clone(),
                                    pattern: None,
                                    domain: domain.clone(),
                                }],
                                value: Box::new(Block {
                                    bindings: Vec::new(),
                                    value,
                                    span: update.span.clone(),
                                }),
                            },
                            span: update.span.generated("uniform-key"),
                        };
                    }
                    let value = update.value.clone();
                    let span = uniform_index_key(&update.span, &value);
                    update.value = Expr {
                        kind: ExprKind::Map {
                            binders: vec![Binder {
                                name: index.to_string(),
                                span: update.span.clone(),
                                pattern: None,
                                domain: domain.clone(),
                            }],
                            value: Box::new(Block {
                                bindings: Vec::new(),
                                value,
                                span: update.span.clone(),
                            }),
                        },
                        span,
                    };
                    update.uniform = false;
                }
            }
            StmtKind::Choose { body, .. } | StmtKind::Inline(body) => {
                make_indexed_init_uniform(body, states, inner_domains, index, domain)
            }
            _ => {}
        }
    }
}

fn uniform_index_key(statement: &Span, value: &Expr) -> Span {
    if let ExprKind::Map { value: inner, .. } = &value.kind
        && value.span == uniform_index_key(statement, &inner.value)
    {
        return value.span.generated("uniform-index");
    }
    statement.generated("uniform-index")
}
