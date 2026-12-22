use super::*;

pub(super) fn rewrite_declaration(declaration: Decl, environment: &Environment) -> Result<Decl> {
    rewrite_declaration_configured(
        declaration,
        environment,
        &BTreeMap::new(),
        &BTreeMap::new(),
        None,
        &IndexLift::default(),
    )
}

pub(super) fn collect_function_type_variables(syntax: &TypeSyntax, output: &mut BTreeSet<String>) {
    if !syntax.name.contains('.')
        && syntax.args.is_empty()
        && syntax
            .name
            .starts_with(|character: char| character.is_ascii_lowercase())
    {
        output.insert(syntax.name.clone());
    }
    for argument in &syntax.args {
        collect_function_type_variables(argument, output);
    }
}

pub(super) fn rewrite_declaration_configured(
    mut declaration: Decl,
    environment: &Environment,
    values: &BTreeMap<String, Expr>,
    types: &BTreeMap<String, TypeSyntax>,
    current_index: Option<String>,
    lift: &IndexLift,
) -> Result<Decl> {
    let original_name = declaration.name.clone();
    if !matches!(declaration.kind, DeclKind::Init(_) | DeclKind::Step(_)) {
        declaration.name = environment.globals[&original_name].generated.clone();
    }
    let mut type_variables = declaration
        .type_parameters
        .iter()
        .map(|parameter| parameter.name.clone())
        .collect::<BTreeSet<_>>();
    if let DeclKind::Fn(function) = &declaration.kind {
        for annotation in function
            .parameters
            .iter()
            .filter_map(|parameter| parameter.annotation.as_ref())
            .chain(function.result.iter())
        {
            collect_function_type_variables(annotation, &mut type_variables);
        }
    }
    let mut rewrite = Rewriter {
        environment,
        locals: LocalNames::default(),
        type_variables,
        values,
        types,
        current_index,
        lift,
        write_target: false,
        initial_write: false,
        fairness_target: false,
        value_names: None,
    };
    match &mut declaration.kind {
        DeclKind::Enum(constructors) => {
            for constructor in constructors {
                *constructor = environment.globals[constructor].generated.clone();
            }
        }
        DeclKind::Record {
            constructor,
            fields,
        } => {
            *constructor = environment.globals[constructor].generated.clone();
            rewrite.params(fields)?;
        }
        DeclKind::Message(constructors) => {
            for constructor in constructors {
                constructor.name = environment.globals[&constructor.name].generated.clone();
                rewrite.params(&mut constructor.fields)?;
            }
        }
        DeclKind::Param(annotation) => rewrite.optional_type(annotation)?,
        DeclKind::Const(value, annotation) => {
            rewrite.optional_type(annotation)?;
            rewrite.expr(value)?;
        }
        DeclKind::Derived(value) => rewrite.expr(value)?,
        DeclKind::State { domain, annotation } => {
            if let Some(domain) = domain {
                rewrite.expr(domain)?;
            }
            rewrite.optional_type(annotation)?;
        }
        DeclKind::Init(body) => {
            rewrite.initial_write = true;
            rewrite.statements(body)?;
            rewrite.initial_write = false;
        }
        DeclKind::Step(body) => rewrite.statements(body)?,
        DeclKind::Fn(function) => {
            rewrite.params(&mut function.parameters)?;
            rewrite.optional_type(&mut function.result)?;
            rewrite.with_params(&mut function.parameters, |rewrite| {
                if let Some(value) = &mut function.requires {
                    rewrite.expr(value)?;
                }
                if let Some(value) = &mut function.decreases {
                    rewrite.expr(value)?;
                }
                rewrite.block(&mut function.body)
            })?;
        }
        DeclKind::Action(parameters, body)
        | DeclKind::Update(parameters, body)
        | DeclKind::Branch(parameters, body) => {
            rewrite.params(parameters)?;
            rewrite.with_params(parameters, |rewrite| rewrite.statements(body))?;
        }
        DeclKind::Property(_, block) | DeclKind::Assume(block) => rewrite.block(block)?,
        DeclKind::Spec {
            alias: _,
            body,
            fairness,
            refinements: _,
            symmetry,
            runs,
            constraints,
            action_constraints,
            view,
            checks,
        } => {
            if let Some(body) = body {
                rewrite.block(body)?;
            }
            for clause in fairness {
                if let Some(name) = Rewriter::called_name(&clause.target) {
                    rewrite.hidden_name(name, &clause.target.span, || {
                        format!("unknown name {name}")
                    })?;
                }
                rewrite.invoked_star_name(&mut clause.target);
                rewrite.fairness_target = true;
                let result = rewrite.expr(&mut clause.target);
                rewrite.fairness_target = false;
                result?;
                if let Some(variables) = &mut clause.variables {
                    for variable in variables {
                        rewrite.hidden_spanned(variable, "state")?;
                        rewrite.global_name(&mut variable.name);
                    }
                }
            }
            if let Some(clause) = symmetry {
                for set in &mut clause.sets {
                    rewrite.hidden_spanned(set, "symmetric set")?;
                    rewrite.global_name(&mut set.name);
                }
            }
            for run in runs {
                for scenario in &mut run.scenarios {
                    rewrite.hidden_spanned(scenario, "scenario")?;
                    rewrite.global_name(&mut scenario.name);
                }
            }
            for target in constraints
                .iter_mut()
                .map(|clause| &mut clause.target)
                .chain(view.iter_mut().map(|clause| &mut clause.target))
            {
                rewrite.hidden_spanned(target, "derived")?;
                rewrite.qualified_name(&mut target.name, &target.span)?;
            }
            for clause in action_constraints {
                rewrite.expr(&mut clause.value)?;
            }
            for clause in checks {
                for property in &mut clause.properties {
                    rewrite.hidden_spanned(property, "property")?;
                    rewrite.qualified_name(&mut property.name, &property.span)?;
                }
            }
        }
        DeclKind::Scenario { spec, values } => {
            if let Some(spec) = spec {
                rewrite.hidden_name(spec, &declaration.span, || format!("unknown spec {spec}"))?;
                rewrite.global_name(spec);
            }
            for (name, value) in values {
                rewrite.hidden_name(name, &value.span, || {
                    format!("scenario may bind only declared parameters: {name}")
                })?;
                rewrite.qualified_name(name, &value.span)?;
                rewrite.expr(value)?;
            }
        }
    }
    let of_spec = matches!(declaration.kind, DeclKind::Spec { .. });
    for expectation in &mut declaration.expectations {
        for (target, span) in expectation
            .targets
            .iter_mut()
            .zip(&expectation.target_spans)
        {
            rewrite.hidden_name(target, &expectation.span, || {
                let kind = if of_spec {
                    "property"
                } else {
                    "spec/scenario target"
                };
                format!("unknown {kind} {target}")
            })?;
            rewrite.qualified_name(target, span)?;
        }
    }
    for allowance in &mut declaration.allowances {
        rewrite.global_name(&mut allowance.value);
    }
    Ok(declaration)
}

pub(super) struct Rewriter<'a> {
    pub(super) environment: &'a Environment<'a>,
    pub(super) locals: LocalNames,
    pub(super) type_variables: BTreeSet<String>,
    pub(super) values: &'a BTreeMap<String, Expr>,
    pub(super) types: &'a BTreeMap<String, TypeSyntax>,
    pub(super) current_index: Option<String>,
    pub(super) lift: &'a IndexLift,
    pub(super) write_target: bool,
    pub(super) initial_write: bool,
    pub(super) fairness_target: bool,
    pub(super) value_names: Option<BTreeSet<String>>,
}

impl Rewriter<'_> {
    pub(super) fn local_name(&mut self, name: &str) -> Option<String> {
        if self.values.is_empty() || self.current_index.as_deref() == Some(name) {
            return None;
        }
        let values = self.values;
        let read = self
            .value_names
            .get_or_insert_with(|| value_names(values.values()));
        if !read.contains(name) {
            return None;
        }
        (1..)
            .map(|count| generated_names::local(name, count))
            .find(|local| !read.contains(local))
    }

    pub(super) fn bind(&mut self, name: &mut String) {
        self.locals.insert(name.clone());
        if let Some(local) = self.local_name(name) {
            *name = local;
        }
    }
}
