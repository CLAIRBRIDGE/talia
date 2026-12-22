use super::*;

pub(super) fn rewrite_declaration(
    declaration: &mut Decl,
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    type_names: &TypeNames,
    constructor_names: &ConstructorNames,
) -> Result<()> {
    match &mut declaration.kind {
        DeclKind::Record { fields, .. } => {
            rewrite_parameters(fields, checked, generic, type_names)?
        }
        DeclKind::Message(constructors) => {
            for constructor in constructors {
                rewrite_parameters(&mut constructor.fields, checked, generic, type_names)?;
            }
        }
        DeclKind::Param(annotation) => {
            rewrite_optional_type(annotation, checked, generic, type_names)?
        }
        DeclKind::Const(value, annotation) => {
            rewrite_optional_type(annotation, checked, generic, type_names)?;
            rewrite_expr(value, checked, generic, type_names, constructor_names)?;
        }
        DeclKind::Derived(value) => {
            rewrite_expr(value, checked, generic, type_names, constructor_names)?
        }
        DeclKind::State { domain, annotation } => {
            if let Some(domain) = domain {
                rewrite_expr(domain, checked, generic, type_names, constructor_names)?;
            }
            rewrite_optional_type(annotation, checked, generic, type_names)?;
        }
        DeclKind::Fn(function) => {
            rewrite_parameters(&mut function.parameters, checked, generic, type_names)?;
            rewrite_optional_type(&mut function.result, checked, generic, type_names)?;
            if let Some(value) = &mut function.requires {
                rewrite_expr(value, checked, generic, type_names, constructor_names)?;
            }
            if let Some(value) = &mut function.decreases {
                rewrite_expr(value, checked, generic, type_names, constructor_names)?;
            }
            rewrite_block(
                &mut function.body,
                checked,
                generic,
                type_names,
                constructor_names,
            )?;
        }
        DeclKind::Action(parameters, body)
        | DeclKind::Update(parameters, body)
        | DeclKind::Branch(parameters, body) => {
            rewrite_parameters(parameters, checked, generic, type_names)?;
            rewrite_statements(body, checked, generic, type_names, constructor_names)?;
        }
        DeclKind::Init(body) | DeclKind::Step(body) => {
            rewrite_statements(body, checked, generic, type_names, constructor_names)?
        }
        DeclKind::Property(_, block) | DeclKind::Assume(block) => {
            rewrite_block(block, checked, generic, type_names, constructor_names)?
        }
        DeclKind::Spec {
            body,
            fairness,
            action_constraints,
            ..
        } => {
            if let Some(body) = body {
                rewrite_block(body, checked, generic, type_names, constructor_names)?;
            }
            for clause in fairness {
                rewrite_expr(
                    &mut clause.target,
                    checked,
                    generic,
                    type_names,
                    constructor_names,
                )?;
            }
            for clause in action_constraints {
                rewrite_expr(
                    &mut clause.value,
                    checked,
                    generic,
                    type_names,
                    constructor_names,
                )?;
            }
        }
        DeclKind::Scenario { values, .. } => {
            for (_, value) in values {
                rewrite_expr(value, checked, generic, type_names, constructor_names)?;
            }
        }
        DeclKind::Enum(_) => {}
    }
    Ok(())
}

pub(super) fn rewrite_parameters(
    parameters: &mut [Param],
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    names: &TypeNames,
) -> Result<()> {
    for parameter in parameters {
        rewrite_optional_type(&mut parameter.annotation, checked, generic, names)?;
    }
    Ok(())
}

pub(super) fn rewrite_optional_type(
    syntax: &mut Option<TypeSyntax>,
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    names: &TypeNames,
) -> Result<()> {
    if let Some(syntax) = syntax {
        rewrite_type(syntax, checked, generic, names)?;
    }
    Ok(())
}

pub(super) fn rewrite_type(
    syntax: &mut TypeSyntax,
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    names: &TypeNames,
) -> Result<()> {
    let key = generic
        .contains_key(&syntax.name)
        .then(|| syntax_key(syntax, checked, generic));
    let ranged_fields = if key.is_some() && syntax.args.iter().any(holds_range) {
        Some(ranged_fields(syntax, checked, generic, names)?)
    } else {
        None
    };
    for argument in &mut syntax.args {
        rewrite_type(argument, checked, generic, names)?;
    }
    if let Some(key) = key
        && let Some(generated) = names.get(&key)
    {
        syntax.name = generated.clone();
        syntax.args = ranged_fields.unwrap_or_default();
    }
    Ok(())
}

fn holds_range(syntax: &TypeSyntax) -> bool {
    syntax.range.is_some() || syntax.args.iter().any(holds_range)
}

fn ranged_fields(
    syntax: &TypeSyntax,
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    names: &TypeNames,
) -> Result<Vec<TypeSyntax>> {
    let template = &generic[&syntax.name];
    let arguments = template
        .type_parameters
        .iter()
        .map(|parameter| parameter.name.as_str())
        .zip(&syntax.args)
        .collect::<BTreeMap<_, _>>();
    let constructors: BTreeMap<&str, &[Param]> = match &template.kind {
        DeclKind::Record {
            constructor,
            fields,
        } => BTreeMap::from([(constructor.as_str(), fields.as_slice())]),
        DeclKind::Message(constructors) => constructors
            .iter()
            .map(|constructor| (constructor.name.as_str(), constructor.fields.as_slice()))
            .collect(),
        _ => BTreeMap::new(),
    };
    let mut output = Vec::new();
    for fields in constructors.values() {
        for field in *fields {
            let mut annotation = match &field.annotation {
                Some(annotation) => with_arguments(annotation, &arguments),
                None => TypeSyntax {
                    name: "$inferred".into(),
                    args: Vec::new(),
                    range: None,
                    span: field.span.clone(),
                },
            };
            rewrite_type(&mut annotation, checked, generic, names)?;
            output.push(annotation);
        }
    }
    Ok(output)
}

fn with_arguments(annotation: &TypeSyntax, arguments: &BTreeMap<&str, &TypeSyntax>) -> TypeSyntax {
    if annotation.args.is_empty()
        && let Some(argument) = arguments.get(annotation.name.as_str())
    {
        return (*argument).clone();
    }
    TypeSyntax {
        args: annotation
            .args
            .iter()
            .map(|argument| with_arguments(argument, arguments))
            .collect(),
        ..annotation.clone()
    }
}
