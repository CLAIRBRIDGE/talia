use super::*;

pub(super) fn type_declaration(declaration: &Decl) -> bool {
    matches!(
        declaration.kind,
        DeclKind::Enum(_) | DeclKind::Record { .. } | DeclKind::Message(_)
    )
}

pub(super) fn shared_template_symbol(
    name: &str,
    template: &Project,
    outer_names: &NameTable,
) -> Option<String> {
    let qualified = template.names.qualified(name);
    outer_names.generated_for_qualified(qualified).cloned()
}

pub(super) fn module_type_dependencies(module: &ModuleData) -> &BTreeMap<String, Vec<String>> {
    module
        .type_dependencies
        .get_or_init(|| compute_type_dependencies(module))
}

fn compute_type_dependencies(module: &ModuleData) -> BTreeMap<String, Vec<String>> {
    fn references(syntax: &TypeSyntax, output: &mut BTreeSet<String>) {
        output.insert(syntax.name.clone());
        for argument in &syntax.args {
            references(argument, output);
        }
    }

    let parameters = module
        .parsed
        .declarations
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Param(Some(annotation))
                if annotation.name == "Type" && annotation.args.is_empty() =>
            {
                Some(declaration.name.clone())
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let parameter_set = parameters.iter().collect::<BTreeSet<_>>();
    let type_names = module
        .parsed
        .declarations
        .iter()
        .filter(|declaration| type_declaration(declaration))
        .map(|declaration| declaration.name.clone())
        .collect::<BTreeSet<_>>();
    let mut direct = BTreeMap::<String, BTreeSet<String>>::new();
    let mut nested = BTreeMap::<String, BTreeSet<String>>::new();
    for declaration in &module.parsed.declarations {
        if !type_declaration(declaration) {
            continue;
        }
        let fields = match &declaration.kind {
            DeclKind::Record { fields, .. } => fields.iter().collect::<Vec<_>>(),
            DeclKind::Message(constructors) => constructors
                .iter()
                .flat_map(|constructor| constructor.fields.iter())
                .collect(),
            DeclKind::Enum(_) => Vec::new(),
            _ => unreachable!(),
        };
        let mut names = BTreeSet::new();
        for field in fields {
            if let Some(annotation) = &field.annotation {
                references(annotation, &mut names);
            }
        }
        direct.insert(
            declaration.name.clone(),
            names
                .iter()
                .filter(|name| parameter_set.contains(name))
                .cloned()
                .collect(),
        );
        nested.insert(
            declaration.name.clone(),
            names
                .into_iter()
                .filter(|name| type_names.contains(name))
                .collect(),
        );
    }
    let mut reverse = BTreeMap::<String, Vec<String>>::new();
    for (name, dependencies) in &nested {
        for dependency in dependencies {
            reverse
                .entry(dependency.clone())
                .or_default()
                .push(name.clone());
        }
    }
    let mut pending = std::collections::VecDeque::new();
    for (name, parameters) in &direct {
        for parameter in parameters {
            pending.push_back((name.clone(), parameter.clone()));
        }
    }
    while let Some((name, parameter)) = pending.pop_front() {
        for dependent in reverse.get(&name).into_iter().flatten() {
            if direct
                .entry(dependent.clone())
                .or_default()
                .insert(parameter.clone())
            {
                pending.push_back((dependent.clone(), parameter.clone()));
            }
        }
    }
    direct
        .into_iter()
        .map(|(name, dependencies)| {
            let ordered = parameters
                .iter()
                .filter(|parameter| dependencies.contains(*parameter))
                .cloned()
                .collect();
            (name, ordered)
        })
        .collect()
}

pub(super) fn module_type_replacements(
    dependencies: &BTreeMap<String, Vec<String>>,
    symbols: &BTreeMap<String, Symbol>,
    arguments: &BTreeMap<String, TypeSyntax>,
) -> BTreeMap<String, TypeSyntax> {
    dependencies
        .iter()
        .filter_map(|(name, parameters)| {
            Some((
                name.clone(),
                TypeSyntax {
                    name: symbols.get(name)?.generated.clone(),
                    args: parameters
                        .iter()
                        .map(|parameter| arguments.get(parameter).cloned())
                        .collect::<Option<Vec<_>>>()?,
                    range: None,
                    span: symbols.get(name)?.span.clone(),
                },
            ))
        })
        .collect()
}

pub(super) fn referenced_type_names(syntax: &TypeSyntax, output: &mut BTreeSet<String>) {
    output.insert(syntax.name.clone());
    for argument in &syntax.args {
        referenced_type_names(argument, output);
    }
}

pub(super) fn domain_element_type(
    domain: Option<&Expr>,
    module: &ModuleData,
) -> Option<TypeSyntax> {
    let domain = domain?;
    match &domain.kind {
        ExprKind::Binary(operator, _, _) if operator == ".." => Some(TypeSyntax {
            name: "Int".into(),
            args: Vec::new(),
            range: None,
            span: domain.span.clone(),
        }),
        ExprKind::Name(name) => module
            .parsed
            .declarations
            .iter()
            .find(|declaration| declaration.name == *name)
            .and_then(|declaration| match &declaration.kind {
                DeclKind::Enum(_) => Some(TypeSyntax {
                    name: name.clone(),
                    args: Vec::new(),
                    range: None,
                    span: domain.span.clone(),
                }),
                DeclKind::Param(Some(annotation))
                    if annotation.name == "Set" && annotation.args.len() == 1 =>
                {
                    Some(annotation.args[0].clone())
                }
                _ => None,
            }),
        _ => None,
    }
}

pub(super) fn finite_instance_domain(domain: &Expr, owner: &ModuleData) -> bool {
    match &domain.kind {
        ExprKind::Name(name) => owner.parsed.declarations.iter().any(|declaration| {
            declaration.name == *name
                && (matches!(declaration.kind, DeclKind::Enum(_))
                    || matches!(
                        &declaration.kind,
                        DeclKind::Param(Some(annotation))
                            if annotation.name == "Set" && annotation.args.len() == 1
                    ))
        }),
        ExprKind::Binary(operator, _, _) => operator == "..",
        _ => false,
    }
}

pub(super) fn expression_type(expression: &Expr) -> Result<TypeSyntax> {
    let (name, arguments) = match &expression.kind {
        ExprKind::Name(name) => (name.clone(), Vec::new()),
        ExprKind::Call(callee, arguments) => {
            let ExprKind::Name(name) = &callee.kind else {
                return Err(expression
                    .span
                    .error("instance type argument must be a type"));
            };
            (
                name.clone(),
                arguments
                    .iter()
                    .map(expression_type)
                    .collect::<Result<Vec<_>>>()?,
            )
        }
        _ => {
            return Err(expression
                .span
                .error("instance type argument must be a type"));
        }
    };
    Ok(TypeSyntax {
        name,
        args: arguments,
        range: None,
        span: expression.span.clone(),
    })
}
