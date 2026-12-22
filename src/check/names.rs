use super::*;

pub(super) fn is_type_variable(name: &str) -> bool {
    name != "fn"
        && !name.contains("__")
        && name.starts_with(|character: char| character.is_ascii_lowercase())
}

pub(crate) fn snake_case(name: &str) -> bool {
    name.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
        && name.bytes().all(|character| {
            character.is_ascii_lowercase() || character.is_ascii_digit() || character == b'_'
        })
}

pub(crate) fn to_snake_case(name: &str) -> String {
    let mut output = String::new();
    let characters = name.chars().collect::<Vec<_>>();
    for (index, character) in characters.iter().copied().enumerate() {
        if character.is_ascii_uppercase() {
            let follows_lower = index > 0 && characters[index - 1].is_ascii_lowercase()
                || index > 0 && characters[index - 1].is_ascii_digit();
            let starts_word = index > 0
                && characters[index - 1].is_ascii_uppercase()
                && characters
                    .get(index + 1)
                    .is_some_and(char::is_ascii_lowercase);
            if (follows_lower || starts_word) && !output.ends_with('_') {
                output.push('_');
            }
            output.push(character.to_ascii_lowercase());
        } else {
            output.push(character.to_ascii_lowercase());
        }
    }
    let trimmed = output.trim_start_matches('_');
    if trimmed.is_empty() {
        "name".into()
    } else {
        trimmed.into()
    }
}

pub(crate) fn pascal_case(name: &str) -> bool {
    name.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
        && name
            .bytes()
            .all(|character| character.is_ascii_alphanumeric())
}

pub(crate) fn to_pascal_case(name: &str) -> String {
    let snake = to_snake_case(name);
    let mut output = String::new();
    for word in snake.split('_').filter(|word| !word.is_empty()) {
        let mut characters = word.chars();
        if let Some(first) = characters.next() {
            output.push(first.to_ascii_uppercase());
            output.extend(characters);
        }
    }
    output
}

pub(crate) fn validate_snake_name(name: &str, span: &Span) -> Result<()> {
    if name.contains("__") {
        return Err(span.error(format!(
            "user-declared name {name} cannot contain `__`; it is reserved for generated names"
        )));
    }
    if name == "_" || name.starts_with('$') || snake_case(name) {
        return Ok(());
    }
    Err(span.error(format!(
        "{name} is not snake_case; write {}",
        to_snake_case(name)
    )))
}

pub(super) fn pascal_name(name: &str, span: &Span) -> Result<()> {
    if name.contains("__") {
        return Err(span.error(format!(
            "user-declared name {name} cannot contain `__`; it is reserved for generated names"
        )));
    }
    if pascal_case(name) {
        return Ok(());
    }
    Err(span.error(format!(
        "{name} is not PascalCase; write {}",
        to_pascal_case(name)
    )))
}

pub(super) fn validate_type_parameters(declaration: &Decl) -> Result<()> {
    if declaration.type_parameters.is_empty() {
        return Ok(());
    }
    let fields = match &declaration.kind {
        DeclKind::Record { fields, .. } => fields.iter().collect::<Vec<_>>(),
        DeclKind::Message(constructors) => constructors
            .iter()
            .flat_map(|constructor| constructor.fields.iter())
            .collect(),
        DeclKind::Enum(_) => Vec::new(),
        _ => unreachable!("only type declarations have type parameters"),
    };
    let mut declared = BTreeSet::new();
    for parameter in &declaration.type_parameters {
        validate_snake_name(&parameter.name, &parameter.span)?;
        if !declared.insert(parameter.name.clone()) {
            return Err(parameter.span.error(format!(
                "duplicate type parameter {}; give each its own name, as in type Pair(a, b)",
                parameter.name
            )));
        }
    }
    let mut used = BTreeSet::new();
    fn visit(
        syntax: &TypeSyntax,
        declaration: &Decl,
        declared: &BTreeSet<String>,
        used: &mut BTreeSet<String>,
    ) -> Result<()> {
        if syntax.name == declaration.name {
            return Err(syntax.span.error(format!(
                "recursive parameterized type {} is not supported yet",
                declaration.name
            )));
        }
        if syntax.args.is_empty()
            && syntax
                .name
                .starts_with(|character: char| character.is_ascii_lowercase())
        {
            if declared.contains(&syntax.name) {
                used.insert(syntax.name.clone());
            } else {
                let mut parameters = declaration
                    .type_parameters
                    .iter()
                    .map(|parameter| parameter.name.clone())
                    .collect::<Vec<_>>();
                parameters.push(syntax.name.clone());
                return Err(syntax.span.error(format!(
                    "unknown type variable {}; add it to the parameters: type {}({})",
                    syntax.name,
                    declaration.name,
                    parameters.join(", ")
                )));
            }
        }
        for argument in &syntax.args {
            visit(argument, declaration, declared, used)?;
        }
        Ok(())
    }
    for field in fields {
        if let Some(annotation) = &field.annotation {
            visit(annotation, declaration, &declared, &mut used)?;
        }
    }
    for parameter in &declaration.type_parameters {
        if !used.contains(&parameter.name) {
            return Err(parameter.span.error(format!(
                "type parameter {} is not used in any constructor field",
                parameter.name
            )));
        }
    }
    Ok(())
}

pub(crate) fn validate_written_names(module: &crate::parser::Module) -> Result<()> {
    for instance in &module.instances {
        validate_snake_name(&instance.name, &instance.name_span)?;
    }
    validate_declaration_list(&module.declarations, &crate::modules::NameTable::default())?;
    super::pipeline::authored_assert_names(&module.declarations)
}

pub(super) fn validate_authored_names(
    declarations: &[Decl],
    names: &crate::modules::NameTable,
) -> Result<()> {
    for (name, span) in names.instances() {
        validate_snake_name(name, span)?;
    }
    validate_declaration_list(declarations, names)
}

fn validate_declaration_list(
    declarations: &[Decl],
    names: &crate::modules::NameTable,
) -> Result<()> {
    for declaration in declarations {
        if declaration.synthetic_eval || declaration.name.starts_with('$') {
            continue;
        }
        let authored = names.short(&declaration.name);
        let authored = authored.rsplit('.').next().unwrap_or(authored);
        match &declaration.kind {
            DeclKind::Enum(constructors) => {
                pascal_name(authored, &declaration.name_span)?;
                for constructor in constructors {
                    pascal_name(names.short(constructor), &declaration.span)?;
                }
            }
            DeclKind::Record {
                constructor,
                fields,
            } => {
                pascal_name(authored, &declaration.name_span)?;
                pascal_name(names.short(constructor), &declaration.span)?;
                validate_parameters(fields)?;
            }
            DeclKind::Message(constructors) => {
                pascal_name(authored, &declaration.name_span)?;
                for constructor in constructors {
                    pascal_name(names.short(&constructor.name), &constructor.span)?;
                    validate_parameters(&constructor.fields)?;
                }
            }
            DeclKind::Init(_) | DeclKind::Step(_) => {}
            _ => validate_snake_name(authored, &declaration.name_span)?,
        }
        validate_declaration_names(declaration, names)?;
    }
    Ok(())
}

pub(super) fn validate_parameters(parameters: &[Param]) -> Result<()> {
    for parameter in parameters {
        validate_snake_name(&parameter.name, &parameter.span)?;
    }
    Ok(())
}

pub(super) fn validate_declaration_names(
    declaration: &Decl,
    names: &crate::modules::NameTable,
) -> Result<()> {
    match &declaration.kind {
        DeclKind::Const(value, _) | DeclKind::Derived(value) => validate_expression_names(value),
        DeclKind::State { domain, .. } => {
            if let Some(domain) = domain {
                validate_expression_names(domain)?;
            }
            Ok(())
        }
        DeclKind::Fn(function) => {
            validate_parameters(&function.parameters)?;
            if let Some(value) = &function.requires {
                validate_expression_names(value)?;
            }
            if let Some(value) = &function.decreases {
                validate_expression_names(value)?;
            }
            validate_block_names(&function.body)
        }
        DeclKind::Action(parameters, body)
        | DeclKind::Update(parameters, body)
        | DeclKind::Branch(parameters, body) => {
            validate_parameters(parameters)?;
            validate_statement_names(body, names)
        }
        DeclKind::Init(body) | DeclKind::Step(body) => validate_statement_names(body, names),
        DeclKind::Property(_, block) | DeclKind::Assume(block) => validate_block_names(block),
        DeclKind::Spec {
            body,
            fairness,
            action_constraints,
            ..
        } => {
            if let Some(body) = body {
                validate_block_names(body)?;
            }
            for clause in fairness {
                validate_expression_names(&clause.target)?;
            }
            for clause in action_constraints {
                validate_expression_names(&clause.value)?;
            }
            Ok(())
        }
        DeclKind::Scenario { values, .. } => {
            for (_, value) in values {
                validate_expression_names(value)?;
            }
            Ok(())
        }
        DeclKind::Enum(_) | DeclKind::Record { .. } | DeclKind::Message(_) | DeclKind::Param(_) => {
            Ok(())
        }
    }
}

pub(super) fn collect_type_variables(annotation: &TypeSyntax, output: &mut Vec<(String, Span)>) {
    if is_type_variable(&annotation.name) {
        output.push((annotation.name.clone(), annotation.span.clone()));
    }
    for argument in &annotation.args {
        collect_type_variables(argument, output);
    }
}
