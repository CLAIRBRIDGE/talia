use super::*;

pub(super) fn apply_field_types(
    fields: &mut [Param],
    schema: &[(String, Ty)],
    substitutions: &BTreeMap<String, Ty>,
    checked: &Checked,
    names: &TypeNames,
) {
    for (field, (_, ty)) in fields.iter_mut().zip(schema) {
        field.annotation = Some(match &field.annotation {
            Some(annotation) => concrete_annotation(annotation, substitutions, &checked.types),
            None => type_syntax(*ty, substitutions, &checked.types, names, &field.span),
        });
    }
}

pub(super) fn concrete_annotation(
    annotation: &TypeSyntax,
    substitutions: &BTreeMap<String, Ty>,
    types: &Types,
) -> TypeSyntax {
    if annotation.args.is_empty()
        && let Some(ty) = substitutions.get(&annotation.name)
    {
        return authored_syntax(*ty, types, &annotation.span);
    }
    TypeSyntax {
        args: annotation
            .args
            .iter()
            .map(|argument| concrete_annotation(argument, substitutions, types))
            .collect(),
        ..annotation.clone()
    }
}

fn authored_syntax(ty: Ty, types: &Types, span: &Span) -> TypeSyntax {
    let syntax = |name: &str, arguments: &[Ty]| TypeSyntax {
        name: name.into(),
        args: arguments
            .iter()
            .map(|argument| authored_syntax(*argument, types, span))
            .collect(),
        range: None,
        span: span.clone(),
    };
    match types.get(types.root(ty)) {
        Type::Int => syntax("Int", &[]),
        Type::Bool => syntax("Bool", &[]),
        Type::String => syntax("String", &[]),
        Type::Enum(name) | Type::Record(name) => syntax(name, &[]),
        Type::Set(value) => syntax("Set", &[*value]),
        Type::List(value) => syntax("List", &[*value]),
        Type::Map(key, value) => syntax("Map", &[*key, *value]),
        Type::Tuple(values) => syntax("$Tuple", values),
        Type::Function(arguments, result) => {
            let values = arguments
                .iter()
                .copied()
                .chain([*result])
                .collect::<Vec<_>>();
            syntax("fn", &values)
        }
        Type::Parameterized(name, arguments) => syntax(name, arguments),
        Type::Generic(_) | Type::Var | Type::Link(_) => {
            unreachable!("concrete type is resolved")
        }
    }
}

pub(super) fn type_syntax(
    ty: Ty,
    substitutions: &BTreeMap<String, Ty>,
    types: &Types,
    names: &TypeNames,
    span: &Span,
) -> TypeSyntax {
    let ty = types.root(ty);
    let (name, arguments) = match types.get(ty) {
        Type::Generic(name) => {
            return type_syntax(substitutions[name], substitutions, types, names, span);
        }
        Type::Int => ("Int".into(), Vec::new()),
        Type::Bool => ("Bool".into(), Vec::new()),
        Type::String => ("String".into(), Vec::new()),
        Type::Enum(name) | Type::Record(name) => (name.clone(), Vec::new()),
        Type::Set(value) => (
            "Set".into(),
            vec![type_syntax(*value, substitutions, types, names, span)],
        ),
        Type::List(value) => (
            "List".into(),
            vec![type_syntax(*value, substitutions, types, names, span)],
        ),
        Type::Map(key, value) => (
            "Map".into(),
            vec![
                type_syntax(*key, substitutions, types, names, span),
                type_syntax(*value, substitutions, types, names, span),
            ],
        ),
        Type::Tuple(values) => (
            "$Tuple".into(),
            values
                .iter()
                .map(|value| type_syntax(*value, substitutions, types, names, span))
                .collect(),
        ),
        Type::Function(arguments, result) => {
            let mut values = arguments
                .iter()
                .map(|argument| type_syntax(*argument, substitutions, types, names, span))
                .collect::<Vec<_>>();
            values.push(type_syntax(*result, substitutions, types, names, span));
            ("fn".into(), values)
        }
        Type::Parameterized(_, _) => {
            let key = substituted_type_key(ty, substitutions, types);
            (
                names
                    .get(&key)
                    .expect("parameterized field type has a concrete monomorphization")
                    .clone(),
                Vec::new(),
            )
        }
        Type::Var | Type::Link(_) => unreachable!("concrete type is resolved"),
    };
    TypeSyntax {
        name,
        args: arguments,
        range: None,
        span: span.clone(),
    }
}
