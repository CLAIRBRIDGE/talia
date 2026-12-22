use super::*;

pub(super) fn rewrite_expr(
    expression: &mut Expr,
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    type_names: &TypeNames,
    constructor_names: &ConstructorNames,
) -> Result<()> {
    crate::stack::maybe_grow(|| {
        rewrite_expr_inner(expression, checked, generic, type_names, constructor_names)
    })
}

pub(super) fn rewrite_expr_inner(
    expression: &mut Expr,
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    type_names: &TypeNames,
    constructor_names: &ConstructorNames,
) -> Result<()> {
    let expression_type = checked.source_types.get(&expression.span).copied();
    let resolved_call = checked.resolved_call(expression).map(str::to_string);
    let implicit_call = checked.implicit_call(&expression.span).cloned();
    match &mut expression.kind {
        ExprKind::Name(name) => {
            if let Some(function_type) = expression_type {
                let key = type_key(function_type, &checked.types);
                if let Some(generated) = constructor_names.get(&(key, name.clone())) {
                    *name = generated.clone();
                    return Ok(());
                }
            }
            if let Some(only) = constructor_names.unique("Fn", name) {
                *name = only.clone();
                return Ok(());
            }
            rewrite_constructor_name(name, expression_type, checked, generic, constructor_names)
        }
        ExprKind::Prime(_)
        | ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_) => {}
        ExprKind::Parenthesized(value) | ExprKind::After(value) | ExprKind::Unary(_, value) => {
            rewrite_expr(value, checked, generic, type_names, constructor_names)?
        }
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            rewrite_expr(left, checked, generic, type_names, constructor_names)?;
            rewrite_expr(right, checked, generic, type_names, constructor_names)?;
        }
        ExprKind::Call(callee, arguments) => {
            if let Some(name) = resolved_call.as_deref()
                && let Some(function_type) = checked.source_types.get(&callee.span).copied()
            {
                let key = type_key(function_type, &checked.types);
                let generated = constructor_names
                    .get(&(key, name.to_string()))
                    .or_else(|| constructor_names.unique("Fn", name))
                    .expect("resolved core helper has a concrete specialization");
                callee.kind = ExprKind::Name(generated.clone());
            }
            if let ExprKind::Name(name) = &mut callee.kind {
                if let Some(function_type) = checked.source_types.get(&callee.span).copied() {
                    let key = type_key(function_type, &checked.types);
                    if let Some(generated) = constructor_names.get(&(key, name.clone())) {
                        *name = generated.clone();
                    } else {
                        if let Some(only) = constructor_names.unique("Fn", name) {
                            *name = only.clone();
                        }
                    }
                }
                rewrite_constructor_name(
                    name,
                    expression_type,
                    checked,
                    generic,
                    constructor_names,
                );
            }
            rewrite_expr(callee, checked, generic, type_names, constructor_names)?;
            for argument in arguments {
                rewrite_expr(argument, checked, generic, type_names, constructor_names)?;
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                rewrite_expr(value, checked, generic, type_names, constructor_names)?;
            }
        }
        ExprKind::Record {
            constructor,
            copy,
            fields,
        } => {
            rewrite_constructor_name(
                constructor,
                expression_type,
                checked,
                generic,
                constructor_names,
            );
            if let Some(copy) = copy {
                rewrite_expr(copy, checked, generic, type_names, constructor_names)?;
            }
            for (_, value, _) in fields {
                rewrite_expr(value, checked, generic, type_names, constructor_names)?;
            }
        }
        ExprKind::Member(value, _) | ExprKind::Position(value, _) => {
            rewrite_expr(value, checked, generic, type_names, constructor_names)?
        }
        ExprKind::Slice(value, start, end) => {
            rewrite_expr(value, checked, generic, type_names, constructor_names)?;
            if let Some(start) = start {
                rewrite_expr(start, checked, generic, type_names, constructor_names)?;
            }
            if let Some(end) = end {
                rewrite_expr(end, checked, generic, type_names, constructor_names)?;
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                rewrite_expr(spread, checked, generic, type_names, constructor_names)?;
            }
            for (key, value) in entries {
                rewrite_expr(key, checked, generic, type_names, constructor_names)?;
                rewrite_expr(value, checked, generic, type_names, constructor_names)?;
            }
        }
        ExprKind::Map { binders, value }
        | ExprKind::SetFilter {
            binders,
            predicate: value,
        }
        | ExprKind::ListFilter {
            binders,
            predicate: value,
        } => {
            rewrite_binders(binders, checked, generic, type_names, constructor_names)?;
            rewrite_block(value, checked, generic, type_names, constructor_names)?;
        }
        ExprKind::SetMap {
            binders,
            value,
            predicate,
        }
        | ExprKind::ListMap {
            binders,
            value,
            predicate,
        } => {
            rewrite_binders(binders, checked, generic, type_names, constructor_names)?;
            rewrite_expr(value, checked, generic, type_names, constructor_names)?;
            if let Some(predicate) = predicate {
                rewrite_block(predicate, checked, generic, type_names, constructor_names)?;
            }
        }
        ExprKind::Quant {
            pattern,
            domain,
            value,
            ..
        } => {
            let element =
                collection_element(checked.source_types.get(&domain.span).copied(), checked);
            rewrite_expr(domain, checked, generic, type_names, constructor_names)?;
            if let Some(pattern) = pattern {
                rewrite_pattern(pattern, element, checked, generic, constructor_names);
            }
            rewrite_block(value, checked, generic, type_names, constructor_names)?;
        }
        ExprKind::Lambda(parameters, result, body) => {
            rewrite_parameters(parameters, checked, generic, type_names)?;
            rewrite_optional_type(result, checked, generic, type_names)?;
            rewrite_block(body, checked, generic, type_names, constructor_names)?;
        }
        ExprKind::Case(value, arms) => {
            let input = checked.source_types.get(&value.span).copied();
            rewrite_expr(value, checked, generic, type_names, constructor_names)?;
            for (pattern, body) in arms {
                rewrite_pattern(pattern, input, checked, generic, constructor_names);
                rewrite_block(body, checked, generic, type_names, constructor_names)?;
            }
        }
        ExprKind::Temporal(_, block) => {
            rewrite_block(block, checked, generic, type_names, constructor_names)?
        }
    }
    if let Some(implicit) = implicit_call
        && matches!(&expression.kind, ExprKind::Binary(operator, _, _) if operator == "??")
    {
        let key = type_key(implicit.function_type, &checked.types);
        let generated = constructor_names
            .get(&(key, implicit.name.clone()))
            .or_else(|| constructor_names.unique("Fn", &implicit.name))
            .expect("coalescing helper has a concrete specialization")
            .clone();
        let previous = std::mem::replace(&mut expression.kind, ExprKind::Bool(false));
        let ExprKind::Binary(_, left, right) = previous else {
            unreachable!()
        };
        expression.kind = ExprKind::Call(
            Box::new(Expr {
                kind: ExprKind::Name(generated),
                span: expression.span.generated("??"),
            }),
            vec![*left, *right],
        );
    }
    Ok(())
}

pub(super) fn rewrite_binders(
    binders: &mut [Binder],
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    type_names: &TypeNames,
    constructor_names: &ConstructorNames,
) -> Result<()> {
    for binder in binders {
        let element = collection_element(
            checked.source_types.get(&binder.domain.span).copied(),
            checked,
        );
        rewrite_expr(
            &mut binder.domain,
            checked,
            generic,
            type_names,
            constructor_names,
        )?;
        if let Some(pattern) = &mut binder.pattern {
            rewrite_pattern(pattern, element, checked, generic, constructor_names);
        }
    }
    Ok(())
}

pub(super) fn collection_element(ty: Option<Ty>, checked: &Checked) -> Option<Ty> {
    match ty.map(|ty| checked.types.get(ty)) {
        Some(Type::Set(element) | Type::List(element)) => Some(*element),
        _ => None,
    }
}

pub(super) fn rewrite_pattern(
    pattern: &mut Pattern,
    ty: Option<Ty>,
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    constructor_names: &ConstructorNames,
) {
    match pattern {
        Pattern::Name(name) => {
            rewrite_constructor_name(name, ty, checked, generic, constructor_names)
        }
        Pattern::Constructor { name, .. } => {
            rewrite_constructor_name(name, ty, checked, generic, constructor_names)
        }
        Pattern::Tuple(patterns) => {
            let types = ty.and_then(|ty| match checked.types.get(ty) {
                Type::Tuple(types) => Some(types.clone()),
                _ => None,
            });
            for (index, pattern) in patterns.iter_mut().enumerate() {
                rewrite_pattern(
                    pattern,
                    types.as_ref().and_then(|types| types.get(index)).copied(),
                    checked,
                    generic,
                    constructor_names,
                );
            }
        }
    }
}

pub(super) fn rewrite_constructor_name(
    name: &mut String,
    ty: Option<Ty>,
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    constructor_names: &ConstructorNames,
) {
    let Some(owner) = checked.constructors.get(name) else {
        return;
    };
    if !generic.contains_key(owner) {
        return;
    }
    let Some(ty) = ty else {
        return;
    };
    let key = type_key(ty, &checked.types);
    if let Some(generated) = constructor_names.get(&(key, name.clone())) {
        *name = generated.clone();
    } else {
        if let Some(only) = constructor_names.unique("P", name) {
            *name = only.clone();
        }
    }
}
