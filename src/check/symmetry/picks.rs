use super::flow::parameter_flow;
use super::folds::{Ordered, direct_order_read, is_library_order_call, order_message};
use super::*;

pub(super) fn validate_named_constructors(
    model: &Checked,
    evaluator: &ConstantEvaluator<'_>,
    spec: &Decl,
    scenario: &str,
    environment: &ConstantEnv,
    set: &SymmetrySet,
) -> Result<()> {
    let members = set
        .constructors
        .iter()
        .map(String::as_str)
        .collect::<BTreeSet<_>>();
    for expression in mapped_refinement_expressions(model, spec) {
        if let Some((constructor, span)) = first_member(expression, &members) {
            return Err(symmetry_error(set, spec, &constructor, &span));
        }
    }
    for declaration in &model.declarations {
        match &declaration.kind {
            DeclKind::Const(value, _) => {
                if declaration.name == set.name {
                    continue;
                }
                let mut occurrences = Vec::new();
                visit_expr(value, &mut |expression| {
                    if let ExprKind::Name(name) = &expression.kind
                        && members.contains(name.as_str())
                    {
                        occurrences.push((name.clone(), expression.span.clone()));
                    }
                });
                if occurrences.is_empty() {
                    continue;
                }
                let evaluated = constant_value(value, evaluator, environment, &mut BTreeSet::new())
                    .map_err(|_| symmetry_error(set, spec, &occurrences[0].0, &occurrences[0].1))?;
                if generators(&set.constructors)
                    .iter()
                    .all(|generator| permute(&evaluated, generator) == evaluated)
                {
                    continue;
                }
                return Err(symmetry_error(
                    set,
                    spec,
                    &occurrences[0].0,
                    &occurrences[0].1,
                ));
            }
            DeclKind::Scenario { values, .. } if declaration.name == scenario => {
                for (name, value) in values {
                    if name == &set.name {
                        continue;
                    }
                    if let Some((constructor, span)) = first_member(value, &members) {
                        return Err(symmetry_error(set, spec, &constructor, &span));
                    }
                }
            }
            DeclKind::Scenario { .. } => {}
            DeclKind::Spec {
                fairness,
                action_constraints,
                ..
            } if declaration.name == spec.name => {
                for clause in fairness {
                    if let Some((constructor, span)) = first_member(&clause.target, &members) {
                        return Err(symmetry_error(set, spec, &constructor, &span));
                    }
                }
                for clause in action_constraints {
                    if let Some((constructor, span)) = first_member(&clause.value, &members) {
                        return Err(symmetry_error(set, spec, &constructor, &span));
                    }
                }
            }
            DeclKind::Spec { .. } => {}
            _ if declaration
                .name
                .contains(crate::modules::INDEXED_REACH_MARK) => {}
            _ => {
                let mut found = None;
                visit_declaration(declaration, &mut |expression| {
                    if found.is_none()
                        && let ExprKind::Name(name) = &expression.kind
                        && members.contains(name.as_str())
                    {
                        found = Some((name.clone(), expression.span.clone()));
                    }
                });
                if let Some((constructor, span)) = found {
                    return Err(symmetry_error(set, spec, &constructor, &span));
                }
            }
        }
    }
    Ok(())
}

pub(super) fn symmetry_error(
    set: &SymmetrySet,
    spec: &Decl,
    constructor: &str,
    span: &Span,
) -> crate::ast::Diagnostic {
    span.error(format!(
        "symmetric {}: {constructor} is named here, and a permutation of {} changes this expression\n  help: remove {constructor} from this expression, or remove {} from symmetric in spec {}",
        set.name, set.name, set.name, spec.name
    ))
}

pub(super) fn validate_picks(
    model: &Checked,
    spec: &Decl,
    scenario: &str,
    set: &SymmetrySet,
    parameter_picks: &BTreeMap<String, BTreeMap<usize, String>>,
) -> Result<()> {
    let mut error = None;
    for expression in mapped_refinement_expressions(model, spec) {
        visit_expr(expression, &mut |expression| {
            if error.is_none()
                && let Some(reader) =
                    order_reader_use(model, spec, expression, set, parameter_picks)
            {
                error = Some(order_error(set, spec, &reader, &expression.span));
            }
        });
    }
    for declaration in &model.declarations {
        if matches!(&declaration.kind, DeclKind::Scenario { .. }) && declaration.name != scenario {
            continue;
        }
        if matches!(&declaration.kind, DeclKind::Spec { .. }) && declaration.name != spec.name {
            continue;
        }
        if declaration.name.contains(crate::modules::WATCH_MARK) {
            continue;
        }
        visit_declaration(declaration, &mut |expression| {
            if error.is_some() {
                return;
            }
            if let Some(reader) =
                order_reader_use(model, declaration, expression, set, parameter_picks)
            {
                error = Some(order_error(set, spec, &reader, &expression.span));
            }
        });
    }
    error.map_or(Ok(()), Err)
}

pub(super) fn mapped_refinement_expressions<'a>(
    model: &'a Checked,
    spec: &'a Decl,
) -> impl Iterator<Item = &'a Expr> {
    let refinements = match &spec.kind {
        DeclKind::Spec { refinements, .. } => refinements.as_slice(),
        _ => &[],
    };
    refinements.iter().flat_map(move |refinement| {
        let instance = refinement
            .target
            .name
            .split('.')
            .next()
            .expect("refinement instance");
        refinement
            .abstract_spec
            .as_deref()
            .into_iter()
            .flat_map(move |abstract_spec| {
                model
                    .names
                    .mapped_symmetry_expressions(instance, abstract_spec)
            })
    })
}

fn reads_value_order(name: &str) -> bool {
    matches!(
        name,
        "set.pick" | "set.min" | "set.max" | "set.to_list" | "list.min" | "list.max"
    )
}

fn called_name(model: &Checked, call: &Expr, callee: &Expr) -> Option<String> {
    model
        .resolved_builtin(call)
        .map(str::to_string)
        .or_else(|| super::call_name(callee))
}

pub(super) fn order_reader_use(
    model: &Checked,
    enclosing: &Decl,
    expression: &Expr,
    set: &SymmetrySet,
    parameter_picks: &BTreeMap<String, BTreeMap<usize, String>>,
) -> Option<String> {
    let ExprKind::Call(callee, arguments) = &expression.kind else {
        return None;
    };
    let name = called_name(model, expression, callee)?;
    let readers: Vec<(usize, Ordered, String)> = if reads_value_order(&name) {
        vec![(0, Ordered::Whole, name)]
    } else if is_library_order_call(&name) {
        let read = direct_order_read(model, enclosing, &name, arguments)?;
        vec![(read.index, read.part, read.reader)]
    } else {
        parameter_picks
            .get(&name)?
            .iter()
            .map(|(index, reader)| (*index, Ordered::Whole, reader.clone()))
            .collect()
    };
    readers.into_iter().find_map(|(index, part, reader)| {
        arguments
            .get(index)
            .and_then(|argument| model.source_type(argument))
            .is_some_and(|ty| {
                let ty = match (part, model.types.get(ty)) {
                    (Ordered::MapKeys, Type::Map(key, _)) => *key,
                    _ => ty,
                };
                type_contains_enum(model, ty, &set.enum_name, &mut BTreeSet::new())
            })
            .then_some(reader)
    })
}

pub(super) fn order_error(
    set: &SymmetrySet,
    spec: &Decl,
    reader: &str,
    span: &Span,
) -> crate::ast::Diagnostic {
    if let Some((reason, help)) = order_message(set, reader) {
        return span.error(format!(
            "symmetric {}: {reason}\n  help: {help}, or remove {} from symmetric in spec {}",
            set.name, set.name, spec.name
        ));
    }
    let (word, reason) = if reader == "set.pick" {
        (
            "pick",
            format!(
                "pick can choose a different value after a permutation of {}",
                set.name
            ),
        )
    } else {
        (
            reader,
            format!(
                "{reader} reads the order of the values, and a permutation of {} does not keep that order",
                set.name
            ),
        )
    };
    span.error(format!(
        "symmetric {}: {reason}\n  help: remove {word} from this expression, or remove {} from symmetric in spec {}",
        set.name, set.name, spec.name
    ))
}

pub(super) fn pick_parameter_dependencies(
    model: &Checked,
) -> BTreeMap<String, BTreeMap<usize, String>> {
    let functions = model
        .declarations
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Fn(function) => Some((declaration.name.as_str(), (declaration, function))),
            _ => None,
        })
        .collect::<BTreeMap<_, _>>();
    let mut output = functions
        .keys()
        .map(|name| ((*name).to_string(), BTreeMap::new()))
        .collect::<BTreeMap<_, BTreeMap<usize, String>>>();
    let mut reverse = BTreeMap::<(String, usize), BTreeSet<(String, usize)>>::new();
    let mut pending = std::collections::VecDeque::new();
    for (name, (declaration, function)) in &functions {
        let parameters = parameter_flow(function);
        visit_block(&function.body, &mut |expression| {
            let ExprKind::Call(callee, arguments) = &expression.kind else {
                return;
            };
            let Some(callee) = called_name(model, expression, callee) else {
                return;
            };
            let builtin = if reads_value_order(&callee) {
                Some(Some((0, callee.clone())))
            } else if is_library_order_call(&callee) {
                Some(
                    direct_order_read(model, declaration, &callee, arguments)
                        .map(|read| (read.index, read.reader)),
                )
            } else {
                None
            };
            for (position, argument) in arguments.iter().enumerate() {
                if model
                    .source_type(argument)
                    .is_some_and(|ty| !type_is_open(model, ty, &mut BTreeSet::new()))
                {
                    continue;
                }
                let mut used = BTreeSet::new();
                visit_expr(argument, &mut |expression| {
                    if let ExprKind::Name(name) = &expression.kind
                        && let Some(indices) = parameters.get(name.as_str())
                    {
                        used.extend(indices.iter().copied());
                    }
                });
                for index in used {
                    if let Some(read) = &builtin {
                        if let Some((read_position, reader)) = read
                            && position == *read_position
                            && output
                                .get_mut(*name)
                                .unwrap()
                                .insert(index, reader.clone())
                                .is_none()
                        {
                            pending.push_back((name.to_string(), index));
                        }
                    } else {
                        reverse
                            .entry((callee.clone(), position))
                            .or_default()
                            .insert((name.to_string(), index));
                    }
                }
            }
        });
    }
    while let Some(key) = pending.pop_front() {
        let reader = output[&key.0][&key.1].clone();
        for (name, index) in reverse.get(&key).into_iter().flatten() {
            if output
                .get_mut(name)
                .unwrap()
                .insert(*index, reader.clone())
                .is_none()
            {
                pending.push_back((name.clone(), *index));
            }
        }
    }
    output
}

fn type_is_open(model: &Checked, ty: usize, visiting: &mut BTreeSet<String>) -> bool {
    match model.types.get(ty) {
        Type::Var | Type::Generic(_) => true,
        Type::Set(value) | Type::List(value) => type_is_open(model, *value, visiting),
        Type::Map(key, value) => {
            type_is_open(model, *key, visiting) || type_is_open(model, *value, visiting)
        }
        Type::Tuple(values) | Type::Parameterized(_, values) => values
            .iter()
            .any(|value| type_is_open(model, *value, visiting)),
        Type::Function(arguments, result) => {
            arguments
                .iter()
                .any(|value| type_is_open(model, *value, visiting))
                || type_is_open(model, *result, visiting)
        }
        Type::Record(name) if visiting.insert(name.clone()) => {
            let open = model.records[name]
                .constructors
                .values()
                .flatten()
                .any(|(_, value)| type_is_open(model, *value, visiting));
            visiting.remove(name);
            open
        }
        _ => false,
    }
}

pub(super) fn type_contains_enum(
    model: &Checked,
    ty: usize,
    enum_name: &str,
    visiting: &mut BTreeSet<String>,
) -> bool {
    match model.types.get(ty) {
        Type::Enum(name) => name == enum_name,
        Type::Set(value) | Type::List(value) => {
            type_contains_enum(model, *value, enum_name, visiting)
        }
        Type::Map(key, value) => {
            type_contains_enum(model, *key, enum_name, visiting)
                || type_contains_enum(model, *value, enum_name, visiting)
        }
        Type::Tuple(values) | Type::Parameterized(_, values) => values
            .iter()
            .any(|value| type_contains_enum(model, *value, enum_name, visiting)),
        Type::Function(arguments, result) => {
            arguments
                .iter()
                .any(|value| type_contains_enum(model, *value, enum_name, visiting))
                || type_contains_enum(model, *result, enum_name, visiting)
        }
        Type::Record(name) if visiting.insert(name.clone()) => {
            let record = &model.records[name];
            let found = record
                .constructors
                .values()
                .flatten()
                .any(|(_, value)| type_contains_enum(model, *value, enum_name, visiting));
            visiting.remove(name);
            found
        }
        _ => false,
    }
}

pub(super) fn first_member(expression: &Expr, members: &BTreeSet<&str>) -> Option<(String, Span)> {
    let mut found = None;
    visit_expr(expression, &mut |expression| {
        if found.is_none()
            && let ExprKind::Name(name) = &expression.kind
            && members.contains(name.as_str())
        {
            found = Some((name.clone(), expression.span.clone()));
        }
    });
    found
}
