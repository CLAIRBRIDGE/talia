use super::*;

pub(super) fn action_shape(statements: &[Stmt]) -> (bool, bool) {
    let (mut invokes, mut updates) = (false, false);
    for statement in statements {
        match &statement.kind {
            StmtKind::Next(_) | StmtKind::Write(_) => updates = true,
            StmtKind::Invoke(_) => invokes = true,
            StmtKind::Choose { body, .. } | StmtKind::Inline(body) => {
                let (child_invokes, child_updates) = action_shape(body);
                invokes |= child_invokes;
                updates |= child_updates;
            }
            _ => {}
        }
    }
    (invokes, updates)
}

pub(super) fn collect_writes(
    statements: &[Stmt],
    fragments: &BTreeMap<&str, &[Stmt]>,
    writes: &mut BTreeSet<String>,
    literals: &mut BTreeMap<String, Value>,
    cache: &mut BTreeMap<String, (BTreeSet<String>, BTreeMap<String, Value>)>,
) {
    for statement in statements {
        match &statement.kind {
            StmtKind::Next(next) => {
                for update in &next.updates {
                    let target = match &update.target.kind {
                        ExprKind::Name(name) => Some(name.as_str()),
                        ExprKind::Index(map, _) => match &map.kind {
                            ExprKind::Name(name) => Some(name.as_str()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(target) = target {
                        writes.insert(target.into());
                        if let Some(value) = literal(&update.value.kind) {
                            literals.insert(target.into(), value);
                        }
                    }
                }
                for application in &next.fragments {
                    let ExprKind::Call(callee, _) = &application.kind else {
                        continue;
                    };
                    let Some(name) = crate::check::call_name(callee) else {
                        continue;
                    };
                    if let Some(fragment) = fragments.get(name.as_str()) {
                        if !cache.contains_key(&name) {
                            let mut fragment_writes = BTreeSet::new();
                            let mut fragment_literals = BTreeMap::new();
                            collect_writes(
                                fragment,
                                fragments,
                                &mut fragment_writes,
                                &mut fragment_literals,
                                cache,
                            );
                            cache.insert(name.clone(), (fragment_writes, fragment_literals));
                        }
                        let (fragment_writes, fragment_literals) = &cache[&name];
                        writes.extend(fragment_writes.iter().cloned());
                        literals.extend(
                            fragment_literals
                                .iter()
                                .map(|(name, value)| (name.clone(), value.clone())),
                        );
                    }
                }
            }
            StmtKind::Choose { body, .. } | StmtKind::Inline(body) => {
                collect_writes(body, fragments, writes, literals, cache)
            }
            _ => {}
        }
    }
}

fn literal(expression: &ExprKind) -> Option<Value> {
    match expression {
        ExprKind::Int(value) => Some(Value::Int(value.clone())),
        ExprKind::Bool(value) => Some(Value::Bool(*value)),
        ExprKind::String(value) => Some(Value::String(value.clone())),
        ExprKind::Name(value) if value.starts_with(|c: char| c.is_ascii_uppercase()) => {
            Some(Value::Atom(value.clone()))
        }
        ExprKind::Unary(operator, value) if operator == "-" => match &value.kind {
            ExprKind::Int(value) => Some(Value::Int(format!("-{value}"))),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn literals_match(action: &ActionMeta, changes: &[Change]) -> bool {
    action.literals.iter().all(|(name, expected)| {
        changes
            .iter()
            .any(|change| root_path(&change.path) == *name && &change.after == expected)
    })
}

pub(super) fn root_path(path: &str) -> String {
    path.split('[').next().unwrap_or(path).into()
}

pub(super) fn invocation_args(
    invocation: &str,
    action: &ActionMeta,
    decoder: &Decoder<'_>,
) -> Vec<Argument> {
    let Some((_, rest)) = invocation.split_once('(') else {
        return vec![];
    };
    let Some(arguments) = rest.strip_suffix(')') else {
        return vec![];
    };
    split_top_level(arguments, ',')
        .into_iter()
        .zip(&action.parameters)
        .map(|(value, name)| Argument {
            name: name.clone(),
            value: decoder.value(value),
        })
        .collect()
}
