use super::*;

pub(super) fn literal(expression: &Expr) -> Result<Scalar, String> {
    match &expression.unparenthesized().kind {
        ExprKind::Bool(value) => Ok(Scalar::Boolean(*value)),
        ExprKind::Int(value) => Ok(Scalar::Integer(value.parse()?)),
        ExprKind::Unary(operator, inner) if operator == "-" => {
            match &inner.unparenthesized().kind {
                ExprKind::Int(value) => Ok(Scalar::Integer(format!("-{value}").parse()?)),
                _ => {
                    Err("certification internal error: non-integer negation passed coverage".into())
                }
            }
        }
        _ => Err("certification internal error: non-literal passed coverage".into()),
    }
}

pub(super) fn target(
    update: &Update,
    names: &std::collections::BTreeMap<&str, usize>,
) -> Result<usize, String> {
    let ExprKind::Name(name) = &update.target.unparenthesized().kind else {
        return Err("certification internal error: non-scalar target passed coverage".into());
    };
    names
        .get(name.as_str())
        .copied()
        .ok_or_else(|| format!("certification internal error: unknown state `{name}`"))
}

pub(super) fn rhs(
    expression: &Expr,
    names: &std::collections::BTreeMap<&str, usize>,
) -> Result<Rhs, String> {
    if let ExprKind::Name(name) = &expression.unparenthesized().kind {
        return names
            .get(name.as_str())
            .copied()
            .map(Rhs::Read)
            .ok_or_else(|| format!("certification internal error: unknown read `{name}`"));
    }
    Ok(Rhs::Literal(literal(expression)?))
}

pub(super) fn format_coverage(
    issues: &[CoverageIssue],
    names: &crate::modules::NameTable,
) -> String {
    let mut message = format!(
        "certification requires the scalar-update subset; found {} unsupported construct{}:",
        issues.len(),
        if issues.len() == 1 { "" } else { "s" }
    );
    for item in issues {
        message.push_str(&format!(
            "\n  {}:{}:{}: {}",
            item.span.file,
            item.span.line,
            item.span.column,
            names.translate_text(&item.construct)
        ));
    }
    message
}

pub fn packet(authored: &[Decl], checked: &Checked) -> Result<Packet, String> {
    let expanded;
    let authored = if authored
        .iter()
        .any(|declaration| matches!(declaration.kind, DeclKind::Spec { .. }))
    {
        authored
    } else {
        expanded = authored
            .iter()
            .cloned()
            .chain(
                checked
                    .declarations
                    .iter()
                    .filter(|declaration| matches!(declaration.kind, DeclKind::Spec { .. }))
                    .cloned(),
            )
            .collect::<Vec<_>>();
        &expanded
    };
    let issues = coverage(authored);
    if !issues.is_empty() {
        return Err(format_coverage(&issues, &checked.names));
    }
    let names = checked
        .declarations
        .iter()
        .filter_map(|declaration| {
            matches!(declaration.kind, DeclKind::State { .. }).then_some(declaration.name.clone())
        })
        .collect::<Vec<_>>();
    let mut index = std::collections::BTreeMap::new();
    for (slot, name) in names.iter().enumerate() {
        index.entry(name.as_str()).or_insert(slot);
    }
    let initial_statements = checked
        .declarations
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Init(statements) => Some(statements),
            _ => None,
        })
        .ok_or("certification internal error: missing init")?;
    let mut initial = vec![None; names.len()];
    for statement in initial_statements {
        let StmtKind::Init(update) = &statement.kind else {
            return Err("certification internal error: non-direct init passed coverage".into());
        };
        initial[target(update, &index)?] = Some(literal(&update.value)?);
    }
    let initial = initial
        .into_iter()
        .map(|value| {
            value.ok_or_else(|| "certification internal error: missing scalar initializer".into())
        })
        .collect::<Result<Vec<_>, String>>()?;
    let step = checked
        .declarations
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Step(statements) => Some(statements),
            _ => None,
        })
        .ok_or("certification internal error: missing step")?;
    let [
        Stmt {
            kind: StmtKind::Next(next),
            ..
        },
    ] = step.as_slice()
    else {
        return Err("certification internal error: non-direct step passed coverage".into());
    };
    let mut slots = (0..names.len())
        .map(|key| Slot { key, rhs: None })
        .collect::<Vec<_>>();
    for update in &next.updates {
        slots[target(update, &index)?].rhs = Some(rhs(&update.value, &index)?);
    }
    let output = scalar_isle::lower(&slots);
    Ok(Packet {
        format: 1,
        state_names: names,
        initial,
        input: slots,
        output,
    })
}
