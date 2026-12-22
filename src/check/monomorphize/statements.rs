use super::*;

pub(super) fn rewrite_statements(
    statements: &mut [Stmt],
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    type_names: &TypeNames,
    constructor_names: &ConstructorNames,
) -> Result<()> {
    for statement in statements {
        match &mut statement.kind {
            StmtKind::Require(value) | StmtKind::Invoke(value) | StmtKind::Let(_, value) => {
                rewrite_expr(value, checked, generic, type_names, constructor_names)?
            }
            StmtKind::Assert { condition, .. } => {
                rewrite_block(condition, checked, generic, type_names, constructor_names)?
            }
            StmtKind::Next(next) => {
                for update in &mut next.updates {
                    rewrite_expr(
                        &mut update.target,
                        checked,
                        generic,
                        type_names,
                        constructor_names,
                    )?;
                    rewrite_expr(
                        &mut update.value,
                        checked,
                        generic,
                        type_names,
                        constructor_names,
                    )?;
                    if let Some(guard) = &mut update.guard {
                        rewrite_expr(guard, checked, generic, type_names, constructor_names)?;
                    }
                }
                for fragment in &mut next.fragments {
                    rewrite_expr(fragment, checked, generic, type_names, constructor_names)?;
                }
            }
            StmtKind::Init(update) | StmtKind::Write(update) => {
                rewrite_expr(
                    &mut update.target,
                    checked,
                    generic,
                    type_names,
                    constructor_names,
                )?;
                rewrite_expr(
                    &mut update.value,
                    checked,
                    generic,
                    type_names,
                    constructor_names,
                )?;
                if let Some(guard) = &mut update.guard {
                    rewrite_expr(guard, checked, generic, type_names, constructor_names)?;
                }
            }
            StmtKind::Choose { binder, body } => {
                if let Some((_, pattern, domain, _)) = binder {
                    let element = collection_element(
                        checked.source_types.get(&domain.span).copied(),
                        checked,
                    );
                    rewrite_expr(domain, checked, generic, type_names, constructor_names)?;
                    if let Some(pattern) = pattern {
                        rewrite_pattern(pattern, element, checked, generic, constructor_names);
                    }
                }
                rewrite_statements(body, checked, generic, type_names, constructor_names)?;
            }
            StmtKind::Inline(body) => {
                rewrite_statements(body, checked, generic, type_names, constructor_names)?
            }
        }
    }
    Ok(())
}

pub(super) fn rewrite_block(
    block: &mut Block,
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
    type_names: &TypeNames,
    constructor_names: &ConstructorNames,
) -> Result<()> {
    for (_, value) in &mut block.bindings {
        rewrite_expr(value, checked, generic, type_names, constructor_names)?;
    }
    rewrite_expr(
        &mut block.value,
        checked,
        generic,
        type_names,
        constructor_names,
    )
}
