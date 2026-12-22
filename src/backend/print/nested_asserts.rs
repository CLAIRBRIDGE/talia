pub(super) fn without_asserts(mut declarations: Vec<crate::ast::Decl>) -> Vec<crate::ast::Decl> {
    use crate::ast::{DeclKind, Stmt, StmtKind};
    fn strip(statements: &mut Vec<Stmt>, removed: &mut Vec<String>) {
        statements.retain(|statement| match &statement.kind {
            StmtKind::Assert { name, .. } => {
                removed.push(name.clone());
                false
            }
            _ => true,
        });
        for statement in statements {
            if let StmtKind::Choose { body, .. } | StmtKind::Inline(body) = &mut statement.kind {
                strip(body, removed);
            }
        }
    }
    let mut removed = Vec::new();
    for declaration in &mut declarations {
        if let DeclKind::Action(_, body)
        | DeclKind::Update(_, body)
        | DeclKind::Branch(_, body)
        | DeclKind::Step(body) = &mut declaration.kind
        {
            strip(body, &mut removed);
        }
    }
    if removed.is_empty() {
        return declarations;
    }
    for declaration in &mut declarations {
        declaration.expectations.retain_mut(|expectation| {
            let kept = expectation
                .targets
                .iter()
                .map(|target| !removed.contains(target))
                .collect::<Vec<_>>();
            if kept.iter().all(|kept| *kept) {
                return true;
            }
            let mut keep = kept.iter();
            expectation.targets.retain(|_| *keep.next().unwrap());
            if expectation.target_spans.len() == kept.len() {
                let mut keep = kept.iter();
                expectation.target_spans.retain(|_| *keep.next().unwrap());
            }
            !expectation.targets.is_empty()
        });
        if let DeclKind::Spec { checks, .. } = &mut declaration.kind {
            for check in checks {
                check
                    .properties
                    .retain(|property| !removed.contains(&property.name));
            }
        }
    }
    declarations
}
