use super::*;
use crate::ast::{Function, Param};

pub(super) fn parameter_flow(function: &Function) -> BTreeMap<String, BTreeSet<usize>> {
    let mut flow = BTreeMap::<String, BTreeSet<usize>>::new();
    for (index, parameter) in function.parameters.iter().enumerate() {
        flow.entry(parameter.name.clone())
            .or_default()
            .insert(index);
    }
    let mut edges = Vec::<(String, Expr)>::new();
    block_sources(&function.body, &mut edges);
    visit_block(&function.body, &mut |expression| {
        sources(expression, &mut edges)
    });
    loop {
        let mut changed = false;
        for (name, source) in &edges {
            let mut reached = BTreeSet::new();
            visit_expr(source, &mut |expression| {
                if let ExprKind::Name(used) = &expression.kind
                    && let Some(indices) = flow.get(used)
                {
                    reached.extend(indices.iter().copied());
                }
            });
            let entry = flow.entry(name.clone()).or_default();
            let before = entry.len();
            entry.extend(reached);
            changed |= entry.len() != before;
        }
        if !changed {
            return flow;
        }
    }
}

fn sources(expression: &Expr, edges: &mut Vec<(String, Expr)>) {
    match &expression.kind {
        ExprKind::Lambda(_, _, body) => block_sources(body, edges),
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            edges.push((binder.clone(), (**domain).clone()));
            if let Some(pattern) = pattern {
                pattern_sources(pattern, domain, edges);
            }
            block_sources(value, edges);
        }
        ExprKind::Case(scrutinee, arms) => {
            for (pattern, arm) in arms {
                pattern_sources(pattern, scrutinee, edges);
                block_sources(arm, edges);
            }
        }
        ExprKind::Map { binders, value } => {
            binder_sources(binders, edges);
            block_sources(value, edges);
        }
        ExprKind::SetFilter { binders, predicate }
        | ExprKind::ListFilter { binders, predicate } => {
            binder_sources(binders, edges);
            block_sources(predicate, edges);
        }
        ExprKind::SetMap {
            binders, predicate, ..
        }
        | ExprKind::ListMap {
            binders, predicate, ..
        } => {
            binder_sources(binders, edges);
            if let Some(predicate) = predicate {
                block_sources(predicate, edges);
            }
        }
        _ => {}
    }
}

fn block_sources(block: &Block, edges: &mut Vec<(String, Expr)>) {
    for (name, value) in &block.bindings {
        edges.push((name.clone(), value.clone()));
    }
}

fn pattern_sources(pattern: &Pattern, source: &Expr, edges: &mut Vec<(String, Expr)>) {
    pattern_locals(pattern, &mut |name| {
        edges.push((name.to_string(), source.clone()))
    });
}

fn binder_sources(binders: &[Binder], edges: &mut Vec<(String, Expr)>) {
    for binder in binders {
        edges.push((binder.name.clone(), binder.domain.clone()));
        if let Some(pattern) = &binder.pattern {
            pattern_sources(pattern, &binder.domain, edges);
        }
    }
}

pub(super) fn binds(declaration: &Decl, name: &str) -> bool {
    let mut found = false;
    let mut add = |bound: &str| found |= bound == name;
    for_each_local(declaration, &mut add);
    found
}

fn for_each_local(declaration: &Decl, add: &mut impl FnMut(&str)) {
    let parameters: &[Param] = match &declaration.kind {
        DeclKind::Fn(function) => {
            block_locals(&function.body, &mut *add);
            function.parameters.as_slice()
        }
        DeclKind::Action(parameters, body)
        | DeclKind::Update(parameters, body)
        | DeclKind::Branch(parameters, body) => {
            statement_locals(body, &mut *add);
            parameters.as_slice()
        }
        DeclKind::Init(body) | DeclKind::Step(body) => {
            statement_locals(body, &mut *add);
            &[]
        }
        DeclKind::Property(_, block) | DeclKind::Assume(block) => {
            block_locals(block, &mut *add);
            &[]
        }
        _ => &[],
    };
    for parameter in parameters {
        add(&parameter.name);
    }
    visit_declaration(declaration, &mut |expression| {
        expression_locals(expression, &mut *add)
    });
}

fn block_locals(block: &Block, add: &mut impl FnMut(&str)) {
    for (name, _) in &block.bindings {
        add(name);
    }
}

fn statement_locals(statements: &[Stmt], add: &mut impl FnMut(&str)) {
    for statement in statements {
        match &statement.kind {
            StmtKind::Let(name, _) => add(name),
            StmtKind::Assert { condition, .. } => block_locals(condition, &mut *add),
            StmtKind::Choose { binder, body } => {
                if let Some((name, pattern, _, _)) = binder {
                    add(name);
                    if let Some(pattern) = pattern {
                        pattern_locals(pattern, &mut *add);
                    }
                }
                statement_locals(body, &mut *add);
            }
            StmtKind::Inline(body) => statement_locals(body, &mut *add),
            _ => {}
        }
    }
}

fn expression_locals(expression: &Expr, add: &mut impl FnMut(&str)) {
    let binders = match &expression.kind {
        ExprKind::Lambda(parameters, _, body) => {
            for parameter in parameters {
                add(&parameter.name);
            }
            block_locals(body, &mut *add);
            return;
        }
        ExprKind::Quant {
            binder,
            pattern,
            value,
            ..
        } => {
            add(binder);
            if let Some(pattern) = pattern {
                pattern_locals(pattern, &mut *add);
            }
            block_locals(value, &mut *add);
            return;
        }
        ExprKind::Case(_, arms) => {
            for (pattern, arm) in arms {
                pattern_locals(pattern, &mut *add);
                block_locals(arm, &mut *add);
            }
            return;
        }
        ExprKind::Map { binders, value } => {
            block_locals(value, &mut *add);
            binders
        }
        ExprKind::SetFilter { binders, predicate }
        | ExprKind::ListFilter { binders, predicate } => {
            block_locals(predicate, &mut *add);
            binders
        }
        ExprKind::SetMap {
            binders, predicate, ..
        }
        | ExprKind::ListMap {
            binders, predicate, ..
        } => {
            if let Some(predicate) = predicate {
                block_locals(predicate, &mut *add);
            }
            binders
        }
        _ => return,
    };
    for binder in binders {
        add(&binder.name);
        if let Some(pattern) = &binder.pattern {
            pattern_locals(pattern, &mut *add);
        }
    }
}

fn pattern_locals(pattern: &Pattern, add: &mut impl FnMut(&str)) {
    match pattern {
        Pattern::Name(name) => add(name),
        Pattern::Tuple(values) => {
            for value in values {
                pattern_locals(value, &mut *add);
            }
        }
        Pattern::Constructor { fields, .. } => {
            for field in fields {
                add(&field.binding);
            }
        }
    }
}
