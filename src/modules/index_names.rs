use super::*;

pub(super) fn lifted_index_name<'a>(
    index: &str,
    declarations: &[Decl],
    arguments: impl IntoIterator<Item = &'a Expr>,
) -> String {
    let mut used = BTreeSet::new();
    for declaration in declarations {
        declaration_names(declaration, &mut used);
    }
    if !used.contains(index) && !index.starts_with("talia_") {
        return index.to_string();
    }
    for argument in arguments {
        expr_names(argument, &mut used);
    }
    (1..)
        .map(|count| generated_names::index(index, count))
        .find(|name| !used.contains(name))
        .expect("an unused name")
}

pub(super) fn value_names<'a>(values: impl IntoIterator<Item = &'a Expr>) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for value in values {
        expr_names(value, &mut names);
    }
    names
}

pub(super) fn lifted_index_type(
    domain: &Expr,
    owner: &ModuleData,
    owner_rewriter: &mut Rewriter<'_>,
) -> Result<Option<TypeSyntax>> {
    let Some(mut syntax) = domain_element_type(Some(domain), owner) else {
        return Ok(None);
    };
    owner_rewriter.type_syntax(&mut syntax)?;
    fn unranged(syntax: &mut TypeSyntax) {
        syntax.range = None;
        syntax.args.iter_mut().for_each(unranged);
    }
    unranged(&mut syntax);
    Ok(Some(syntax))
}

pub(super) fn type_index_parameter(declaration: &mut Decl, index: &str, syntax: &TypeSyntax) {
    let parameters = match &mut declaration.kind {
        DeclKind::Fn(function) => &mut function.parameters,
        DeclKind::Action(parameters, _)
        | DeclKind::Update(parameters, _)
        | DeclKind::Branch(parameters, _) => parameters,
        _ => return,
    };
    if let Some(first) = parameters.first_mut()
        && first.name == index
        && first.annotation.is_none()
    {
        first.annotation = Some(syntax.clone());
    }
}

pub(super) fn rename_index(expression: &mut Expr, from: &str, to: &str) {
    let rename = |value: &mut Expr| rename_index(value, from, to);
    match &mut expression.kind {
        ExprKind::Name(name) => {
            if name == from {
                *name = to.to_string();
            }
        }
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Prime(_) => {}
        ExprKind::Parenthesized(value)
        | ExprKind::After(value)
        | ExprKind::Unary(_, value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => rename(value),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            rename(left);
            rename(right);
        }
        ExprKind::Call(callee, arguments) => {
            rename(callee);
            arguments.iter_mut().for_each(rename);
        }
        ExprKind::Tuple(values) => values.iter_mut().for_each(rename),
        ExprKind::Record { copy, fields, .. } => {
            copy.iter_mut().for_each(|value| rename(value));
            fields.iter_mut().for_each(|(_, value, _)| rename(value));
        }
        ExprKind::Slice(value, low, high) => {
            rename(value);
            low.iter_mut().chain(high).for_each(|value| rename(value));
        }
        ExprKind::MapLiteral { spread, entries } => {
            spread.iter_mut().for_each(|value| rename(value));
            for (key, value) in entries {
                rename(key);
                rename(value);
            }
        }
        ExprKind::Map { binders, value } => {
            if !rename_binders(binders, from, to) {
                rename_block(value, from, to);
            }
        }
        ExprKind::SetFilter { binders, predicate }
        | ExprKind::ListFilter { binders, predicate } => {
            if !rename_binders(binders, from, to) {
                rename_block(predicate, from, to);
            }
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
            if !rename_binders(binders, from, to) {
                rename(value);
                if let Some(predicate) = predicate {
                    rename_block(predicate, from, to);
                }
            }
        }
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            rename(domain);
            if !binds(binder, pattern.as_ref(), from) {
                rename_block(value, from, to);
            }
        }
        ExprKind::Lambda(parameters, _, body) => {
            if !parameters.iter().any(|parameter| parameter.name == from) {
                rename_block(body, from, to);
            }
        }
        ExprKind::Case(value, arms) => {
            rename(value);
            for (pattern, arm) in arms {
                if !pattern_binds(pattern, from) {
                    rename_block(arm, from, to);
                }
            }
        }
        ExprKind::Temporal(_, body) => rename_block(body, from, to),
    }
}

fn rename_binders(binders: &mut [Binder], from: &str, to: &str) -> bool {
    for binder in binders {
        rename_index(&mut binder.domain, from, to);
        if binds(&binder.name, binder.pattern.as_ref(), from) {
            return true;
        }
    }
    false
}

pub(super) fn rename_block(block: &mut Block, from: &str, to: &str) {
    for (name, value) in &mut block.bindings {
        rename_index(value, from, to);
        if name == from {
            return;
        }
    }
    rename_index(&mut block.value, from, to);
}

fn binds(name: &str, pattern: Option<&Pattern>, wanted: &str) -> bool {
    match pattern {
        Some(pattern) => pattern_binds(pattern, wanted),
        None => name == wanted,
    }
}

fn pattern_binds(pattern: &Pattern, wanted: &str) -> bool {
    let mut names = BTreeSet::new();
    pattern_names(pattern, &mut names);
    names.contains(wanted)
}

fn pattern_names(pattern: &Pattern, output: &mut BTreeSet<String>) {
    match pattern {
        Pattern::Name(name) => {
            output.insert(name.clone());
        }
        Pattern::Tuple(values) => values.iter().for_each(|value| pattern_names(value, output)),
        Pattern::Constructor { name, fields, .. } => {
            output.insert(name.clone());
            for field in fields {
                output.insert(field.binding.clone());
            }
        }
    }
}

fn declaration_names(declaration: &Decl, output: &mut BTreeSet<String>) {
    output.insert(declaration.name.clone());
    match &declaration.kind {
        DeclKind::Enum(constructors) => output.extend(constructors.iter().cloned()),
        DeclKind::Record {
            constructor,
            fields,
        } => {
            output.insert(constructor.clone());
            params_names(fields, output);
        }
        DeclKind::Message(constructors) => {
            for constructor in constructors {
                output.insert(constructor.name.clone());
                params_names(&constructor.fields, output);
            }
        }
        DeclKind::Param(annotation) => type_names(annotation.as_ref(), output),
        DeclKind::Const(value, annotation) => {
            expr_names(value, output);
            type_names(annotation.as_ref(), output);
        }
        DeclKind::Derived(value) => expr_names(value, output),
        DeclKind::State { domain, annotation } => {
            domain.iter().for_each(|value| expr_names(value, output));
            type_names(annotation.as_ref(), output);
        }
        DeclKind::Fn(function) => {
            params_names(&function.parameters, output);
            type_names(function.result.as_ref(), output);
            for value in function.requires.iter().chain(&function.decreases) {
                expr_names(value, output);
            }
            block_names(&function.body, output);
        }
        DeclKind::Action(parameters, body)
        | DeclKind::Update(parameters, body)
        | DeclKind::Branch(parameters, body) => {
            params_names(parameters, output);
            statement_names(body, output);
        }
        DeclKind::Init(body) | DeclKind::Step(body) => statement_names(body, output),
        DeclKind::Property(_, block) | DeclKind::Assume(block) => block_names(block, output),
        DeclKind::Spec {
            body,
            fairness,
            action_constraints,
            ..
        } => {
            body.iter().for_each(|block| block_names(block, output));
            for clause in fairness {
                expr_names(&clause.target, output);
            }
            for clause in action_constraints {
                expr_names(&clause.value, output);
            }
        }
        DeclKind::Scenario { values, .. } => {
            for (name, value) in values {
                output.insert(name.clone());
                expr_names(value, output);
            }
        }
    }
}

fn params_names(parameters: &[Param], output: &mut BTreeSet<String>) {
    for parameter in parameters {
        output.insert(parameter.name.clone());
        type_names(parameter.annotation.as_ref(), output);
    }
}

fn type_names(syntax: Option<&TypeSyntax>, output: &mut BTreeSet<String>) {
    let Some(syntax) = syntax else {
        return;
    };
    if let Some(bounds) = &syntax.range {
        expr_names(&bounds.0, output);
        expr_names(&bounds.1, output);
    }
    for argument in &syntax.args {
        type_names(Some(argument), output);
    }
}

fn statement_names(statements: &[Stmt], output: &mut BTreeSet<String>) {
    for statement in statements {
        match &statement.kind {
            StmtKind::Require(value) | StmtKind::Invoke(value) => expr_names(value, output),
            StmtKind::Assert { condition, .. } => block_names(condition, output),
            StmtKind::Let(name, value) => {
                output.insert(name.clone());
                expr_names(value, output);
            }
            StmtKind::Next(next) => {
                next.updates
                    .iter()
                    .for_each(|update| update_names(update, output));
                next.fragments
                    .iter()
                    .for_each(|value| expr_names(value, output));
            }
            StmtKind::Init(update) | StmtKind::Write(update) => update_names(update, output),
            StmtKind::Choose { binder, body } => {
                if let Some((name, pattern, domain, _)) = binder {
                    output.insert(name.clone());
                    pattern
                        .iter()
                        .for_each(|value| pattern_names(value, output));
                    expr_names(domain, output);
                }
                statement_names(body, output);
            }
            StmtKind::Inline(body) => statement_names(body, output),
        }
    }
}

fn update_names(update: &Update, output: &mut BTreeSet<String>) {
    expr_names(&update.target, output);
    expr_names(&update.value, output);
    update
        .guard
        .iter()
        .for_each(|value| expr_names(value, output));
}

fn block_names(block: &Block, output: &mut BTreeSet<String>) {
    for (name, value) in &block.bindings {
        output.insert(name.clone());
        expr_names(value, output);
    }
    expr_names(&block.value, output);
}

fn binder_names(binders: &[Binder], output: &mut BTreeSet<String>) {
    for binder in binders {
        output.insert(binder.name.clone());
        binder
            .pattern
            .iter()
            .for_each(|value| pattern_names(value, output));
        expr_names(&binder.domain, output);
    }
}

fn expr_names(expression: &Expr, output: &mut BTreeSet<String>) {
    let mut visit = |value: &Expr| expr_names(value, output);
    match &expression.kind {
        ExprKind::Name(name) | ExprKind::Prime(name) => {
            output.insert(name.clone());
        }
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::String(_) | ExprKind::Unreachable(_) => {}
        ExprKind::Parenthesized(value)
        | ExprKind::After(value)
        | ExprKind::Unary(_, value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => visit(value),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            visit(left);
            visit(right);
        }
        ExprKind::Call(callee, arguments) => {
            visit(callee);
            arguments.iter().for_each(visit);
        }
        ExprKind::Tuple(values) => values.iter().for_each(visit),
        ExprKind::Record { copy, fields, .. } => {
            copy.iter().for_each(|value| visit(value));
            fields.iter().for_each(|(_, value, _)| visit(value));
        }
        ExprKind::Slice(value, low, high) => {
            visit(value);
            low.iter().chain(high).for_each(|value| visit(value));
        }
        ExprKind::MapLiteral { spread, entries } => {
            spread.iter().for_each(|value| visit(value));
            for (key, value) in entries {
                visit(key);
                visit(value);
            }
        }
        ExprKind::Map { binders, value } => {
            binder_names(binders, output);
            block_names(value, output);
        }
        ExprKind::SetFilter { binders, predicate }
        | ExprKind::ListFilter { binders, predicate } => {
            binder_names(binders, output);
            block_names(predicate, output);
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
            binder_names(binders, output);
            expr_names(value, output);
            predicate
                .iter()
                .for_each(|block| block_names(block, output));
        }
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            output.insert(binder.clone());
            pattern
                .iter()
                .for_each(|value| pattern_names(value, output));
            expr_names(domain, output);
            block_names(value, output);
        }
        ExprKind::Lambda(parameters, result, body) => {
            params_names(parameters, output);
            type_names(result.as_ref(), output);
            block_names(body, output);
        }
        ExprKind::Case(value, arms) => {
            expr_names(value, output);
            for (pattern, arm) in arms {
                pattern_names(pattern, output);
                block_names(arm, output);
            }
        }
        ExprKind::Temporal(_, body) => block_names(body, output),
    }
}

pub(super) fn pattern_names_mut(pattern: &mut Pattern) -> Vec<&mut String> {
    match pattern {
        Pattern::Name(name) if !Pattern::names_constructor(name) => vec![name],
        Pattern::Name(_) => Vec::new(),
        Pattern::Tuple(values) => values.iter_mut().flat_map(pattern_names_mut).collect(),
        Pattern::Constructor { fields, .. } => {
            fields.iter_mut().map(|field| &mut field.binding).collect()
        }
    }
}
