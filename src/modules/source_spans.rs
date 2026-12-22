use super::*;
type Visit<'a> = dyn FnMut(&mut Span) + 'a;

pub(super) fn module(module: &mut parser::Module, visit: &mut Visit<'_>) {
    for usage in &mut module.uses {
        visit(&mut usage.span);
    }
    for instance in &mut module.instances {
        visit(&mut instance.span);
        visit(&mut instance.name_span);
        if let Some((_, domain)) = &mut instance.index {
            expr(domain, visit);
        }
        for (_, value) in instance.arguments.iter_mut().chain(&mut instance.mappings) {
            expr(value, visit);
        }
    }
    declarations(&mut module.declarations, visit);
}

pub(super) fn names(names: &mut NameTable, visit: &mut Visit<'_>) {
    relocate_names(names, visit, &mut BTreeMap::new());
}

fn relocate_names(
    names: &mut NameTable,
    visit: &mut Visit<'_>,
    memo: &mut BTreeMap<usize, (NameTable, NameTable)>,
) {
    let identity = names.source_map_identity();
    if let Some((_, relocated)) = memo.get(&identity) {
        *names = relocated.clone();
        return;
    }
    let original = names.clone();
    names.permutation_arguments = std::mem::take(&mut names.permutation_arguments)
        .into_iter()
        .map(|(mut span, text)| {
            visit(&mut span);
            (span, text)
        })
        .collect();
    for (span, _) in &mut names.instance_arguments {
        visit(span);
    }
    for warning in &mut names.cost_warnings {
        visit(&mut warning.span);
    }
    for job in names.mapped_assert_paths.values_mut() {
        visit(&mut job.place);
    }
    for span in names.instances.values_mut() {
        visit(span);
    }
    for assumption in names.instance_assumptions.values_mut() {
        visit(&mut assumption.span);
        for site in &mut assumption.sites {
            visit(&mut site.span);
        }
    }
    if let Some(rewrites) = &mut names.authored_precedence_rewrites {
        for rewrite in rewrites {
            visit(&mut rewrite.span);
            for span in &mut rewrite.parenthesize {
                visit(span);
            }
        }
    }
    for mapped in names.mapped_instances.values_mut() {
        mapped.tla_declarations.relocate(visit);
        relocate_names(&mut mapped.tla_names, visit, memo);
        for value in &mut mapped.symmetry_mappings {
            expr(value, visit);
        }
        for values in mapped.symmetry_fairness.values_mut() {
            for value in values {
                expr(value, visit);
            }
        }
    }
    memo.insert(identity, (original, names.clone()));
}

fn named(names: &mut [SpannedName], visit: &mut Visit<'_>) {
    for name in names {
        visit(&mut name.span);
    }
}

fn parameters(parameters: &mut [Param], visit: &mut Visit<'_>) {
    for parameter in parameters {
        visit(&mut parameter.span);
        if let Some(annotation) = &mut parameter.annotation {
            ty(annotation, visit);
        }
    }
}

pub(super) fn ty(annotation: &mut TypeSyntax, visit: &mut Visit<'_>) {
    visit(&mut annotation.span);
    for argument in &mut annotation.args {
        ty(argument, visit);
    }
    if let Some(bounds) = &mut annotation.range {
        expr(&mut bounds.0, visit);
        expr(&mut bounds.1, visit);
    }
}

pub(crate) fn declarations(declarations: &mut [Decl], visit: &mut Visit<'_>) {
    for declaration in declarations {
        visit(&mut declaration.span);
        visit(&mut declaration.name_span);
        named(&mut declaration.type_parameters, visit);
        for expectation in &mut declaration.expectations {
            visit(&mut expectation.span);
            for span in &mut expectation.target_spans {
                visit(span);
            }
        }
        for allowance in &mut declaration.allowances {
            visit(&mut allowance.span);
        }
        if let Some(process) = &mut declaration.process {
            named(&mut process.unreached, visit);
        }
        match &mut declaration.kind {
            DeclKind::Enum(_) => {}
            DeclKind::Record { fields, .. } => parameters(fields, visit),
            DeclKind::Message(constructors) => {
                for constructor in constructors {
                    visit(&mut constructor.span);
                    parameters(&mut constructor.fields, visit);
                }
            }
            DeclKind::Param(annotation) => {
                if let Some(annotation) = annotation {
                    ty(annotation, visit);
                }
            }
            DeclKind::Const(value, annotation) => {
                expr(value, visit);
                if let Some(annotation) = annotation {
                    ty(annotation, visit);
                }
            }
            DeclKind::Derived(value) => expr(value, visit),
            DeclKind::State { domain, annotation } => {
                if let Some(value) = domain {
                    expr(value, visit);
                }
                if let Some(annotation) = annotation {
                    ty(annotation, visit);
                }
            }
            DeclKind::Init(body) | DeclKind::Step(body) => statements(body, visit),
            DeclKind::Fn(function) => {
                parameters(&mut function.parameters, visit);
                if let Some(annotation) = &mut function.result {
                    ty(annotation, visit);
                }
                if let Some(value) = &mut function.requires {
                    expr(value, visit);
                }
                if let Some(value) = &mut function.decreases {
                    expr(value, visit);
                }
                block(&mut function.body, visit);
            }
            DeclKind::Action(params, body)
            | DeclKind::Update(params, body)
            | DeclKind::Branch(params, body) => {
                parameters(params, visit);
                statements(body, visit);
            }
            DeclKind::Property(_, value) | DeclKind::Assume(value) => block(value, visit),
            DeclKind::Scenario { values, .. } => {
                for (_, value) in values {
                    expr(value, visit);
                }
            }
            DeclKind::Spec {
                body,
                fairness,
                refinements,
                symmetry,
                runs,
                constraints,
                action_constraints,
                view,
                checks,
                ..
            } => {
                if let Some(body) = body {
                    block(body, visit);
                }
                for clause in fairness {
                    expr(&mut clause.target, visit);
                    visit(&mut clause.span);
                    if let Some(variables) = &mut clause.variables {
                        named(variables, visit);
                    }
                }
                for clause in refinements {
                    visit(&mut clause.target.span);
                    visit(&mut clause.span);
                    for fair in &mut clause.fairness {
                        visit(&mut fair.span);
                    }
                }
                if let Some(clause) = symmetry {
                    visit(&mut clause.span);
                    named(&mut clause.sets, visit);
                }
                for clause in runs {
                    visit(&mut clause.span);
                    named(&mut clause.scenarios, visit);
                }
                for clause in constraints.iter_mut().chain(view.iter_mut()) {
                    visit(&mut clause.span);
                    visit(&mut clause.target.span);
                }
                for clause in action_constraints {
                    visit(&mut clause.span);
                    expr(&mut clause.value, visit);
                }
                for clause in checks {
                    visit(&mut clause.span);
                    named(&mut clause.properties, visit);
                }
            }
        }
    }
}

fn update(update: &mut Update, visit: &mut Visit<'_>) {
    visit(&mut update.span);
    expr(&mut update.target, visit);
    expr(&mut update.value, visit);
    if let Some(guard) = &mut update.guard {
        expr(guard, visit);
    }
}

fn statements(body: &mut [Stmt], visit: &mut Visit<'_>) {
    for statement in body {
        visit(&mut statement.span);
        match &mut statement.kind {
            StmtKind::Require(value) | StmtKind::Let(_, value) | StmtKind::Invoke(value) => {
                expr(value, visit)
            }
            StmtKind::Assert {
                name_span,
                condition,
                ..
            } => {
                visit(name_span);
                block(condition, visit);
            }
            StmtKind::Next(next) => {
                for value in &mut next.updates {
                    update(value, visit);
                }
                for write in &mut next.authored_updates {
                    visit(&mut write.target);
                }
                for fragment in &mut next.fragments {
                    expr(fragment, visit);
                }
            }
            StmtKind::Init(value) | StmtKind::Write(value) => update(value, visit),
            StmtKind::Choose { binder, body } => {
                if let Some((_, pat, domain, span)) = binder {
                    visit(span);
                    expr(domain, visit);
                    if let Some(pat) = pat {
                        pattern(pat, visit);
                    }
                }
                statements(body, visit);
            }
            StmtKind::Inline(body) => statements(body, visit),
        }
    }
}

fn block(block: &mut Block, visit: &mut Visit<'_>) {
    visit(&mut block.span);
    for (_, value) in &mut block.bindings {
        expr(value, visit);
    }
    expr(&mut block.value, visit);
}

fn pattern(pattern: &mut Pattern, visit: &mut Visit<'_>) {
    match pattern {
        Pattern::Name(_) => {}
        Pattern::Tuple(patterns) => {
            for pat in patterns {
                self::pattern(pat, visit);
            }
        }
        Pattern::Constructor { fields, .. } => {
            for field in fields {
                visit(&mut field.span);
            }
        }
    }
}

fn binders(binders: &mut [Binder], visit: &mut Visit<'_>) {
    for binder in binders {
        visit(&mut binder.span);
        expr(&mut binder.domain, visit);
        if let Some(pat) = &mut binder.pattern {
            pattern(pat, visit);
        }
    }
}

pub(crate) fn expr(expression: &mut Expr, visit: &mut Visit<'_>) {
    crate::stack::maybe_grow(|| expr_inner(expression, visit));
}

fn expr_inner(expression: &mut Expr, visit: &mut Visit<'_>) {
    visit(&mut expression.span);
    match &mut expression.kind {
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_)
        | ExprKind::Prime(_) => {}
        ExprKind::Unary(_, value)
        | ExprKind::Parenthesized(value)
        | ExprKind::After(value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => expr(value, visit),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            expr(left, visit);
            expr(right, visit);
        }
        ExprKind::Call(callee, arguments) => {
            expr(callee, visit);
            for argument in arguments {
                expr(argument, visit);
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                expr(value, visit);
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                expr(copy, visit);
            }
            for (_, value, span) in fields {
                expr(value, visit);
                visit(span);
            }
        }
        ExprKind::Slice(value, start, stop) => {
            expr(value, visit);
            for bound in start.iter_mut().chain(stop.iter_mut()) {
                expr(bound, visit);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                expr(spread, visit);
            }
            for (key, value) in entries {
                expr(key, visit);
                expr(value, visit);
            }
        }
        ExprKind::Map { binders: bs, value }
        | ExprKind::SetFilter {
            binders: bs,
            predicate: value,
        }
        | ExprKind::ListFilter {
            binders: bs,
            predicate: value,
        } => {
            binders(bs, visit);
            block(value, visit);
        }
        ExprKind::SetMap {
            binders: bs,
            value,
            predicate,
        }
        | ExprKind::ListMap {
            binders: bs,
            value,
            predicate,
        } => {
            binders(bs, visit);
            expr(value, visit);
            if let Some(predicate) = predicate {
                block(predicate, visit);
            }
        }
        ExprKind::Quant {
            binder_span,
            pattern: pat,
            domain,
            value,
            ..
        } => {
            visit(binder_span);
            if let Some(pat) = pat {
                pattern(pat, visit);
            }
            expr(domain, visit);
            block(value, visit);
        }
        ExprKind::Lambda(params, annotation, body) => {
            parameters(params, visit);
            if let Some(annotation) = annotation {
                ty(annotation, visit);
            }
            block(body, visit);
        }
        ExprKind::Case(value, arms) => {
            expr(value, visit);
            for (pat, arm) in arms {
                pattern(pat, visit);
                block(arm, visit);
            }
        }
        ExprKind::Temporal(_, body) => block(body, visit),
    }
}
