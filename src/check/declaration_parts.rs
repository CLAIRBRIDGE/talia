use crate::ast::{
    ActionConstraintClause, Binder, Block, Constructor, Decl, DeclKind, Expr, ExprKind,
    FairnessClause, Function, Next, Param, Pattern, Stmt, StmtKind, TypeSyntax, Update,
};

pub(crate) fn visit_declaration_parts(declaration: &Decl, visit: &mut impl FnMut(&Expr)) {
    let Decl {
        name: _,
        name_span: _,
        type_parameters: _,
        kind,
        span: _,
        public: _,
        expectations: _,
        allowances: _,
        env: _,
        synthetic_eval: _,
        process: _,
    } = declaration;
    match kind {
        DeclKind::Enum(_members) => {}
        DeclKind::Record {
            constructor: _,
            fields,
        } => parameters(fields, visit),
        DeclKind::Message(constructors) => {
            for Constructor {
                name: _,
                fields,
                span: _,
            } in constructors
            {
                parameters(fields, visit);
            }
        }
        DeclKind::Param(annotation) => optional_type(annotation, visit),
        DeclKind::Const(value, annotation) => {
            optional_type(annotation, visit);
            expression(value, visit);
        }
        DeclKind::Derived(value) => expression(value, visit),
        DeclKind::State { domain, annotation } => {
            if let Some(domain) = domain {
                expression(domain, visit);
            }
            optional_type(annotation, visit);
        }
        DeclKind::Init(body) | DeclKind::Step(body) => statements(body, visit),
        DeclKind::Fn(Function {
            parameters: declared,
            result,
            requires,
            decreases,
            body,
        }) => {
            parameters(declared, visit);
            optional_type(result, visit);
            for value in [requires, decreases].into_iter().flatten() {
                expression(value, visit);
            }
            block(body, visit);
        }
        DeclKind::Action(declared, body)
        | DeclKind::Update(declared, body)
        | DeclKind::Branch(declared, body) => {
            parameters(declared, visit);
            statements(body, visit);
        }
        DeclKind::Property(_, body) | DeclKind::Assume(body) => block(body, visit),
        DeclKind::Spec {
            alias: _,
            body,
            fairness,
            refinements: _,
            symmetry: _,
            runs: _,
            constraints: _,
            action_constraints,
            view: _,
            checks: _,
        } => {
            if let Some(body) = body {
                block(body, visit);
            }
            for FairnessClause {
                strong: _,
                target,
                variables: _,
                span: _,
            } in fairness
            {
                expression(target, visit);
            }
            for ActionConstraintClause { value, span: _ } in action_constraints {
                expression(value, visit);
            }
        }
        DeclKind::Scenario { spec: _, values } => {
            for (_name, value) in values {
                expression(value, visit);
            }
        }
    }
}

fn parameters(values: &[Param], visit: &mut impl FnMut(&Expr)) {
    for Param {
        name: _,
        annotation,
        span: _,
    } in values
    {
        optional_type(annotation, visit);
    }
}

fn optional_type(value: &Option<TypeSyntax>, visit: &mut impl FnMut(&Expr)) {
    if let Some(value) = value {
        type_syntax(value, visit);
    }
}

fn type_syntax(value: &TypeSyntax, visit: &mut impl FnMut(&Expr)) {
    let TypeSyntax {
        name: _,
        args,
        range,
        span: _,
    } = value;
    for argument in args {
        type_syntax(argument, visit);
    }
    if let Some(bounds) = range {
        let (low, high) = &**bounds;
        expression(low, visit);
        expression(high, visit);
    }
}

fn block(value: &Block, visit: &mut impl FnMut(&Expr)) {
    let Block {
        bindings,
        value,
        span: _,
    } = value;
    for (_name, bound) in bindings {
        expression(bound, visit);
    }
    expression(value, visit);
}

fn update(value: &Update, visit: &mut impl FnMut(&Expr)) {
    let Update {
        target,
        value,
        guard,
        uniform: _,
        primed: _,
        span: _,
    } = value;
    expression(target, visit);
    expression(value, visit);
    if let Some(guard) = guard {
        expression(guard, visit);
    }
}

fn statements(values: &[Stmt], visit: &mut impl FnMut(&Expr)) {
    for Stmt { kind, span: _ } in values {
        match kind {
            StmtKind::Require(value) | StmtKind::Let(_, value) | StmtKind::Invoke(value) => {
                expression(value, visit)
            }
            StmtKind::Assert {
                name: _,
                name_span: _,
                condition,
            } => block(condition, visit),
            StmtKind::Next(Next {
                updates,
                authored_updates: _,
                fragments,
                conditional: _,
            }) => {
                for value in updates {
                    update(value, visit);
                }
                for fragment in fragments {
                    expression(fragment, visit);
                }
            }
            StmtKind::Init(value) | StmtKind::Write(value) => update(value, visit),
            StmtKind::Choose { binder, body } => {
                if let Some((_name, pattern, domain, _span)) = binder {
                    expression(domain, visit);
                    if let Some(value) = pattern {
                        pattern_names(value);
                    }
                }
                statements(body, visit);
            }
            StmtKind::Inline(body) => statements(body, visit),
        }
    }
}

fn binders(values: &[Binder], visit: &mut impl FnMut(&Expr)) {
    for Binder {
        name: _,
        span: _,
        pattern,
        domain,
    } in values
    {
        expression(domain, visit);
        if let Some(value) = pattern {
            pattern_names(value);
        }
    }
}

fn pattern_names(value: &Pattern) {
    match value {
        Pattern::Name(_) => {}
        Pattern::Tuple(values) => values.iter().for_each(pattern_names),
        Pattern::Constructor {
            name: _,
            fields: _,
            rest: _,
        } => {}
    }
}

fn expression(value: &Expr, visit: &mut impl FnMut(&Expr)) {
    crate::stack::maybe_grow(|| expression_parts(value, visit));
}

fn expression_parts(value: &Expr, visit: &mut impl FnMut(&Expr)) {
    visit(value);
    let Expr { kind, span: _ } = value;
    match kind {
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_)
        | ExprKind::Prime(_) => {}
        ExprKind::Parenthesized(inner)
        | ExprKind::After(inner)
        | ExprKind::Unary(_, inner)
        | ExprKind::Member(inner, _)
        | ExprKind::Position(inner, _) => expression(inner, visit),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            expression(left, visit);
            expression(right, visit);
        }
        ExprKind::Call(callee, arguments) => {
            expression(callee, visit);
            for argument in arguments {
                expression(argument, visit);
            }
        }
        ExprKind::Tuple(values) => {
            for inner in values {
                expression(inner, visit);
            }
        }
        ExprKind::Record {
            constructor: _,
            copy,
            fields,
        } => {
            if let Some(copy) = copy {
                expression(copy, visit);
            }
            for (_name, inner, _span) in fields {
                expression(inner, visit);
            }
        }
        ExprKind::Slice(inner, low, high) => {
            expression(inner, visit);
            for limit in [low, high].into_iter().flatten() {
                expression(limit, visit);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                expression(spread, visit);
            }
            for (key, inner) in entries {
                expression(key, visit);
                expression(inner, visit);
            }
        }
        ExprKind::Map {
            binders: bound,
            value: body,
        }
        | ExprKind::SetFilter {
            binders: bound,
            predicate: body,
        }
        | ExprKind::ListFilter {
            binders: bound,
            predicate: body,
        } => {
            binders(bound, visit);
            block(body, visit);
        }
        ExprKind::SetMap {
            binders: bound,
            value: inner,
            predicate,
        }
        | ExprKind::ListMap {
            binders: bound,
            value: inner,
            predicate,
        } => {
            binders(bound, visit);
            expression(inner, visit);
            if let Some(predicate) = predicate {
                block(predicate, visit);
            }
        }
        ExprKind::Quant {
            universal: _,
            binder: _,
            binder_span: _,
            pattern,
            domain,
            value: body,
            temporal: _,
        } => {
            expression(domain, visit);
            if let Some(pattern) = pattern {
                pattern_names(pattern);
            }
            block(body, visit);
        }
        ExprKind::Lambda(declared, result, body) => {
            parameters(declared, visit);
            optional_type(result, visit);
            block(body, visit);
        }
        ExprKind::Case(inner, arms) => {
            expression(inner, visit);
            for (pattern, arm) in arms {
                pattern_names(pattern);
                block(arm, visit);
            }
        }
        ExprKind::Temporal(_operator, body) => block(body, visit),
    }
}
