use super::*;

pub fn references(d: &Decl) -> BTreeSet<String> {
    fn bind_pattern(pattern: &Pattern, bound: &mut BTreeSet<String>) {
        match pattern {
            Pattern::Name(name) => {
                if name != "_" {
                    bound.insert(name.clone());
                }
            }
            Pattern::Tuple(elements) => {
                for element in elements {
                    bind_pattern(element, bound);
                }
            }
            Pattern::Constructor { fields, .. } => bound.extend(
                fields
                    .iter()
                    .filter(|field| field.binding != "_")
                    .map(|field| field.binding.clone()),
            ),
        }
    }
    fn expr(e: &Expr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
        match &e.kind {
            ExprKind::Name(n) => {
                if !bound.contains(n) {
                    out.insert(n.clone());
                }
            }
            ExprKind::Unary(_, a) | ExprKind::Member(a, _) | ExprKind::Position(a, _) => {
                expr(a, bound, out)
            }
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                expr(a, bound, out);
                expr(b, bound, out);
            }
            ExprKind::Slice(value, start, stop) => {
                expr(value, bound, out);
                for bound_value in [start.as_deref(), stop.as_deref()].into_iter().flatten() {
                    expr(bound_value, bound, out);
                }
            }
            ExprKind::Call(f, a) => {
                expr(f, bound, out);
                for e in a {
                    expr(e, bound, out);
                }
            }
            ExprKind::Tuple(values) => {
                for value in values {
                    expr(value, bound, out);
                }
            }
            ExprKind::Record { copy, fields, .. } => {
                if let Some(copy) = copy {
                    expr(copy, bound, out);
                }
                for (_, value, _) in fields {
                    expr(value, bound, out);
                }
            }
            ExprKind::MapLiteral { spread, entries } => {
                if let Some(spread) = spread {
                    expr(spread, bound, out);
                }
                for (key, value) in entries {
                    expr(key, bound, out);
                    expr(value, bound, out);
                }
            }
            ExprKind::Quant {
                binder,
                pattern,
                domain,
                value,
                ..
            } => {
                expr(domain, bound, out);
                let mut b = bound.clone();
                if let Some(pattern) = pattern {
                    bind_pattern(pattern, &mut b);
                } else {
                    b.insert(binder.clone());
                }
                block(value, &b, out);
            }
            ExprKind::Map { binders, value }
            | ExprKind::SetFilter {
                binders,
                predicate: value,
            } => {
                let mut b = bound.clone();
                for Binder {
                    name,
                    pattern,
                    domain,
                    ..
                } in binders
                {
                    expr(domain, &b, out);
                    if let Some(pattern) = pattern {
                        bind_pattern(pattern, &mut b);
                    } else {
                        b.insert(name.clone());
                    }
                }
                block(value, &b, out);
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => {
                let mut b = bound.clone();
                for Binder {
                    name,
                    pattern,
                    domain,
                    ..
                } in binders
                {
                    expr(domain, &b, out);
                    if let Some(pattern) = pattern {
                        bind_pattern(pattern, &mut b);
                    } else {
                        b.insert(name.clone());
                    }
                }
                if let Some(predicate) = predicate {
                    block(predicate, &b, out);
                }
                expr(value, &b, out);
            }
            ExprKind::Lambda(args, _, body) => {
                let mut b = bound.clone();
                b.extend(args.iter().map(|a| a.name.clone()));
                block(body, &b, out);
            }
            ExprKind::Case(v, arms) => {
                expr(v, bound, out);
                for (pattern, body) in arms {
                    let mut arm_bound = bound.clone();
                    bind_pattern(pattern, &mut arm_bound);
                    block(body, &arm_bound, out);
                }
            }
            ExprKind::Temporal(_, b) => block(b, bound, out),
            _ => {}
        }
    }
    fn block(b: &Block, outer: &BTreeSet<String>, out: &mut BTreeSet<String>) {
        let mut bound = outer.clone();
        for (n, e) in &b.bindings {
            expr(e, &bound, out);
            bound.insert(n.clone());
        }
        expr(&b.value, &bound, out);
    }
    fn updates(us: &[Update], bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
        for u in us {
            if let ExprKind::Index(_, k) = &u.target.kind {
                expr(k, bound, out);
            }
            expr(&u.value, bound, out);
            if let Some(guard) = &u.guard {
                expr(guard, bound, out);
            }
        }
    }
    fn body(ss: &[Stmt], outer: &BTreeSet<String>, out: &mut BTreeSet<String>) {
        let mut bound = outer.clone();
        for s in ss {
            match &s.kind {
                StmtKind::Require(e) | StmtKind::Invoke(e) => expr(e, &bound, out),
                StmtKind::Assert { condition, .. } => block(condition, &bound, out),
                StmtKind::Let(n, e) => {
                    expr(e, &bound, out);
                    bound.insert(n.clone());
                }
                StmtKind::Next(next) => {
                    updates(&next.updates, &bound, out);
                    for fragment in &next.fragments {
                        expr(fragment, &bound, out);
                    }
                }
                StmtKind::Init(update) | StmtKind::Write(update) => {
                    updates(std::slice::from_ref(update), &bound, out)
                }
                StmtKind::Inline(b) => body(b, &bound, out),
                StmtKind::Choose { binder, body: b } => {
                    let mut inner = bound.clone();
                    if let Some((n, pattern, e, _)) = binder {
                        expr(e, &bound, out);
                        if let Some(Pattern::Constructor { fields, .. }) = pattern {
                            inner.extend(
                                fields
                                    .iter()
                                    .filter(|field| field.binding != "_")
                                    .map(|field| field.binding.clone()),
                            );
                        } else {
                            inner.insert(n.clone());
                        }
                    }
                    body(b, &inner, out);
                }
            }
        }
    }
    let mut out = BTreeSet::new();
    let empty = BTreeSet::new();
    match &d.kind {
        DeclKind::Const(e, _) | DeclKind::Derived(e) => expr(e, &empty, &mut out),
        DeclKind::State { domain, annotation } => {
            if let Some(e) = domain {
                expr(e, &empty, &mut out);
            }
            if let Some(bounds) = annotation.as_ref().and_then(|a| a.range.as_ref()) {
                expr(&bounds.0, &empty, &mut out);
                expr(&bounds.1, &empty, &mut out);
            }
        }
        DeclKind::Param(Some(TypeSyntax {
            range: Some(bounds),
            ..
        })) => {
            expr(&bounds.0, &empty, &mut out);
            expr(&bounds.1, &empty, &mut out);
        }
        DeclKind::Fn(function) => {
            let bound = function
                .parameters
                .iter()
                .map(|parameter| parameter.name.clone())
                .collect();
            if let Some(requires) = &function.requires {
                expr(requires, &bound, &mut out);
            }
            if let Some(decreases) = &function.decreases {
                expr(decreases, &bound, &mut out);
            }
            block(&function.body, &bound, &mut out)
        }
        DeclKind::Action(args, b) | DeclKind::Update(args, b) | DeclKind::Branch(args, b) => {
            body(b, &args.iter().map(|p| p.name.clone()).collect(), &mut out)
        }
        DeclKind::Step(b) => body(b, &empty, &mut out),
        DeclKind::Init(statements) => body(statements, &empty, &mut out),
        DeclKind::Property(_, b) | DeclKind::Assume(b) => block(b, &empty, &mut out),
        DeclKind::Spec {
            body,
            fairness,
            action_constraints,
            ..
        } => {
            if let Some(body_value) = body {
                block(body_value, &empty, &mut out);
            }
            for clause in fairness {
                expr(&clause.target, &empty, &mut out);
            }
            for clause in action_constraints {
                expr(&clause.value, &empty, &mut out);
            }
        }
        DeclKind::Scenario { values, .. } => {
            for (_, e) in values {
                expr(e, &empty, &mut out);
            }
        }
        _ => {}
    }
    out
}

pub(super) fn collect_action_writes(
    name: &str,
    declarations: &[Decl],
    indices: &BTreeMap<String, usize>,
    active: &mut BTreeSet<String>,
    writes: &mut BTreeSet<String>,
) {
    if !active.insert(name.to_string()) {
        return;
    }
    let Some(index) = indices.get(name).copied() else {
        active.remove(name);
        return;
    };
    let statements = match &declarations[index].kind {
        DeclKind::Action(_, statements)
        | DeclKind::Update(_, statements)
        | DeclKind::Branch(_, statements)
        | DeclKind::Step(statements) => statements,
        _ => {
            active.remove(name);
            return;
        }
    };
    fn target_name(target: &Expr) -> Option<&str> {
        match &target.kind {
            ExprKind::Name(name) => Some(name),
            ExprKind::Index(root, _) => target_name(root),
            _ => None,
        }
    }
    fn visit(
        statements: &[Stmt],
        declarations: &[Decl],
        indices: &BTreeMap<String, usize>,
        active: &mut BTreeSet<String>,
        writes: &mut BTreeSet<String>,
    ) {
        for statement in statements {
            match &statement.kind {
                StmtKind::Next(next) => {
                    for update in &next.updates {
                        if let Some(name) = target_name(&update.target) {
                            writes.insert(name.into());
                        }
                    }
                    for fragment in &next.fragments {
                        if let Some(name) = call_name(fragment) {
                            collect_action_writes(&name, declarations, indices, active, writes);
                        }
                    }
                }
                StmtKind::Write(update) => {
                    if let Some(name) = target_name(&update.target) {
                        writes.insert(name.into());
                    }
                }
                StmtKind::Invoke(invocation) => {
                    if let Some(name) = call_name(invocation) {
                        collect_action_writes(&name, declarations, indices, active, writes);
                    }
                }
                StmtKind::Choose { body, .. } | StmtKind::Inline(body) => {
                    visit(body, declarations, indices, active, writes)
                }
                StmtKind::Require(_)
                | StmtKind::Assert { .. }
                | StmtKind::Let(_, _)
                | StmtKind::Init(_) => {}
            }
        }
    }
    visit(statements, declarations, indices, active, writes);
    active.remove(name);
}
