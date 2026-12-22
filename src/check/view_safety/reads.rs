use super::*;
use crate::check::view_warnings::states_read;

pub(super) fn reads_of_name<'a>(name: &str, declarations: &Declarations<'a>) -> BTreeSet<&'a str> {
    let mut read = BTreeSet::new();
    if let Some((key, _)) = declarations.get_key_value(name) {
        states_read(key, declarations, &mut BTreeSet::new(), &mut read);
    }
    read
}

pub(super) fn expression_reads<'a>(
    value: &Expr,
    declarations: &Declarations<'a>,
) -> BTreeSet<&'a str> {
    let mut read = BTreeSet::new();
    let mut visited = BTreeSet::new();
    crate::check::symmetry::visit::visit_expr(value, &mut |part| {
        let name = match &part.kind {
            ExprKind::Name(name) | ExprKind::Prime(name) => Some(name.clone()),
            ExprKind::Member(..) => call_name(part),
            _ => None,
        };
        if let Some(name) = name
            && let Some((key, _)) = declarations.get_key_value(name.as_str())
        {
            states_read(key, declarations, &mut visited, &mut read);
        }
    });
    read
}

pub(super) struct StepBody<'a> {
    pub(super) name: &'a str,
    pub(super) what: &'static str,
    pub(super) span: Span,
    pub(super) reads: BTreeSet<&'a str>,
    pub(super) writes: BTreeSet<&'a str>,
}

pub(super) fn model_steps<'a>(
    list: &'a [Decl],
    declarations: &Declarations<'a>,
) -> Vec<StepBody<'a>> {
    let mut steps = Vec::new();
    for declaration in list {
        let name = declaration.name.as_str();
        let (what, body) = match &declaration.kind {
            DeclKind::Step(body) => ("step", body),
            DeclKind::Action(_, body) => ("action", body),
            DeclKind::Update(_, body) => ("update", body),
            DeclKind::Branch(_, body) => ("branch", body),
            _ => continue,
        };
        let mut step = StepBody {
            name,
            what,
            span: declaration.span.clone(),
            reads: BTreeSet::new(),
            writes: BTreeSet::new(),
        };
        body_reads(body, declarations, &mut step);
        steps.push(step);
    }
    steps
}

fn body_reads<'a>(body: &[Stmt], declarations: &Declarations<'a>, step: &mut StepBody<'a>) {
    for statement in body {
        match &statement.kind {
            StmtKind::Require(value) | StmtKind::Let(_, value) => {
                step.reads.extend(expression_reads(value, declarations));
            }
            StmtKind::Assert { condition, .. } => {
                for (_, value) in &condition.bindings {
                    step.reads.extend(expression_reads(value, declarations));
                }
                step.reads
                    .extend(expression_reads(&condition.value, declarations));
            }
            StmtKind::Next(next) => {
                for update in &next.updates {
                    update_reads(update, declarations, step);
                }
                for fragment in &next.fragments {
                    invoke_reads(fragment, declarations, step);
                }
            }
            StmtKind::Init(update) | StmtKind::Write(update) => {
                update_reads(update, declarations, step)
            }
            StmtKind::Choose { binder, body } => {
                if let Some((_, _, domain, _)) = binder {
                    step.reads.extend(expression_reads(domain, declarations));
                }
                body_reads(body, declarations, step);
            }
            StmtKind::Inline(body) => body_reads(body, declarations, step),
            StmtKind::Invoke(value) => invoke_reads(value, declarations, step),
        }
    }
}

fn update_reads<'a>(update: &Update, declarations: &Declarations<'a>, step: &mut StepBody<'a>) {
    step.reads
        .extend(expression_reads(&update.value, declarations));
    if let Some(guard) = &update.guard {
        step.reads.extend(expression_reads(guard, declarations));
    }
    let mut target = &update.target;
    let mut partial = false;
    let root = loop {
        match &target.kind {
            ExprKind::Index(base, index) => {
                step.reads.extend(expression_reads(index, declarations));
                partial = true;
                target = base;
            }
            ExprKind::Member(base, _) => {
                partial = true;
                target = base;
            }
            ExprKind::Parenthesized(base) | ExprKind::After(base) => target = base,
            ExprKind::Name(name) | ExprKind::Prime(name) => break Some(name),
            _ => break None,
        }
    };
    match root.and_then(|root| declarations.get_key_value(root.as_str())) {
        Some((key, _)) => {
            step.writes.insert(key);
            if partial {
                step.reads.insert(key);
            }
        }
        None => step
            .reads
            .extend(expression_reads(&update.target, declarations)),
    }
}

fn invoke_reads<'a>(value: &Expr, declarations: &Declarations<'a>, step: &mut StepBody<'a>) {
    let is_step = |callee: &Expr| {
        call_name(callee).is_some_and(|name| {
            declarations.get(name.as_str()).is_some_and(|declaration| {
                matches!(
                    declaration.kind,
                    DeclKind::Action(..) | DeclKind::Update(..) | DeclKind::Branch(..)
                )
            })
        })
    };
    match &value.unparenthesized().kind {
        ExprKind::Call(callee, arguments) if is_step(callee) => {
            for argument in arguments {
                step.reads.extend(expression_reads(argument, declarations));
            }
        }
        _ if is_step(value) => {}
        _ => step.reads.extend(expression_reads(value, declarations)),
    }
}

pub(super) fn is_constant(
    state: &str,
    steps: &[StepBody<'_>],
    list: &[Decl],
    declarations: &Declarations<'_>,
) -> bool {
    if steps.iter().any(|step| step.writes.contains(state)) {
        return false;
    }
    let mut writes = 0;
    for declaration in list {
        let DeclKind::Init(body) = &declaration.kind else {
            continue;
        };
        let mut locals = BTreeSet::new();
        for statement in body {
            match &statement.kind {
                StmtKind::Let(name, _) => {
                    locals.insert(name.as_str());
                }
                StmtKind::Init(update) | StmtKind::Write(update)
                    if matches!(&update.target.unparenthesized().kind,
                        ExprKind::Name(name) | ExprKind::Prime(name) if name == state) =>
                {
                    let mut names = BTreeSet::new();
                    crate::check::symmetry::visit::visit_expr(&update.value, &mut |part| {
                        if let ExprKind::Name(name) | ExprKind::Prime(name) = &part.kind {
                            names.insert(name.clone());
                        }
                    });
                    let reads_state = !expression_reads(&update.value, declarations).is_empty();
                    let reads_local = names.iter().any(|name| locals.contains(name.as_str()));
                    if update.guard.is_some() || reads_state || reads_local {
                        return false;
                    }
                    writes += 1;
                }
                _ => {
                    if writes_state(statement, state) {
                        return false;
                    }
                }
            }
        }
    }
    writes == 1
}

fn writes_state(statement: &Stmt, state: &str) -> bool {
    let mut found = false;
    crate::check::symmetry::visit::visit_statements(std::slice::from_ref(statement), &mut |part| {
        if let ExprKind::Name(name) | ExprKind::Prime(name) = &part.kind
            && name == state
        {
            found = true;
        }
    });
    found
}

pub(super) fn type_cannot_fail(declaration: &Decl) -> bool {
    fn plain(syntax: &TypeSyntax) -> bool {
        syntax.range.is_none()
            && matches!(
                syntax.name.as_str(),
                "Int" | "Bool" | "String" | "Set" | "List"
            )
            && syntax.args.iter().all(plain)
    }
    match &declaration.kind {
        DeclKind::State {
            domain: None,
            annotation: Some(annotation),
        } => plain(annotation),
        _ => false,
    }
}
