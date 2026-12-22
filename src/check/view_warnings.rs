use super::expression_keys::call_name;
use super::symmetry::visit::{visit_declaration, visit_expr};
use super::*;

pub(super) fn states_read<'a>(
    name: &'a str,
    declarations: &BTreeMap<&'a str, &'a Decl>,
    visited: &mut BTreeSet<&'a str>,
    states: &mut BTreeSet<&'a str>,
) {
    let Some((key, declaration)) = declarations.get_key_value(name) else {
        return;
    };
    if !visited.insert(key) {
        return;
    }
    if matches!(declaration.kind, DeclKind::State { .. }) {
        states.insert(key);
        return;
    }
    let mut names = Vec::new();
    visit_declaration(declaration, &mut |expression| match &expression.kind {
        ExprKind::Name(name) | ExprKind::Prime(name) => names.push(name.clone()),
        _ => {}
    });
    for name in names {
        if let Some((key, _)) = declarations.get_key_value(name.as_str()) {
            states_read(key, declarations, visited, states);
        }
    }
}

fn expression_reads<'a>(
    expression: &Expr,
    locals: &BTreeMap<String, BTreeSet<&'a str>>,
    declarations: &BTreeMap<&'a str, &'a Decl>,
) -> BTreeSet<&'a str> {
    let mut states = BTreeSet::new();
    let mut visited = BTreeSet::new();
    visit_expr(expression, &mut |part| {
        if let ExprKind::Name(name) | ExprKind::Prime(name) = &part.kind {
            match locals.get(name) {
                Some(read) => states.extend(read.iter().copied()),
                None => {
                    if let Some((key, _)) = declarations.get_key_value(name.as_str()) {
                        states_read(key, declarations, &mut visited, &mut states);
                    }
                }
            }
        }
    });
    states
}

#[derive(Default)]
struct StepReads<'a> {
    guards: Vec<(Span, BTreeSet<&'a str>)>,
    writes: Vec<(Span, &'a str, BTreeSet<&'a str>)>,
    runs: Vec<String>,
}

fn update_reads<'a>(
    update: &Update,
    span: &Span,
    locals: &BTreeMap<String, BTreeSet<&'a str>>,
    declarations: &BTreeMap<&'a str, &'a Decl>,
    output: &mut StepReads<'a>,
) {
    let mut reads = expression_reads(&update.value, locals, declarations);
    if let Some(guard) = &update.guard {
        reads.extend(expression_reads(guard, locals, declarations));
    }
    let mut target = &update.target;
    let root = loop {
        match &target.kind {
            ExprKind::Index(base, index) => {
                reads.extend(expression_reads(index, locals, declarations));
                target = base;
            }
            ExprKind::Member(base, _) | ExprKind::Parenthesized(base) => target = base,
            ExprKind::Name(name) | ExprKind::Prime(name) => break name,
            _ => return,
        }
    };
    if let Some((key, _)) = declarations.get_key_value(root.as_str()) {
        output.writes.push((span.clone(), key, reads));
    }
}

fn body_reads<'a>(
    body: &[Stmt],
    locals: &BTreeMap<String, BTreeSet<&'a str>>,
    declarations: &BTreeMap<&'a str, &'a Decl>,
    output: &mut StepReads<'a>,
) {
    let mut locals = locals.clone();
    for statement in body {
        let span = &statement.span;
        match &statement.kind {
            StmtKind::Require(value) => {
                let reads = expression_reads(value, &locals, declarations);
                output.guards.push((span.clone(), reads));
            }
            StmtKind::Assert { condition, .. } => {
                let mut reads = BTreeSet::new();
                for (_, value) in &condition.bindings {
                    reads.extend(expression_reads(value, &locals, declarations));
                }
                reads.extend(expression_reads(&condition.value, &locals, declarations));
                output.guards.push((span.clone(), reads));
            }
            StmtKind::Let(name, value) => {
                let reads = expression_reads(value, &locals, declarations);
                locals.insert(name.clone(), reads);
            }
            StmtKind::Next(next) => {
                for update in &next.updates {
                    update_reads(update, &update.span, &locals, declarations, output);
                }
                for fragment in &next.fragments {
                    run_reads(fragment, span, &locals, declarations, output);
                }
            }
            StmtKind::Init(update) | StmtKind::Write(update) => {
                update_reads(update, span, &locals, declarations, output);
            }
            StmtKind::Choose { binder, body } => {
                let mut inner = locals.clone();
                if let Some((name, _, domain, _)) = binder {
                    let reads = expression_reads(domain, &locals, declarations);
                    output.guards.push((span.clone(), reads.clone()));
                    inner.insert(name.clone(), reads);
                }
                body_reads(body, &inner, declarations, output);
            }
            StmtKind::Inline(body) => body_reads(body, &locals, declarations, output),
            StmtKind::Invoke(value) => run_reads(value, span, &locals, declarations, output),
        }
    }
}

fn run_reads<'a>(
    value: &Expr,
    span: &Span,
    locals: &BTreeMap<String, BTreeSet<&'a str>>,
    declarations: &BTreeMap<&'a str, &'a Decl>,
    output: &mut StepReads<'a>,
) {
    let callee = match &value.kind {
        ExprKind::Call(callee, arguments) => {
            let mut reads = BTreeSet::new();
            for argument in arguments {
                reads.extend(expression_reads(argument, locals, declarations));
            }
            output.guards.push((span.clone(), reads));
            callee.as_ref()
        }
        _ => value,
    };
    if let Some(name) = call_name(callee) {
        output.runs.push(name);
    }
}

fn step_warnings(
    model: &Checked,
    spec: &str,
    view: &str,
    visible: &BTreeSet<&str>,
    declarations: &BTreeMap<&str, &Decl>,
    warned: &mut BTreeSet<(String, String, &'static str)>,
    warnings: &mut Vec<CheckWarning>,
) {
    let view_name = model.names.display(view);
    let mut visited = BTreeSet::new();
    let mut pending = model
        .authored_declarations
        .iter()
        .filter(|declaration| matches!(declaration.kind, DeclKind::Step(_)))
        .map(|declaration| declaration.name.clone())
        .collect::<Vec<_>>();
    while let Some(name) = pending.pop() {
        if !visited.insert(name.clone()) {
            continue;
        }
        let Some(declaration) = model
            .authored_declarations
            .iter()
            .find(|declaration| declaration.name == name)
        else {
            continue;
        };
        let (parameters, body) = match &declaration.kind {
            DeclKind::Step(body) => (&[][..], body),
            DeclKind::Action(parameters, body)
            | DeclKind::Update(parameters, body)
            | DeclKind::Branch(parameters, body) => (parameters.as_slice(), body),
            _ => continue,
        };
        let locals = parameters
            .iter()
            .map(|parameter| (parameter.name.clone(), BTreeSet::new()))
            .collect();
        let mut reads = StepReads::default();
        body_reads(body, &locals, declarations, &mut reads);
        pending.append(&mut reads.runs);
        let display = model.names.display(&name);
        let guard = reads
            .guards
            .iter()
            .filter(|(_, read)| !read.is_subset(visible))
            .collect::<Vec<_>>();
        if let Some((span, _)) = guard.first()
            && warned.insert((name.clone(), spec.to_string(), "guard"))
        {
            let hidden = hidden_names(model, guard.iter().map(|(_, read)| read), visible);
            warnings.push(CheckWarning {
                kind: CheckWarningKind::ViewHidesState,
                message: format!(
                    "a guard of {display} reads {hidden}, which view {view_name} hides: the search keeps one state of each view value, so the steps that it takes can depend on the order of the search"
                ),
                help: format!("add {hidden} to view {view_name}, or remove it from this guard"),
                span: span.clone(),
            });
        }
        let write = reads
            .writes
            .iter()
            .filter(|(_, target, read)| visible.contains(target) && !read.is_subset(visible))
            .collect::<Vec<_>>();
        if let Some((span, _, _)) = write.first()
            && warned.insert((name.clone(), spec.to_string(), "write"))
        {
            let hidden = hidden_names(model, write.iter().map(|(_, _, read)| read), visible);
            let targets = write
                .iter()
                .map(|(_, target, _)| model.names.display(target))
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect::<Vec<_>>()
                .join(", ");
            warnings.push(CheckWarning {
                kind: CheckWarningKind::ViewHidesState,
                message: format!(
                    "a write to {targets} in {display} reads {hidden}, which view {view_name} hides: the search keeps one state of each view value, so the value of this write can depend on the order of the search"
                ),
                help: format!("add {hidden} to view {view_name}, or remove it from this write"),
                span: span.clone(),
            });
        }
    }
}

fn hidden_names<'a>(
    model: &Checked,
    reads: impl Iterator<Item = &'a BTreeSet<&'a str>>,
    visible: &BTreeSet<&str>,
) -> String {
    reads
        .flatten()
        .filter(|state| !visible.contains(*state))
        .map(|state| model.names.display(state))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn hidden_state_reads(model: &Checked) -> Vec<CheckWarning> {
    let declarations = model
        .declarations
        .iter()
        .map(|declaration| (declaration.name.as_str(), declaration))
        .collect::<BTreeMap<_, _>>();
    let mut warnings = Vec::new();
    let mut warned = BTreeSet::new();
    let mut warned_steps = BTreeSet::new();
    for spec in &model.declarations {
        let DeclKind::Spec {
            view: Some(view),
            checks,
            ..
        } = &spec.kind
        else {
            continue;
        };
        let selected = checks
            .iter()
            .flat_map(|check| {
                check
                    .properties
                    .iter()
                    .map(|property| property.name.as_str())
            })
            .collect::<BTreeSet<_>>();
        let mut visible = BTreeSet::new();
        states_read(
            &view.target.name,
            &declarations,
            &mut BTreeSet::new(),
            &mut visible,
        );
        for declaration in &model.declarations {
            let job = model.names.job_property(&declaration.name);
            if !matches!(declaration.kind, DeclKind::Property(..))
                || (!selected.is_empty() && !selected.contains(job))
                || declaration.name.contains(crate::modules::WATCH_MARK)
            {
                continue;
            }
            let mut read = BTreeSet::new();
            states_read(
                &declaration.name,
                &declarations,
                &mut BTreeSet::new(),
                &mut read,
            );
            let hidden = read
                .difference(&visible)
                .map(|state| model.names.display(state))
                .collect::<Vec<_>>();
            if hidden.is_empty() || !warned.insert((job, spec.name.as_str())) {
                continue;
            }
            let view_name = model.names.display(&view.target.name);
            warnings.push(CheckWarning {
                kind: CheckWarningKind::ViewHidesState,
                message: format!(
                    "{} reads {}, which view {view_name} hides: the search keeps one state of each view value, so the result can depend on the order of the search",
                    model.names.display(job),
                    hidden.join(", "),
                ),
                help: format!(
                    "add {} to view {view_name}, or remove it from this property",
                    hidden.join(", "),
                ),
                span: declaration.span.clone(),
            });
        }
        step_warnings(
            model,
            &spec.name,
            &view.target.name,
            &visible,
            &declarations,
            &mut warned_steps,
            &mut warnings,
        );
    }
    warnings
}
