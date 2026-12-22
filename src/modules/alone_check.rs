use super::alone_step::AloneStep;
use super::*;
use crate::check::{CheckWarning, CheckWarningKind};

mod report;
mod values;
use report::{Cause, Finding};
use values::*;

struct Pair {
    name: String,
    arguments: Vec<Val>,
    guard: Option<&'static str>,
}

struct Cell<'a> {
    key: &'a str,
    step: &'a AloneStep,
    pairs: Vec<Pair>,
    reached: BTreeSet<String>,
}

struct Checker<'a> {
    declarations: BTreeMap<&'a str, &'a Decl>,
    constructors: BTreeMap<&'a str, &'a str>,
    names: &'a NameTable,
    cells: Vec<Cell<'a>>,
    binders: usize,
    visited: BTreeSet<(String, String)>,
    findings: Vec<Finding>,
}

pub(super) fn warn_steps_outside_cells(project: &mut Project) {
    if project.names.alone_steps.is_empty() {
        return;
    }
    let mut checker = Checker::new(&project.declarations, &project.names);
    if let Some(step) =
        project
            .declarations
            .iter()
            .find_map(|declaration| match &declaration.kind {
                DeclKind::Step(body) => Some(body),
                _ => None,
            })
    {
        checker.walk(step, &Env::new(), "", 0);
    }
    for (warning, places) in checker.warnings() {
        if !project.names.cost_warnings.contains(&warning) {
            let key = (warning.span.clone(), warning.message.clone());
            project.names.warning_places.insert(key, places);
            project.names.cost_warnings.push(warning);
        }
    }
}

fn call_parts(call: &Expr) -> Option<(&str, &[Expr])> {
    match &call.kind {
        ExprKind::Name(name) => Some((name, &[])),
        ExprKind::Call(callee, arguments) => match &callee.kind {
            ExprKind::Name(name) => Some((name, arguments)),
            _ => None,
        },
        _ => None,
    }
}

fn body_of(declaration: &Decl) -> Option<(&[Param], &[Stmt])> {
    match &declaration.kind {
        DeclKind::Action(parameters, body)
        | DeclKind::Branch(parameters, body)
        | DeclKind::Update(parameters, body) => Some((parameters, body)),
        _ => None,
    }
}

fn written(target: &Expr) -> Option<&str> {
    match &target.kind {
        ExprKind::Name(name) | ExprKind::Prime(name) => Some(name),
        ExprKind::Index(base, _)
        | ExprKind::Member(base, _)
        | ExprKind::Position(base, _)
        | ExprKind::Parenthesized(base) => written(base),
        _ => None,
    }
}

fn plain(expression: &Expr) -> &Expr {
    match &expression.kind {
        ExprKind::Parenthesized(inner) => plain(inner),
        _ => expression,
    }
}

impl<'a> Checker<'a> {
    fn new(declarations: &'a [Decl], names: &'a NameTable) -> Self {
        let mut constructors = BTreeMap::new();
        for declaration in declarations {
            if let DeclKind::Enum(values) = &declaration.kind {
                for value in values {
                    constructors.insert(value.as_str(), declaration.name.as_str());
                }
            }
        }
        let mut checker = Self {
            declarations: declarations
                .iter()
                .map(|declaration| (declaration.name.as_str(), declaration))
                .collect(),
            constructors,
            names,
            cells: Vec::new(),
            binders: 0,
            visited: BTreeSet::new(),
            findings: Vec::new(),
        };
        for (key, step) in &names.alone_steps {
            let mut pairs = Vec::new();
            checker.pairs(&step.step, &Env::new(), None, &mut pairs);
            let mut reached = BTreeSet::new();
            let mut pending = pairs
                .iter()
                .map(|pair| pair.name.clone())
                .collect::<Vec<_>>();
            while let Some(name) = pending.pop() {
                if reached.insert(name.clone())
                    && let Some((_, body)) = checker
                        .declarations
                        .get(name.as_str())
                        .copied()
                        .and_then(body_of)
                {
                    called(body, &mut pending);
                }
            }
            checker.cells.push(Cell {
                key,
                step,
                pairs,
                reached,
            });
        }
        checker
    }

    fn pairs(
        &mut self,
        statements: &[Stmt],
        env: &Env,
        guard: Option<&'static str>,
        output: &mut Vec<Pair>,
    ) {
        let mut env = env.clone();
        let required = statements
            .iter()
            .any(|statement| matches!(statement.kind, StmtKind::Require(_)));
        let guard = guard.or(required.then_some("a `require` of its own"));
        for statement in statements {
            match &statement.kind {
                StmtKind::Let(name, _) => {
                    env.insert(name.clone(), Val::Unknown);
                }
                StmtKind::Choose { binder, body } => {
                    let mut inner = env.clone();
                    let mut guard = guard;
                    if let Some((name, pattern, domain, _)) = binder {
                        let value = self.bind(pattern.is_some(), domain, &mut inner);
                        if matches!(value, Val::Unknown) {
                            guard =
                                guard.or(Some("a `choose` over a value that Talia cannot read"));
                        }
                        inner.insert(name.clone(), value);
                    }
                    self.pairs(body, &inner, guard, output);
                }
                StmtKind::Inline(body) => self.pairs(body, &env, guard, output),
                StmtKind::Invoke(call) => {
                    let Some((name, arguments)) = call_parts(call) else {
                        continue;
                    };
                    let mut used = BTreeSet::new();
                    let arguments = arguments
                        .iter()
                        .map(|argument| match self.value(argument, &env) {
                            Val::In(_, binder) if !used.insert(binder) => Val::Unknown,
                            value => value,
                        })
                        .collect();
                    output.push(Pair {
                        name: name.to_string(),
                        arguments,
                        guard,
                    });
                }
                _ => {}
            }
        }
    }

    fn owner(&self, name: &str) -> String {
        self.names
            .action_path(name)
            .map_or_else(String::new, |path| {
                path.instances
                    .iter()
                    .map(|instance| format!("{}__", instance.name))
                    .collect()
            })
    }

    fn inside(&self, name: &str, cell: &Cell) -> bool {
        name.starts_with(&cell.step.prefix) && self.owner(name).starts_with(&cell.step.prefix)
    }

    fn walk(&mut self, statements: &[Stmt], env: &Env, owner: &str, depth: usize) {
        let mut env = env.clone();
        for statement in statements {
            match &statement.kind {
                StmtKind::Let(name, _) => {
                    env.insert(name.clone(), Val::Unknown);
                }
                StmtKind::Choose { binder, body } => {
                    let mut inner = env.clone();
                    if let Some((name, pattern, domain, _)) = binder {
                        let value = self.bind(pattern.is_some(), domain, &mut inner);
                        inner.insert(name.clone(), value);
                    }
                    self.walk(body, &inner, owner, depth);
                }
                StmtKind::Inline(body) => self.walk(body, &env, owner, depth),
                StmtKind::Invoke(call) => {
                    self.call(call, &env, owner, &statement.span, depth, false)
                }
                StmtKind::Next(next) => {
                    for update in &next.updates {
                        self.write(update, owner);
                    }
                    for fragment in &next.fragments {
                        self.call(fragment, &env, owner, &fragment.span, depth, true);
                    }
                }
                StmtKind::Write(update) => self.write(update, owner),
                _ => {}
            }
        }
    }

    fn call(
        &mut self,
        call: &Expr,
        env: &Env,
        owner: &str,
        span: &Span,
        depth: usize,
        fragment: bool,
    ) {
        let Some((name, arguments)) = call_parts(call) else {
            return;
        };
        let Some((parameters, body)) = self.declarations.get(name).copied().and_then(body_of)
        else {
            return;
        };
        let values = arguments
            .iter()
            .map(|argument| self.value(argument, env))
            .collect::<Vec<_>>();
        for cell in 0..self.cells.len() {
            if self.inside(name, &self.cells[cell])
                && !owner.starts_with(&self.cells[cell].step.prefix)
            {
                self.judge(cell, name, &values, span, fragment);
            }
        }
        let key = values
            .iter()
            .map(|value| match value {
                Val::Const(value) => format!("={}", self.text(value)),
                Val::In(domain, _) => format!("in {}", self.text(domain)),
                Val::Unknown => "?".into(),
            })
            .collect::<Vec<_>>()
            .join(",");
        if depth < DEPTH && self.visited.insert((name.to_string(), key)) {
            let mut inner = Env::new();
            for (place, parameter) in parameters.iter().enumerate() {
                let value = values.get(place).cloned().unwrap_or(Val::Unknown);
                inner.insert(parameter.name.clone(), value);
            }
            let owner = self.owner(name);
            self.walk(body, &inner, &owner, depth + 1);
        }
    }

    fn write(&mut self, update: &Update, owner: &str) {
        let Some(state) = written(&update.target) else {
            return;
        };
        for cell in 0..self.cells.len() {
            let step = self.cells[cell].step;
            if state
                .strip_prefix(&step.prefix)
                .is_some_and(|name| step.states.contains(name))
                && !owner.starts_with(&step.prefix)
            {
                let item = self.names.display(state).to_string();
                self.note(cell, Cause::Write, item, String::new(), &update.span);
            }
        }
    }

    fn judge(&mut self, cell: usize, name: &str, values: &[Val], span: &Span, fragment: bool) {
        let (key, step) = (self.cells[cell].key, self.cells[cell].step);
        let call = self.names.action_path(name).map_or_else(
            || self.names.display(name).to_string(),
            |path| {
                let mut parts = path
                    .instances
                    .iter()
                    .map(|instance| instance.name.as_str())
                    .collect::<Vec<_>>();
                parts.push(path.action.rsplit('.').next().unwrap_or(&path.action));
                parts.join(".")
            },
        );
        if fragment {
            return self.note(cell, Cause::Apply, call, String::new(), span);
        }
        let action = call
            .strip_prefix(key)
            .and_then(|rest| rest.strip_prefix('.'))
            .unwrap_or(&call)
            .to_string();
        let values = values.get(step.indices..).unwrap_or(&[]);
        let mut guard = None;
        let mut doubt = false;
        let mut outside = Vec::new();
        let mut pairs = 0;
        for pair in self.cells[cell].pairs.iter().filter(|p| p.name == name) {
            pairs += 1;
            if pair.arguments.len() != values.len() {
                doubt = true;
                continue;
            }
            let fits = values
                .iter()
                .zip(&pair.arguments)
                .map(|(value, taken)| self.fits(value, taken))
                .collect::<Vec<_>>();
            if fits.iter().any(|fit| matches!(fit, Fit::Unsure)) {
                doubt = true;
            } else if let Some(Fit::No(why)) = fits.iter().find(|fit| matches!(fit, Fit::No(_))) {
                outside.push(why.clone());
            } else if let Some(reason) = pair.guard {
                guard = Some(reason);
            } else {
                return;
            }
        }
        let (cause, reason) = if pairs == 0 && self.cells[cell].reached.contains(name) {
            (Cause::Inside, action)
        } else if pairs == 0 {
            (Cause::NotRun, action)
        } else if let Some(reason) = guard {
            (Cause::Guard, reason.to_string())
        } else if doubt {
            (Cause::Compare, String::new())
        } else {
            (Cause::Outside, outside.join(", and "))
        };
        self.note(cell, cause, call, reason, span);
    }

    fn note(&mut self, cell: usize, cause: Cause, item: String, reason: String, span: &Span) {
        self.findings.push(Finding {
            cell,
            cause,
            item,
            reason,
            span: span.clone(),
        });
    }
}

fn called(statements: &[Stmt], output: &mut Vec<String>) {
    for statement in statements {
        match &statement.kind {
            StmtKind::Choose { body, .. } | StmtKind::Inline(body) => called(body, output),
            StmtKind::Invoke(call) => {
                if let Some((name, _)) = call_parts(call) {
                    output.push(name.to_string());
                }
            }
            StmtKind::Next(next) => {
                for fragment in &next.fragments {
                    if let Some((name, _)) = call_parts(fragment) {
                        output.push(name.to_string());
                    }
                }
            }
            _ => {}
        }
    }
}
