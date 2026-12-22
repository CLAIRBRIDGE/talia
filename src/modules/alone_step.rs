use super::*;

#[derive(Clone, Debug)]
pub(crate) struct AloneStep {
    pub module: String,
    pub arguments: Vec<String>,
    pub prefix: String,
    pub indices: usize,
    pub states: BTreeSet<String>,
    pub step: Vec<Stmt>,
}

impl PartialEq for AloneStep {
    fn eq(&self, other: &Self) -> bool {
        self.module == other.module
            && self.arguments == other.arguments
            && self.prefix == other.prefix
            && self.indices == other.indices
            && self.states == other.states
            && format!("{:?}", self.step) == format!("{:?}", other.step)
    }
}

impl Eq for AloneStep {}

fn unknown(span: &Span) -> Expr {
    Expr {
        kind: ExprKind::Tuple(Vec::new()),
        span: span.clone(),
    }
}

#[expect(
    clippy::large_enum_variant,
    reason = "Move rewritten expressions directly into the AST without allocating a temporary box"
)]
enum Resolved {
    Replace(Expr),
    Keep,
    Unknown,
}

struct Relocate<'a> {
    resolve: &'a dyn Fn(&str) -> Resolved,
    locals: Vec<String>,
    opaque: usize,
}

impl Relocate<'_> {
    fn statements(&mut self, statements: &mut [Stmt]) {
        let depth = self.locals.len();
        for statement in statements {
            match &mut statement.kind {
                StmtKind::Let(name, _) => self.locals.push(name.clone()),
                StmtKind::Choose { binder, body } => {
                    let depth = self.locals.len();
                    let mut pattern = false;
                    if let Some((name, bound, domain, _)) = binder {
                        self.expression(domain);
                        self.locals.push(name.clone());
                        pattern = bound.is_some();
                    }
                    self.opaque += usize::from(pattern);
                    self.statements(body);
                    self.opaque -= usize::from(pattern);
                    self.locals.truncate(depth);
                }
                StmtKind::Inline(body) => self.statements(body),
                StmtKind::Invoke(call) => match &mut call.kind {
                    ExprKind::Name(name) => self.callee(name),
                    ExprKind::Call(callee, arguments) => {
                        if let ExprKind::Name(name) = &mut callee.kind {
                            self.callee(name);
                        }
                        for argument in arguments {
                            self.expression(argument);
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        self.locals.truncate(depth);
    }

    fn callee(&self, name: &mut String) {
        if let Resolved::Replace(Expr {
            kind: ExprKind::Name(ref generated),
            ..
        }) = (self.resolve)(name)
        {
            name.clone_from(generated);
        }
    }

    fn expression(&self, expression: &mut Expr) {
        if self.opaque > 0 || !self.convert(expression) {
            *expression = unknown(&expression.span);
        }
    }

    fn convert(&self, expression: &mut Expr) -> bool {
        match &mut expression.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::String(_) => true,
            ExprKind::Parenthesized(inner)
            | ExprKind::Unary(_, inner)
            | ExprKind::Member(inner, _) => self.convert(inner),
            ExprKind::Binary(_, left, right) => self.convert(left) && self.convert(right),
            ExprKind::Call(callee, arguments) => {
                matches!(&callee.kind, ExprKind::Member(space, _)
                    if matches!(&space.kind, ExprKind::Name(name)
                        if !self.locals.contains(name)
                            && matches!((self.resolve)(name), Resolved::Keep)))
                    && arguments.iter_mut().all(|argument| self.convert(argument))
            }
            ExprKind::Name(name) if self.locals.contains(name) => true,
            ExprKind::Name(name) => match (self.resolve)(name) {
                Resolved::Replace(value) => {
                    let mut read = BTreeSet::new();
                    names_of(&value, &mut read);
                    if read.iter().any(|name| self.locals.contains(name)) {
                        return false;
                    }
                    *expression = value;
                    true
                }
                Resolved::Keep => true,
                Resolved::Unknown => false,
            },
            _ => false,
        }
    }
}

fn names_of(expression: &Expr, output: &mut BTreeSet<String>) {
    match &expression.kind {
        ExprKind::Name(name) => {
            output.insert(name.clone());
        }
        ExprKind::Parenthesized(inner) | ExprKind::Unary(_, inner) | ExprKind::Member(inner, _) => {
            names_of(inner, output)
        }
        ExprKind::Binary(_, left, right) => {
            names_of(left, output);
            names_of(right, output);
        }
        ExprKind::Call(_, arguments) => {
            for argument in arguments {
                names_of(argument, output);
            }
        }
        _ => {}
    }
}

fn owner_value(value: &Expr, owner: &Environment, index: Option<&str>) -> Option<Expr> {
    let kind = match &value.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::String(_) => value.kind.clone(),
        ExprKind::Member(inner, member) => {
            ExprKind::Member(Box::new(owner_value(inner, owner, index)?), member.clone())
        }
        ExprKind::Call(callee, arguments) => match &callee.kind {
            ExprKind::Member(space, _)
                if matches!(&space.kind, ExprKind::Name(name)
                    if index != Some(name.as_str()) && owner.globals.get(name).is_none()
                        && !owner.instances.contains_key(name)) =>
            {
                ExprKind::Call(
                    callee.clone(),
                    arguments
                        .iter()
                        .map(|argument| owner_value(argument, owner, index))
                        .collect::<Option<_>>()?,
                )
            }
            _ => return None,
        },
        ExprKind::Parenthesized(inner) => {
            ExprKind::Parenthesized(Box::new(owner_value(inner, owner, index)?))
        }
        ExprKind::Unary(operator, inner) => ExprKind::Unary(
            operator.clone(),
            Box::new(owner_value(inner, owner, index)?),
        ),
        ExprKind::Binary(operator, left, right) => ExprKind::Binary(
            operator.clone(),
            Box::new(owner_value(left, owner, index)?),
            Box::new(owner_value(right, owner, index)?),
        ),
        ExprKind::Name(name) if index != Some(name.as_str()) && !name.contains('.') => {
            ExprKind::Name(owner.globals.get(name)?.generated.clone())
        }
        _ => return None,
    };
    Some(Expr {
        kind,
        span: value.span.clone(),
    })
}

pub(super) fn record_alone_steps(
    names: &mut NameTable,
    plan: &InstancePlan,
    target: &ModuleData,
    owner: &Environment,
) -> Result<()> {
    if plan.parsed.mapped {
        return Ok(());
    }
    let declarations = plan
        .template_declarations
        .as_deref()
        .unwrap_or(&target.parsed.declarations);
    let own = match &plan.template_bodies {
        Some(bodies) => bodies
            .iter()
            .find(|body| matches!(body.header().kind, DeclKind::Step(_)))
            .map(DeferredDecl::materialize)
            .transpose()?,
        None => declarations
            .iter()
            .find(|declaration| matches!(declaration.kind, DeclKind::Step(_)))
            .cloned(),
    };
    let inner = plan.template_names.as_ref();
    if own.is_none() && inner.is_none_or(|inner| inner.alone_steps.is_empty()) {
        return Ok(());
    }
    let parameters = declarations
        .iter()
        .filter(|declaration| matches!(declaration.kind, DeclKind::Param(_)))
        .map(|declaration| declaration.name.as_str())
        .collect::<BTreeSet<_>>();
    let scope = plan.template_scope();
    let index = plan.parsed.index.as_ref().map(|(name, _)| name.as_str());
    let resolve = |name: &str| {
        if parameters.contains(name) {
            let value = plan
                .parsed
                .arguments
                .iter()
                .find(|(parameter, _)| parameter == name)
                .and_then(|(_, value)| owner_value(value, owner, index));
            return value.map_or(Resolved::Unknown, Resolved::Replace);
        }
        match scope.get(name) {
            Some(symbol) => Resolved::Replace(Expr {
                kind: ExprKind::Name(symbol.generated.clone()),
                span: plan.parsed.span.clone(),
            }),
            None => Resolved::Keep,
        }
    };
    let relocate = |step: &[Stmt]| {
        let mut step = step.to_vec();
        Relocate {
            resolve: &resolve,
            locals: Vec::new(),
            opaque: 0,
        }
        .statements(&mut step);
        step
    };
    let instance = &plan.parsed.name;
    let indexed = usize::from(plan.parsed.index.is_some());
    if let Some(Decl {
        kind: DeclKind::Step(step),
        ..
    }) = own
    {
        let alone = AloneStep {
            module: module_name(&target.source.name),
            arguments: plan
                .parsed
                .arguments
                .iter()
                .map(|(name, value)| {
                    format!("{name} = {}", crate::structure::expression_text(value))
                })
                .collect(),
            prefix: format!("{instance}__"),
            indices: indexed,
            states: declarations
                .iter()
                .filter(|declaration| matches!(declaration.kind, DeclKind::State { .. }))
                .map(|declaration| declaration.name.clone())
                .collect(),
            step: relocate(&step),
        };
        names.alone_steps.insert(instance.clone(), alone.into());
    }
    let Some(inner) = inner else {
        return Ok(());
    };
    for (path, nested) in &inner.alone_steps {
        let alone = AloneStep {
            prefix: format!("{instance}__{}", nested.prefix),
            indices: nested.indices + indexed,
            step: relocate(&nested.step),
            ..nested.as_ref().clone()
        };
        names
            .alone_steps
            .insert(format!("{instance}.{path}"), alone.into());
    }
    Ok(())
}

pub(super) fn module_name(source: &str) -> String {
    let file = source.split('[').next().unwrap_or(source);
    file.rsplit('/').next().unwrap_or(file).to_string()
}
