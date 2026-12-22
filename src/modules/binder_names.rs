use super::*;

mod alone;

pub(super) fn rename_template_binders(declarations: &mut [Decl]) -> Result<()> {
    alone::refuse_action_call(declarations)?;
    let mut declared = BTreeSet::new();
    let mut actions = BTreeSet::new();
    let mut constructors = BTreeMap::new();
    for declaration in declarations.iter() {
        match &declaration.kind {
            DeclKind::Action(..) | DeclKind::Branch(..) => {
                actions.insert(declaration.name.clone());
            }
            DeclKind::State { .. }
            | DeclKind::Param(_)
            | DeclKind::Const(..)
            | DeclKind::Derived(_)
            | DeclKind::Fn(_)
            | DeclKind::Update(..)
            | DeclKind::Property(..)
            | DeclKind::Assume(_) => {}
            DeclKind::Record {
                constructor,
                fields,
            } => {
                constructors.insert(constructor.clone(), fields.len());
                continue;
            }
            DeclKind::Message(variants) => {
                for variant in variants {
                    constructors.insert(variant.name.clone(), variant.fields.len());
                }
                continue;
            }
            _ => continue,
        }
        declared.insert(declaration.name.clone());
    }
    let mut pass = Pass {
        declared,
        actions,
        constructors,
        scope: Vec::new(),
        primed_let: None,
    };
    for declaration in declarations.iter_mut() {
        pass.declaration(declaration);
    }
    match pass.primed_let {
        Some(primed) => Err(alone::primed_let(declarations, primed)),
        None => Ok(()),
    }
}

struct Bound {
    name: String,
    value: Option<Expr>,
}

struct PrimedLet {
    name: String,
    value: Expr,
    span: Span,
}

struct Pass {
    declared: BTreeSet<String>,
    actions: BTreeSet<String>,
    constructors: BTreeMap<String, usize>,
    scope: Vec<Bound>,
    primed_let: Option<PrimedLet>,
}

impl Pass {
    fn bound(&self, name: &str) -> Option<&Bound> {
        self.scope.iter().rev().find(|bound| bound.name == name)
    }

    fn bind(&mut self, name: &mut String, value: Option<&Expr>) {
        if self.declared.contains(name.as_str()) {
            self.scope.push(Bound {
                name: name.clone(),
                value: value.cloned(),
            });
            *name = generated_names::local(name, 1);
        }
    }

    fn params(&mut self, parameters: &mut [Param]) {
        for parameter in parameters {
            self.bind(&mut parameter.name, None);
        }
    }

    fn label_fields(&self, expression: &mut Expr) {
        let ExprKind::Call(callee, arguments) = &expression.kind else {
            return;
        };
        let ExprKind::Name(constructor) = &callee.kind else {
            return;
        };
        let Some(count) = self.constructors.get(constructor) else {
            return;
        };
        if arguments.is_empty() || (*count == 1 && arguments.len() == 1) {
            return;
        }
        let Some(fields) = arguments
            .iter()
            .map(|argument| match &argument.kind {
                ExprKind::Name(name) => {
                    Some((name.clone(), argument.clone(), argument.span.clone()))
                }
                _ => None,
            })
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        expression.kind = ExprKind::Record {
            constructor: constructor.clone(),
            copy: None,
            fields,
        };
    }

    fn pattern(&mut self, pattern: &mut Pattern) {
        match pattern {
            Pattern::Name(name) => {
                if !Pattern::names_constructor(name) {
                    self.bind(name, None);
                }
            }
            Pattern::Tuple(values) => values.iter_mut().for_each(|value| self.pattern(value)),
            Pattern::Constructor { fields, .. } => {
                for field in fields {
                    self.bind(&mut field.binding, None);
                }
            }
        }
    }

    fn binder(&mut self, name: &mut String, pattern: Option<&mut Pattern>) {
        match pattern {
            Some(pattern) => self.pattern(pattern),
            None => self.bind(name, None),
        }
    }

    fn binders(&mut self, binders: &mut [Binder]) {
        for binder in binders {
            self.expr(&mut binder.domain);
            self.binder(&mut binder.name, binder.pattern.as_mut());
        }
    }

    fn declaration(&mut self, declaration: &mut Decl) {
        match &mut declaration.kind {
            DeclKind::Const(value, _) | DeclKind::Derived(value) => self.expr(value),
            DeclKind::State { domain, .. } => domain.iter_mut().for_each(|value| self.expr(value)),
            DeclKind::Init(body) | DeclKind::Step(body) => self.statements(body),
            DeclKind::Fn(function) => {
                self.params(&mut function.parameters);
                let values = function.requires.iter_mut().chain(&mut function.decreases);
                values.for_each(|value| self.expr(value));
                self.block(&mut function.body);
            }
            DeclKind::Action(parameters, body)
            | DeclKind::Update(parameters, body)
            | DeclKind::Branch(parameters, body) => {
                self.params(parameters);
                self.statements(body);
            }
            DeclKind::Property(_, block) | DeclKind::Assume(block) => self.block(block),
            _ => {}
        }
        self.scope.clear();
    }

    fn declared_call(&mut self, call: &mut Expr) {
        match &mut call.kind {
            ExprKind::Name(_) => {}
            ExprKind::Call(callee, arguments) if matches!(callee.kind, ExprKind::Name(_)) => {
                arguments.iter_mut().for_each(|value| self.expr(value));
            }
            _ => self.expr(call),
        }
    }

    fn target(&mut self, target: &mut Expr) {
        match &mut target.kind {
            ExprKind::Name(_) => {}
            ExprKind::Index(base, key) => {
                self.target(base);
                self.expr(key);
            }
            _ => self.expr(target),
        }
    }

    fn update(&mut self, update: &mut Update) {
        self.target(&mut update.target);
        self.expr(&mut update.value);
        update.guard.iter_mut().for_each(|value| self.expr(value));
    }

    fn statements(&mut self, statements: &mut [Stmt]) {
        let mark = self.scope.len();
        for statement in statements {
            match &mut statement.kind {
                StmtKind::Require(value) => self.expr(value),
                StmtKind::Invoke(call) => self.declared_call(call),
                StmtKind::Assert { condition, .. } => self.block(condition),
                StmtKind::Let(name, value) => {
                    self.expr(value);
                    self.bind(name, Some(value));
                }
                StmtKind::Next(next) => {
                    next.updates
                        .iter_mut()
                        .for_each(|update| self.update(update));
                    let fragments = next.fragments.iter_mut();
                    fragments.for_each(|fragment| self.declared_call(fragment));
                }
                StmtKind::Init(update) | StmtKind::Write(update) => self.update(update),
                StmtKind::Choose { binder, body } => {
                    let nested = self.scope.len();
                    if let Some((name, pattern, domain, _)) = binder {
                        self.expr(domain);
                        self.binder(name, pattern.as_mut());
                    }
                    self.statements(body);
                    self.scope.truncate(nested);
                }
                StmtKind::Inline(body) => self.statements(body),
            }
        }
        self.scope.truncate(mark);
    }

    fn block(&mut self, block: &mut Block) {
        let mark = self.scope.len();
        for (name, value) in &mut block.bindings {
            self.expr(value);
            self.bind(name, Some(value));
        }
        self.expr(&mut block.value);
        self.scope.truncate(mark);
    }

    fn type_syntax(&mut self, syntax: &mut TypeSyntax) {
        if let Some(bounds) = &mut syntax.range {
            self.expr(&mut bounds.0);
            self.expr(&mut bounds.1);
        }
        syntax
            .args
            .iter_mut()
            .for_each(|argument| self.type_syntax(argument));
    }

    fn expr(&mut self, expression: &mut Expr) {
        crate::stack::maybe_grow(|| self.expr_inner(expression));
    }

    fn expr_inner(&mut self, expression: &mut Expr) {
        let mark = self.scope.len();
        self.label_fields(expression);
        match &mut expression.kind {
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::String(_)
            | ExprKind::Unreachable(_) => {}
            ExprKind::Name(name) => {
                if self.bound(name).is_some() {
                    *name = generated_names::local(name, 1);
                }
            }
            ExprKind::Prime(name) => {
                let value = self.bound(name).and_then(|bound| bound.value.clone());
                if let Some(value) = value {
                    let local = generated_names::local(name, 1);
                    self.primed_let.get_or_insert(PrimedLet {
                        name: local.clone(),
                        value,
                        span: expression.span.clone(),
                    });
                    *name = local;
                }
            }
            ExprKind::Parenthesized(value)
            | ExprKind::After(value)
            | ExprKind::Unary(_, value)
            | ExprKind::Member(value, _)
            | ExprKind::Position(value, _) => self.expr(value),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                self.expr(left);
                self.expr(right);
            }
            ExprKind::Call(callee, arguments) => {
                let enabled = matches!(&callee.kind, ExprKind::Name(name) if name == "$enabled");
                let action =
                    matches!(&callee.kind, ExprKind::Name(name) if self.actions.contains(name));
                if enabled {
                    arguments
                        .iter_mut()
                        .for_each(|value| self.declared_call(value));
                    return;
                }
                if !action {
                    self.expr(callee);
                }
                arguments.iter_mut().for_each(|value| self.expr(value));
            }
            ExprKind::Tuple(values) => values.iter_mut().for_each(|value| self.expr(value)),
            ExprKind::Record { copy, fields, .. } => {
                copy.iter_mut().for_each(|value| self.expr(value));
                fields.iter_mut().for_each(|(_, value, _)| self.expr(value));
            }
            ExprKind::Slice(value, low, high) => {
                self.expr(value);
                low.iter_mut()
                    .chain(high)
                    .for_each(|value| self.expr(value));
            }
            ExprKind::MapLiteral { spread, entries } => {
                spread.iter_mut().for_each(|value| self.expr(value));
                for (key, value) in entries {
                    self.expr(key);
                    self.expr(value);
                }
            }
            ExprKind::Map { binders, value }
            | ExprKind::SetFilter {
                binders,
                predicate: value,
            }
            | ExprKind::ListFilter {
                binders,
                predicate: value,
            } => {
                self.binders(binders);
                self.block(value);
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
                self.binders(binders);
                self.expr(value);
                predicate.iter_mut().for_each(|block| self.block(block));
            }
            ExprKind::Quant {
                binder,
                pattern,
                domain,
                value,
                ..
            } => {
                self.expr(domain);
                self.binder(binder, pattern.as_mut());
                self.block(value);
            }
            ExprKind::Lambda(parameters, result, body) => {
                let annotations = parameters
                    .iter_mut()
                    .map(|parameter| &mut parameter.annotation);
                for annotation in annotations.chain([result]).flatten() {
                    self.type_syntax(annotation);
                }
                self.params(parameters);
                self.block(body);
            }
            ExprKind::Case(value, arms) => {
                self.expr(value);
                for (pattern, arm) in arms {
                    let arm_mark = self.scope.len();
                    self.pattern(pattern);
                    self.block(arm);
                    self.scope.truncate(arm_mark);
                }
            }
            ExprKind::Temporal(_, body) => self.block(body),
        }
        self.scope.truncate(mark);
    }
}

#[cfg(test)]
mod tests;
