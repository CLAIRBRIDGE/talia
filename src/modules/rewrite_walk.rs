use super::*;

impl Rewriter<'_> {
    pub(super) fn global_name(&self, name: &mut String) {
        if let Some(symbol) = self.environment.globals.get(name) {
            *name = symbol.generated.clone();
        }
    }

    pub(super) fn qualified_name(&self, name: &mut String, span: &Span) -> Result<()> {
        if let Some(generated) = option_helper(name) {
            *name = generated.into();
            return Ok(());
        }
        if let Some((namespace, member)) = name.split_once('.') {
            if let Some(instance) = self.environment.instances.get(namespace) {
                let Some(symbol) = instance.members.get(member) else {
                    return Err(span.error(if instance.module_parameters.contains(member) {
                        format!(
                            "instance parameter {member} is fixed and cannot be changed by a scenario"
                        )
                    } else {
                        format!("instance {namespace} has no name {member}")
                    }));
                };
                if instance.external && !symbol.public {
                    return Err(
                        span.error(format!("{member} is not public in instance {namespace}"))
                    );
                }
                *name = symbol.generated.clone();
                return Ok(());
            }
            let Some(module) = self.environment.namespaces.get(namespace) else {
                return Err(span.error(format!("unknown namespace {namespace}")));
            };
            if module.stateful_template {
                return Err(span.error(instance_required_message(
                    namespace,
                    &module.parameters,
                    Some(member),
                )));
            }
            let Some(symbol) = module.symbols.get(member) else {
                return Err(span.error(format!("{} has no name {member}", module.package)));
            };
            if module.boundary && !symbol.public {
                return Err(span.error(format!("{member} is not public in {}", module.package)));
            }
            *name = symbol.generated.clone();
        } else {
            self.global_name(name);
        }
        Ok(())
    }

    pub(super) fn optional_type(&mut self, value: &mut Option<TypeSyntax>) -> Result<()> {
        if let Some(value) = value {
            self.type_syntax(value)?;
        }
        Ok(())
    }

    pub(super) fn type_syntax(&mut self, value: &mut TypeSyntax) -> Result<()> {
        if let Some(replacement) = self.types.get(&value.name) {
            let authored_arguments = std::mem::take(&mut value.args);
            *value = replacement.clone();
            value.args.extend(authored_arguments);
            for argument in &mut value.args {
                self.type_syntax(argument)?;
            }
            return Ok(());
        }
        if self.type_variables.contains(&value.name) {
            for argument in &mut value.args {
                self.type_syntax(argument)?;
            }
            if let Some(bounds) = &mut value.range {
                self.expr(&mut bounds.0)?;
                self.expr(&mut bounds.1)?;
            }
            return Ok(());
        }
        if let Some((namespace, member)) = value.name.split_once('.') {
            if let Some(instance) = self.environment.instances.get(namespace) {
                let Some(symbol) = instance.members.get(member) else {
                    return Err(value
                        .span
                        .error(format!("instance {namespace} has no type {member}")));
                };
                if instance.external && !symbol.public {
                    return Err(value
                        .span
                        .error(format!("{member} is not public in instance {namespace}")));
                }
                if !instance.shared.contains(&symbol.generated) {
                    return Err(value
                        .span
                        .error(format!("{namespace}.{member} is not a type")));
                }
                value.name = symbol.generated.clone();
            } else {
                let Some(module) = self.environment.namespaces.get(namespace) else {
                    return Err(value.span.error(format!("unknown namespace {namespace}")));
                };
                let Some(symbol) = module.symbols.get(member) else {
                    return Err(value
                        .span
                        .error(format!("{} has no type {member}", module.package)));
                };
                if module.boundary && !symbol.public {
                    return Err(value
                        .span
                        .error(format!("{member} is not public in {}", module.package)));
                }
                value.name = symbol.generated.clone();
            }
        } else {
            self.hidden_name(&value.name, &value.span, || {
                format!("unsupported type {}", value.name)
            })?;
            self.global_name(&mut value.name);
        }
        for argument in &mut value.args {
            self.type_syntax(argument)?;
        }
        if let Some(bounds) = &mut value.range {
            self.expr(&mut bounds.0)?;
            self.expr(&mut bounds.1)?;
        }
        Ok(())
    }

    pub(super) fn params(&mut self, parameters: &mut [Param]) -> Result<()> {
        for parameter in parameters {
            self.optional_type(&mut parameter.annotation)?;
        }
        Ok(())
    }

    pub(super) fn with_params<T>(
        &mut self,
        parameters: &mut [Param],
        operation: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let before = self.locals.checkpoint();
        for parameter in parameters {
            self.bind(&mut parameter.name);
        }
        let result = operation(self);
        self.locals.restore(before);
        result
    }

    pub(super) fn block(&mut self, block: &mut Block) -> Result<()> {
        let before = self.locals.checkpoint();
        for (name, value) in &mut block.bindings {
            self.expr(value)?;
            self.bind(name);
        }
        self.expr(&mut block.value)?;
        self.locals.restore(before);
        Ok(())
    }

    pub(super) fn statements(&mut self, statements: &mut [Stmt]) -> Result<()> {
        let before = self.locals.checkpoint();
        for statement in statements {
            match &mut statement.kind {
                StmtKind::Require(value) => self.expr(value)?,
                StmtKind::Invoke(value) => {
                    if let Some(name) = Self::called_name(value) {
                        self.hidden_name(name, &value.span, || format!("{name} is not an action"))?;
                    }
                    self.invoked_star_name(value);
                    if self.lifted_value_line(value) {
                        let index = self.current_index.take();
                        let result = self.expr(value);
                        self.current_index = index;
                        result?
                    } else {
                        self.expr(value)?
                    }
                }
                StmtKind::Assert {
                    name, condition, ..
                } => {
                    self.assert_name(name);
                    self.block(condition)?
                }
                StmtKind::Let(name, value) => {
                    self.expr(value)?;
                    self.bind(name);
                }
                StmtKind::Next(next) => {
                    for update in &mut next.updates {
                        self.update(update)?;
                    }
                    for fragment in &mut next.fragments {
                        if let ExprKind::Call(callee, _) = &fragment.kind
                            && let ExprKind::Name(name) = &callee.kind
                        {
                            self.hidden_name(name, &callee.span, || {
                                format!("unknown update {name}")
                            })?;
                        }
                        self.invoked_star_name(fragment);
                        self.expr(fragment)?;
                    }
                }
                StmtKind::Init(update) | StmtKind::Write(update) => self.update(update)?,
                StmtKind::Choose { binder, body } => {
                    let nested = self.locals.checkpoint();
                    if let Some((name, pattern, domain, _)) = binder {
                        self.expr(domain)?;
                        if let Some(pattern) = pattern {
                            self.pattern(pattern)?;
                        } else {
                            self.bind(name);
                        }
                    }
                    self.statements(body)?;
                    self.locals.restore(nested);
                }
                StmtKind::Inline(body) => self.statements(body)?,
            }
        }
        self.locals.restore(before);
        Ok(())
    }

    pub(super) fn update(&mut self, update: &mut Update) -> Result<()> {
        let mut root = &update.target;
        while let ExprKind::Index(base, _) = &root.kind {
            root = base;
        }
        if let ExprKind::Name(name) = &root.kind {
            self.hidden_name(name, &update.span, || format!("unknown state {name}"))?;
        }
        let nested = self.current_index.as_ref().and_then(|index_name| {
            let ExprKind::Index(base, key) = &update.target.kind else {
                return None;
            };
            let ExprKind::Name(state) = &base.kind else {
                return None;
            };
            let symbol = self.environment.globals.get(state)?;
            self.lift.reads.contains(&symbol.generated).then(|| {
                (
                    index_name.clone(),
                    symbol.generated.clone(),
                    key.as_ref().clone(),
                )
            })
        });
        if let Some((index_name, state, mut key)) = nested {
            self.expr(&mut key)?;
            if let ExprKind::MapLiteral {
                spread: Some(spread),
                ..
            } = &mut update.value.kind
                && spread.span == update.target.span
            {
                let depth = update.value.span.node.as_deref().unwrap_or_default();
                let depth = depth.matches("indexed-update").count();
                spread.span = spread.span.generated(format_args!("spread:{depth}"));
                if let ExprKind::Index(base, index) = &mut spread.kind {
                    base.span = spread.span.generated("indexed-state");
                    index.span = spread.span.generated("index");
                }
            }
            self.expr(&mut update.value)?;
            if let Some(guard) = &mut update.guard {
                self.expr(guard)?;
            }
            let outer = Expr {
                kind: ExprKind::Index(
                    Box::new(Expr {
                        kind: ExprKind::Name(state),
                        span: update.target.span.generated("indexed-state"),
                    }),
                    Box::new(Expr {
                        span: update.target.span.generated(&index_name),
                        kind: ExprKind::Name(index_name),
                    }),
                ),
                span: update.target.span.clone(),
            };
            update.target = outer.clone();
            update.value = Expr {
                kind: ExprKind::MapLiteral {
                    spread: Some(Box::new(outer)),
                    entries: vec![(key, update.value.clone())],
                },
                span: update.value.span.generated("indexed-update"),
            };
            return Ok(());
        }
        let before = self.write_target;
        self.write_target = true;
        let target = self.expr(&mut update.target);
        self.write_target = before;
        target?;
        self.expr(&mut update.value)?;
        if let Some(guard) = &mut update.guard {
            self.expr(guard)?;
        }
        Ok(())
    }

    pub(super) fn binders(&mut self, binders: &mut [Binder]) -> Result<()> {
        for binder in binders {
            self.expr(&mut binder.domain)?;
            if let Some(pattern) = &mut binder.pattern {
                self.pattern(pattern)?;
            } else {
                self.bind(&mut binder.name);
            }
        }
        Ok(())
    }

    pub(super) fn pattern(&mut self, pattern: &mut Pattern) -> Result<()> {
        match pattern {
            Pattern::Name(name) => {
                if Pattern::names_constructor(name) {
                    self.global_name(name);
                } else {
                    self.bind(name);
                }
            }
            Pattern::Tuple(values) => {
                for value in values {
                    self.pattern(value)?;
                }
            }
            Pattern::Constructor { name, fields, .. } => {
                self.global_name(name);
                for field in fields {
                    self.bind(&mut field.binding);
                }
            }
        }
        Ok(())
    }
}
