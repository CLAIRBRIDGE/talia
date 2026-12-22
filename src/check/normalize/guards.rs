use super::*;

impl Normalizer<'_> {
    pub(super) fn updates(&mut self, updates: &mut [Update], env: &Scope) -> Result<()> {
        for update in updates {
            self.update_keys(&mut update.target, env)?;
            let value = self.expr(&update.value, env)?;
            self.data(&value, "state update")?;
            update.value = value.expression;
            if let Some(guard) = &update.guard {
                let value = self.expr(guard, env)?;
                self.data(&value, "conditional update guard")?;
                update.guard = Some(value.expression);
            }
        }
        Ok(())
    }

    fn update_keys(&mut self, target: &mut Expr, env: &Scope) -> Result<()> {
        if let ExprKind::Index(source, key) = &mut target.kind {
            self.update_keys(source, env)?;
            let value = self.expr(key, env)?;
            self.data(&value, "update key")?;
            **key = value.expression;
        }
        Ok(())
    }

    pub(super) fn action_reference(expression: &Expr) -> Result<(String, Vec<Expr>)> {
        match &expression.unparenthesized().kind {
            ExprKind::Name(name) => Ok((name.clone(), Vec::new())),
            ExprKind::Call(callee, arguments) => {
                let ExprKind::Name(name) = &callee.unparenthesized().kind else {
                    return Err(expression
                        .span
                        .error("expected a checked enabled action reference"));
                };
                Ok((name.clone(), arguments.clone()))
            }
            _ => Err(expression
                .span
                .error("expected a checked enabled action reference")),
        }
    }

    pub(super) fn guard_reference(
        &mut self,
        reference: &Expr,
        outer: &Scope,
        span: &Span,
    ) -> Result<Value> {
        let (name, arguments) = Self::action_reference(reference)?;
        let arguments = arguments
            .iter()
            .map(|argument| self.expr(argument, outer))
            .collect::<Result<Vec<_>>>()?;
        let share = !self.active_guards.is_empty();
        #[cfg(test)]
        let share = share && (arguments.is_empty() || !LEGACY_PARAMETER_GUARDS.get());
        if share {
            self.guard_call_spans.insert(reference.span.clone());
            return Ok(Value {
                expression: Expr {
                    kind: ExprKind::Call(
                        Box::new(Expr {
                            kind: ExprKind::Name(format!("$enabled${name}")),
                            span: reference.span.clone(),
                        }),
                        arguments
                            .into_iter()
                            .map(|value| value.expression)
                            .collect(),
                    ),
                    span: reference.span.clone(),
                },
                level: Level::State,
            });
        }
        if !self.active_guards.insert(name.clone()) {
            return Err(span.error(format!("enabled forms a cycle through {name}")));
        }
        let index = self
            .guard_declarations
            .get(&name)
            .ok_or_else(|| span.error(format!("unknown enabled action {name}")))?;
        let declaration = self.model.declarations[*index].clone();
        let (parameters, statements) = match declaration.kind {
            DeclKind::Action(parameters, statements)
            | DeclKind::Branch(parameters, statements)
            | DeclKind::Update(parameters, statements) => (parameters, statements),
            DeclKind::Step(statements) => (Vec::new(), statements),
            _ => return Err(span.error(format!("{name} has no enabled state"))),
        };
        let mut env = Scope::new();
        for (parameter, argument) in parameters.iter().zip(arguments) {
            if parameter.name != "_" {
                env.insert(parameter.name.clone(), argument);
            }
        }
        let result = self.guard_statements(&statements, &env, span);
        self.active_guards.remove(&name);
        result
    }

    pub(super) fn and_guard(&self, span: &Span, left: Expr, right: Expr) -> Expr {
        if matches!(left.kind, ExprKind::Bool(true)) {
            return right;
        }
        if matches!(right.kind, ExprKind::Bool(true)) {
            return left;
        }
        self.binary(span, "&&", left, right)
    }

    pub(super) fn or_guard(&self, span: &Span, left: Expr, right: Expr) -> Expr {
        if matches!(left.kind, ExprKind::Bool(false)) {
            return right;
        }
        if matches!(right.kind, ExprKind::Bool(false)) {
            return left;
        }
        self.binary(span, "||", left, right)
    }

    pub(super) fn guard_statements(
        &mut self,
        statements: &[Stmt],
        outer: &Scope,
        span: &Span,
    ) -> Result<Value> {
        let mut env = outer.clone();
        let mut guard = self.bool_expr(span, true);
        for statement in statements {
            match &statement.kind {
                StmtKind::Let(name, expression) => {
                    let value = self.expr(expression, &env)?;
                    self.data(&value, "enabled action calculation")?;
                    if name != "_" {
                        env.insert(name.clone(), value);
                    }
                }
                StmtKind::Require(condition) => {
                    let condition = self.expr(condition, &env)?;
                    self.data(&condition, "enabled action guard")?;
                    guard = self.and_guard(span, guard, condition.expression);
                }
                StmtKind::Assert { .. } => {}
                _ => {
                    let selection = self.guard_selection(statement, &env)?;
                    guard = self.and_guard(span, guard, selection.expression);
                    return Ok(Value {
                        expression: guard,
                        level: Level::State,
                    });
                }
            }
        }
        Err(span.error("an enabled action path has no transition"))
    }

    pub(super) fn guard_selection(&mut self, statement: &Stmt, env: &Scope) -> Result<Value> {
        let expression = match &statement.kind {
            StmtKind::Next(next) => {
                let mut guard = self.bool_expr(&statement.span, true);
                for fragment in &next.fragments {
                    let value = self.guard_reference(fragment, env, &statement.span)?;
                    guard = self.and_guard(&statement.span, guard, value.expression);
                }
                guard
            }
            StmtKind::Inline(body) => {
                return self.guard_statements(body, env, &statement.span);
            }
            StmtKind::Choose { binder: None, body } => {
                let mut guard = self.bool_expr(&statement.span, false);
                for alternative in body {
                    let value = self.guard_selection(alternative, env)?;
                    guard = self.or_guard(&statement.span, guard, value.expression);
                }
                guard
            }
            StmtKind::Choose {
                binder: Some((name, pattern, domain, binder_span)),
                body,
            } => {
                let domain = self.expr(domain, env)?;
                self.data(&domain, "enabled choice domain")?;
                let (binder, matcher, inner) = self.normalized_binder(
                    name,
                    pattern.as_ref(),
                    binder_span,
                    Level::Constant,
                    env,
                );
                let body = self.guard_statements(body, &inner, &statement.span)?;
                let value = if let Some((input, pattern)) = matcher {
                    self.pattern_case(
                        &statement.span,
                        input,
                        pattern,
                        body.expression,
                        Some(self.bool_expr(&statement.span, false)),
                    )
                } else {
                    body.expression
                };
                let domain_expression = domain.expression;
                let quantified = Expr {
                    kind: ExprKind::Quant {
                        universal: false,
                        binder,
                        binder_span: statement.span.clone(),
                        pattern: None,
                        domain: Box::new(domain_expression.clone()),
                        value: value_block(value, &statement.span),
                        temporal: false,
                    },
                    span: statement.span.clone(),
                };
                let nonempty = Expr {
                    kind: ExprKind::Call(
                        Box::new(Expr {
                            kind: ExprKind::Name("$choice_guard".into()),
                            span: domain_expression.span.clone(),
                        }),
                        vec![domain_expression.clone()],
                    ),
                    span: domain_expression.span.clone(),
                };
                self.and_guard(&statement.span, nonempty, quantified)
            }
            StmtKind::Invoke(reference) => {
                return self.guard_reference(reference, env, &statement.span);
            }
            StmtKind::Require(_)
            | StmtKind::Assert { .. }
            | StmtKind::Let(_, _)
            | StmtKind::Init(_)
            | StmtKind::Write(_) => {
                return Err(statement
                    .span
                    .error("expected a checked transition in enabled guard"));
            }
        };
        Ok(Value {
            expression,
            level: Level::State,
        })
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static LEGACY_PARAMETER_GUARDS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
