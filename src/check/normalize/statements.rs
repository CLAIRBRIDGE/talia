use super::*;

impl Normalizer<'_> {
    pub(super) fn statements(
        &mut self,
        statements: &mut Vec<Stmt>,
        outer: &Scope,
        pattern_guards: bool,
    ) -> Result<()> {
        let mut env = outer.clone();
        let mut normalized = vec![];
        for mut statement in statements.clone() {
            match &mut statement.kind {
                StmtKind::Let(name, expression) => {
                    self.value_binding(expression)?;
                    let value = self.expr(expression, &env)?;
                    self.data(&value, "action calculation")?;
                    if name != "_" {
                        env.insert(name.clone(), value);
                    }
                    continue;
                }
                StmtKind::Require(e) => {
                    let value = self.expr(e, &env)?;
                    self.data(&value, "action guard")?;
                    *e = value.expression;
                }
                StmtKind::Assert { condition, .. } => {
                    let (value, level) = self.block(condition, &env)?;
                    self.data(
                        &Value {
                            expression: value.value.clone(),
                            level,
                        },
                        "action assertion",
                    )?;
                    *condition = value;
                }
                StmtKind::Next(next) => {
                    self.updates(&mut next.updates, &env)?;
                    for fragment in &mut next.fragments {
                        let ExprKind::Call(_, arguments) = &mut fragment.unparenthesized_mut().kind
                        else {
                            unreachable!()
                        };
                        for argument in arguments {
                            let value = self.expr(argument, &env)?;
                            self.data(&value, "update argument")?;
                            *argument = value.expression;
                        }
                    }
                }
                StmtKind::Init(update) => {
                    self.updates(std::slice::from_mut(update), &env)?;
                }
                StmtKind::Write(update) => {
                    self.updates(std::slice::from_mut(update), &env)?;
                }
                StmtKind::Inline(body) => self.statements(body, &env, pattern_guards)?,
                StmtKind::Choose { binder, body } => {
                    let mut inner = env.clone();
                    let mut pattern_guard = None;
                    if let Some((name, pattern, domain, binder_span)) = binder {
                        let value = self.expr(domain, &env)?;
                        self.data(&value, "choice domain")?;
                        *domain = value.expression;
                        let display = pattern
                            .as_ref()
                            .map_or_else(|| name.clone(), Self::pattern_label);
                        let key = self.variable(&display, binder_span, Level::Constant);
                        let ExprKind::Name(fresh) = &key.expression.kind else {
                            unreachable!()
                        };
                        if let Some(authored_pattern) = pattern.clone() {
                            inner = self.pattern_extraction_scope(
                                &authored_pattern,
                                &key.expression,
                                Level::Constant,
                                &env,
                            );
                            if let Some(predicate) = self.pattern_predicate(
                                &authored_pattern,
                                &key.expression,
                                &statement.span,
                            ) {
                                if pattern_guards {
                                    pattern_guard = Some(predicate);
                                } else {
                                    *domain = Expr {
                                        kind: ExprKind::SetFilter {
                                            binders: vec![Binder {
                                                name: fresh.clone(),
                                                span: statement.span.clone(),
                                                pattern: None,
                                                domain: domain.clone(),
                                            }],
                                            predicate: value_block(predicate, &statement.span),
                                        },
                                        span: statement.span.clone(),
                                    };
                                }
                            }
                        } else {
                            inner.insert(name.clone(), key.clone());
                        }
                        *name = fresh.clone();
                    }
                    self.statements(body, &inner, pattern_guards)?;
                    if let Some(condition) = pattern_guard {
                        body.insert(
                            0,
                            Stmt {
                                kind: StmtKind::Require(condition),
                                span: statement.span.clone(),
                            },
                        );
                    }
                }
                StmtKind::Invoke(e) => {
                    if let ExprKind::Call(_, args) = &mut e.unparenthesized_mut().kind {
                        for arg in args {
                            let value = self.expr(arg, &env)?;
                            self.data(&value, "action argument")?;
                            *arg = value.expression;
                        }
                    }
                }
            }
            normalized.push(statement);
        }
        *statements = normalized;
        Ok(())
    }
}
