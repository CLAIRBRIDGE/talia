use super::*;

impl Resolver<'_> {
    pub(super) fn action(
        &mut self,
        body: &[ast::Stmt],
        env: &Scope,
        origin: &ast::Span,
    ) -> ast::Result<ActionId> {
        let first = body
            .first()
            .ok_or_else(|| origin.error("action needs a transition"))?;
        if let ast::StmtKind::Require(condition) = &first.kind {
            let condition = self.expr(condition, env)?;
            let next = self.action(&body[1..], env, origin)?;
            return Ok(self.add_action(
                ActionKind::Guard {
                    condition,
                    body: next,
                },
                &first.span,
            ));
        }
        if let ast::StmtKind::Assert {
            name, condition, ..
        } = &first.kind
        {
            let condition = self.block(condition, env)?;
            let next = self.action(&body[1..], env, origin)?;
            let assertion = self
                .checked
                .assertions
                .iter()
                .position(|assertion| assertion.name == *name)
                .expect("checked assertion metadata");
            return Ok(self.add_action(
                ActionKind::Assert {
                    assertion,
                    condition,
                    body: next,
                },
                &first.span,
            ));
        }
        self.selection(first, env)
    }

    pub(super) fn init_action(
        &mut self,
        body: &[ast::Stmt],
        env: &Scope,
        mut updates: Vec<ast::Update>,
        origin: &ast::Span,
    ) -> ast::Result<ActionId> {
        let Some((first, rest)) = body.split_first() else {
            let updates = self.updates(&updates, Phase::Initial, env, origin, true)?;
            return Ok(self.add_action(ActionKind::Updates(updates), origin));
        };
        match &first.kind {
            ast::StmtKind::Init(update) => {
                updates.push(update.clone());
                self.init_action(rest, env, updates, origin)
            }
            ast::StmtKind::Choose {
                binder: Some((name, pattern, domain, _)),
                body: branch,
            } => {
                let domain = self.expr(domain, env)?;
                if pattern.is_some() {
                    self.output.pattern_choice_domains.insert(domain);
                }
                let ValueType::Set(element) = self.output.expression(domain).ty.clone() else {
                    unreachable!()
                };
                let binder = self.local(name, element.as_ref().clone(), false, &first.span);
                let mut scope = env.clone();
                scope.insert(name.clone(), binder);
                let mut continued = branch.clone();
                continued.extend_from_slice(rest);
                let body = self.init_action(&continued, &scope, updates, origin)?;
                Ok(self.add_action(
                    ActionKind::Bound {
                        binder,
                        domain,
                        body,
                    },
                    &first.span,
                ))
            }
            _ => Err(first.span.error("expected checked init statement")),
        }
    }

    pub(super) fn add_action(&mut self, kind: ActionKind, origin: &ast::Span) -> ActionId {
        let id = ActionId(self.output.actions.len());
        self.output.actions.push(Action {
            kind,
            origin: origin.clone(),
        });
        id
    }

    pub(super) fn selection(
        &mut self,
        statement: &ast::Stmt,
        env: &Scope,
    ) -> ast::Result<ActionId> {
        let kind = match &statement.kind {
            ast::StmtKind::Next(next) => return self.expanded_next(next, env, &statement.span),
            ast::StmtKind::Inline(body) => return self.action(body, env, &statement.span),
            ast::StmtKind::Choose {
                binder: Some((name, pattern, domain, _)),
                body,
            } => {
                let domain = self.expr(domain, env)?;
                if pattern.is_some() {
                    self.output.pattern_choice_domains.insert(domain);
                }
                let ValueType::Set(key) = self.output.expression(domain).ty.clone() else {
                    unreachable!()
                };
                let id = self.local(name, key.as_ref().clone(), false, &statement.span);
                let mut scope = env.clone();
                scope.insert(name.clone(), id);
                ActionKind::Bound {
                    binder: id,
                    domain,
                    body: self.action(body, &scope, &statement.span)?,
                }
            }
            ast::StmtKind::Choose { binder: None, body } => ActionKind::Choice(
                body.iter()
                    .map(|s| self.selection(s, env))
                    .collect::<ast::Result<_>>()?,
            ),
            ast::StmtKind::Invoke(e) => {
                let (name, args) = match &e.unparenthesized().kind {
                    ast::ExprKind::Name(n) => (n.clone(), vec![]),
                    ast::ExprKind::Call(f, a) => (call_name(f).unwrap(), a.clone()),
                    _ => unreachable!(),
                };
                let symbol = self.globals[&name];
                self.declaration(symbol)?;
                ActionKind::Invoke(
                    symbol,
                    args.iter()
                        .map(|a| self.expr(a, env))
                        .collect::<ast::Result<_>>()?,
                )
            }
            _ => {
                return Err(statement
                    .span
                    .error("expected a normalized action selection"));
            }
        };
        Ok(self.add_action(kind, &statement.span))
    }

    pub(super) fn fragment_action(
        &mut self,
        body: &[ast::Stmt],
        env: &Scope,
        origin: &ast::Span,
    ) -> ast::Result<ActionId> {
        let first = body
            .first()
            .ok_or_else(|| origin.error("update needs a transition"))?;
        if let ast::StmtKind::Require(condition) = &first.kind {
            let condition = self.expr(condition, env)?;
            let next = self.fragment_action(&body[1..], env, origin)?;
            return Ok(self.add_action(
                ActionKind::Guard {
                    condition,
                    body: next,
                },
                &first.span,
            ));
        }
        if let ast::StmtKind::Assert {
            name, condition, ..
        } = &first.kind
        {
            let condition = self.block(condition, env)?;
            let next = self.fragment_action(&body[1..], env, origin)?;
            let assertion = self
                .checked
                .assertions
                .iter()
                .position(|assertion| assertion.name == *name)
                .expect("checked assertion metadata");
            return Ok(self.add_action(
                ActionKind::Assert {
                    assertion,
                    condition,
                    body: next,
                },
                &first.span,
            ));
        }
        self.fragment_selection(first, env)
    }

    pub(super) fn fragment_selection(
        &mut self,
        statement: &ast::Stmt,
        env: &Scope,
    ) -> ast::Result<ActionId> {
        let kind = match &statement.kind {
            ast::StmtKind::Next(next) => return self.partial_next(next, env, &statement.span),
            ast::StmtKind::Inline(body) => {
                return self.fragment_action(body, env, &statement.span);
            }
            ast::StmtKind::Choose {
                binder: Some((name, pattern, domain, _)),
                body,
            } => {
                let domain = self.expr(domain, env)?;
                if pattern.is_some() {
                    self.output.pattern_choice_domains.insert(domain);
                }
                let ValueType::Set(key) = self.output.expression(domain).ty.clone() else {
                    unreachable!()
                };
                let id = self.local(name, key.as_ref().clone(), false, &statement.span);
                let mut scope = env.clone();
                scope.insert(name.clone(), id);
                ActionKind::Bound {
                    binder: id,
                    domain,
                    body: self.fragment_action(body, &scope, &statement.span)?,
                }
            }
            ast::StmtKind::Choose { binder: None, body } => ActionKind::Choice(
                body.iter()
                    .map(|statement| self.fragment_selection(statement, env))
                    .collect::<ast::Result<_>>()?,
            ),
            _ => {
                return Err(statement
                    .span
                    .error("expected a normalized update selection"));
            }
        };
        Ok(self.add_action(kind, &statement.span))
    }

    pub(super) fn expanded_next(
        &mut self,
        next: &ast::Next,
        env: &Scope,
        origin: &ast::Span,
    ) -> ast::Result<ActionId> {
        let partial = self.partial_next(next, env, origin)?;
        let resolved = self.resolve_next_reads(partial)?;
        self.finalize_action(resolved)
    }

    pub(super) fn partial_next(
        &mut self,
        next: &ast::Next,
        env: &Scope,
        origin: &ast::Span,
    ) -> ast::Result<ActionId> {
        let updates = self.updates(&next.updates, Phase::Next, env, origin, false)?;
        let mut body = self.add_action(ActionKind::Updates(updates), origin);
        for application in &next.fragments {
            let fragment = self.fragment_application(application, env)?;
            body = self.compose_actions(body, fragment)?;
        }
        Ok(body)
    }

    pub(super) fn fragment_application(
        &mut self,
        expression: &ast::Expr,
        env: &Scope,
    ) -> ast::Result<ActionId> {
        let ast::ExprKind::Call(callee, arguments) = &expression.kind else {
            unreachable!()
        };
        let name = call_name(callee).expect("checked update fragment call");
        let symbol = self.globals[&name];
        self.declaration(symbol)?;
        let (parameters, body) = self.fragments[symbol.0]
            .clone()
            .expect("resolved update fragment");
        let arguments = arguments
            .iter()
            .map(|argument| self.expr(argument, env))
            .collect::<ast::Result<Vec<_>>>()?;
        let substitutions = parameters
            .into_iter()
            .zip(arguments.iter().copied())
            .map(|(parameter, argument)| {
                (parameter, self.update_argument(symbol, parameter, argument))
            })
            .collect();
        let body = self.instantiate_action(body, &substitutions)?;
        Ok(self.update_call(symbol, &arguments, body, &expression.span))
    }

    pub(super) fn instantiate_action(
        &mut self,
        id: ActionId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> ast::Result<ActionId> {
        let action = self.output.actions[id.0].clone();
        let kind = match action.kind {
            ActionKind::Updates(updates) => {
                let writes = updates
                    .writes
                    .into_iter()
                    .map(|write| self.substitute_write(write, substitutions))
                    .collect();
                ActionKind::Updates(Updates { writes, ..updates })
            }
            ActionKind::Guard { condition, body } => ActionKind::Guard {
                condition: self.substitute_expression(condition, substitutions),
                body: self.instantiate_action(body, substitutions)?,
            },
            ActionKind::Assert {
                assertion,
                condition,
                body,
            } => ActionKind::Assert {
                assertion,
                condition: self.substitute_expression(condition, substitutions),
                body: self.instantiate_action(body, substitutions)?,
            },
            ActionKind::Choice(bodies) => ActionKind::Choice(
                bodies
                    .into_iter()
                    .map(|body| self.instantiate_action(body, substitutions))
                    .collect::<ast::Result<_>>()?,
            ),
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                let old = self.output.symbol(binder).clone();
                let fresh = self.local(
                    &old.source_name,
                    old.ty.expect("typed bound fragment local"),
                    false,
                    &old.origin,
                );
                let replacement = self.name_expression(fresh, &old.origin);
                let mut inner = substitutions.clone();
                inner.insert(binder, replacement);
                ActionKind::Bound {
                    binder: fresh,
                    domain: self.substitute_expression(domain, substitutions),
                    body: self.instantiate_action(body, &inner)?,
                }
            }
            ActionKind::Invoke(..) => {
                unreachable!("checked fragment contains no action invocation")
            }
        };
        Ok(self.add_action(kind, &action.origin))
    }
}
