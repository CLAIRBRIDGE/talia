use super::*;

impl Checker<'_> {
    pub(super) fn step_action_names(&self) -> BTreeSet<String> {
        self.step_names.clone()
    }

    pub(super) fn enabled(
        &mut self,
        target: &Expr,
        env: &Env,
        temporal: bool,
        span: &Span,
    ) -> Result<Ty> {
        if !self.enabled_allowed {
            return Err(span.error(
                "enabled is allowed only in state predicates, action guards, derived values, and state-reading fn bodies",
            ));
        }
        let (name, arguments, lifted) = match &target.kind {
            ExprKind::Name(name) => (name.as_str(), &[][..], 0),
            ExprKind::Call(callee, arguments) => {
                let ExprKind::Name(name) = &callee.kind else {
                    return Err(
                        span.error("enabled takes an action, a group, one instance, or step")
                    );
                };
                let lifted = arguments
                    .iter()
                    .take_while(|argument| {
                        crate::modules::lifted_index(&callee.span, &argument.span)
                    })
                    .count();
                (name.as_str(), arguments.as_slice(), lifted)
            }
            _ => {
                return Err(span.error("enabled takes an action, a group, one instance, or step"));
            }
        };
        let Some(index) = self.indices.get(name).copied() else {
            return Err(target.span.error(format!("unknown action {name}")));
        };
        if self.checking_action.as_deref() == Some(name) {
            return Err(span.error(format!("{name} cannot test whether it is itself enabled")));
        }
        match &self.declarations[index].kind {
            DeclKind::State { .. } => {
                return Err(span.error(format!(
                    "enabled takes an action, a group, one instance, or step; {name} is a state variable"
                )));
            }
            DeclKind::Update(..) => {
                return Err(span.error(format!(
                    "{name} is an update, not a transition; it has no enabled state"
                )));
            }
            DeclKind::Action(parameters, _) | DeclKind::Branch(parameters, _) => {
                if arguments.len() == lifted && parameters.len() > lifted {
                    let hint = self.enabled_arguments_hint(name, &parameters[lifted..], lifted);
                    return Err(span.error(hint));
                }
            }
            DeclKind::Step(_) => {}
            _ => {
                let kind = match self.declarations[index].kind {
                    DeclKind::Param(_) => "a parameter",
                    DeclKind::Const(..) => "a constant",
                    DeclKind::Fn(_) => "a function",
                    _ => "not a transition",
                };
                return Err(span.error(format!(
                    "enabled takes an action, a group, one instance, or step; {name} is {kind}"
                )));
            }
        }
        self.model.enabled_uses.push((
            self.checking_action
                .clone()
                .or_else(|| self.checking_function.clone()),
            name.to_string(),
            span.clone(),
        ));
        let Type::Function(parameters, _) = self.model.types.get(self.model.globals[name]).clone()
        else {
            if arguments.is_empty() {
                return Ok(self.scalar(Type::Bool));
            }
            return Err(span.error(format!("wrong argument count for {name}")));
        };
        if parameters.len() != arguments.len() {
            return Err(span.error(format!("wrong argument count for {name}")));
        }
        for (argument, parameter) in arguments.iter().zip(parameters) {
            let actual = self.expr(argument, env, temporal)?;
            self.model
                .types
                .unify_found_first(actual, parameter, &argument.span)?;
        }
        Ok(self.scalar(Type::Bool))
    }

    pub(super) fn enabled_arguments_hint(
        &self,
        name: &str,
        parameters: &[Param],
        lifted: usize,
    ) -> String {
        let fallback = || {
            let arguments = parameters
                .iter()
                .map(|parameter| parameter.name.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "enabled {name} needs arguments; write enabled {name}({arguments}) for one instance"
            )
        };
        let Some(step) = self
            .declarations
            .iter()
            .find_map(|declaration| match &declaration.kind {
                DeclKind::Step(body) => Some(body.as_slice()),
                _ => None,
            })
        else {
            return fallback();
        };
        fn find(
            statements: &[Stmt],
            target: &str,
            domains: &BTreeMap<String, Expr>,
        ) -> Option<Vec<(String, Expr)>> {
            for statement in statements {
                match &statement.kind {
                    StmtKind::Invoke(expression) => {
                        let ExprKind::Call(callee, arguments) = &expression.kind else {
                            continue;
                        };
                        if call_name(callee).as_deref() != Some(target) {
                            continue;
                        }
                        let bindings = arguments
                            .iter()
                            .map(|argument| match &argument.kind {
                                ExprKind::Name(name) => {
                                    Some((name.clone(), domains.get(name)?.clone()))
                                }
                                _ => None,
                            })
                            .collect::<Option<Vec<_>>>();
                        if bindings.is_some() {
                            return bindings;
                        }
                    }
                    StmtKind::Choose {
                        binder: Some((binder, _, domain, _)),
                        body,
                    } => {
                        let mut inner = domains.clone();
                        inner.insert(binder.clone(), domain.clone());
                        if let Some(found) = find(body, target, &inner) {
                            return Some(found);
                        }
                    }
                    StmtKind::Choose { body, .. } | StmtKind::Inline(body) => {
                        if let Some(found) = find(body, target, domains) {
                            return Some(found);
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        let Some(mut bindings) = find(step, name, &BTreeMap::new()) else {
            return fallback();
        };
        bindings.drain(..lifted.min(bindings.len()));
        let binders = bindings
            .iter()
            .map(|(binder, domain)| {
                format!("{binder} in {}", crate::structure::expression_text(domain))
            })
            .collect::<Vec<_>>()
            .join(", ");
        let arguments = bindings
            .iter()
            .map(|(binder, _)| binder.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "enabled {name} needs arguments; for some instance write any {binders} {{ enabled {name}({arguments}) }}"
        )
    }
}
