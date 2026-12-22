use super::*;

impl Rewriter<'_> {
    pub(super) fn expr(&mut self, expression: &mut Expr) -> Result<()> {
        crate::stack::maybe_grow(|| self.expr_inner(expression))
    }

    pub(super) fn expr_inner(&mut self, expression: &mut Expr) -> Result<()> {
        if self.mapped_enabled(expression)? {
            return Ok(());
        }
        if let ExprKind::Index(base, index) = &mut expression.kind
            && let ExprKind::Prime(name) = &base.kind
            && let Some((instance, member)) = name.split_once('.')
            && let Some(reference) = self.environment.instances.get(instance)
        {
            let Some(symbol) = reference.members.get(member) else {
                return Err(expression
                    .span
                    .error(format!("instance {instance} has no name {member}")));
            };
            if reference.external && !symbol.public {
                return Err(expression
                    .span
                    .error(format!("{member} is not public in instance {instance}")));
            }
            if !reference.indexed {
                return Err(expression
                    .span
                    .error(format!("instance {instance} is not indexed")));
            }
            self.expr(index)?;
            **base = Expr {
                kind: ExprKind::Prime(symbol.generated.clone()),
                span: base.span.clone(),
            };
            return Ok(());
        }
        if let ExprKind::Name(name) = &expression.kind
            && let Some((instance, member)) = name.split_once('.')
            && self.environment.instances.contains_key(instance)
        {
            expression.kind = ExprKind::Member(
                Box::new(Expr {
                    kind: ExprKind::Name(instance.to_string()),
                    span: expression.span.clone(),
                }),
                member.to_string(),
            );
        }
        if let ExprKind::Call(callee, arguments) = &mut expression.kind {
            if let Some(path) = instance_path(callee)
                && let Some(reference) = self.environment.instances.get(&path.instance)
            {
                let member = path.member();
                if let Some(symbol) = reference.members.get(&member).cloned() {
                    if reference.external && !symbol.public {
                        return Err(expression.span.error(format!(
                            "{member} is not public in instance {}",
                            path.instance
                        )));
                    }
                    if reference.functions.contains(&symbol.generated)
                        || reference.updates.contains(&symbol.generated)
                    {
                        let ExprKind::Member(selector, name) = &callee.kind else {
                            unreachable!("an instance method has a final member")
                        };
                        let mut values = vec![crate::structure::expression_text(selector)];
                        values.extend(arguments.iter().map(crate::structure::expression_text));
                        return Err(expression.span.error(format!(
                            "call {name}({}): the instance is the first argument",
                            values.join(", ")
                        )));
                    }
                    if !reference.actions.contains(&symbol.generated) {
                        return Err(expression
                            .span
                            .error(format!("{}.{} is not an action", path.instance, member)));
                    }
                    let levels = path.members.len();
                    self.path_indices(&expression.span, reference, &path, levels, false)?;
                    let mut rewritten = Vec::new();
                    let mut keys = Vec::new();
                    for (depth, mut index) in path.indices {
                        self.expr(&mut index)?;
                        if depth < levels {
                            rewritten.push(index);
                        } else {
                            keys.push(index);
                        }
                    }
                    for argument in arguments.iter_mut() {
                        self.expr(argument)?;
                    }
                    rewritten.append(arguments);
                    let mut action = Expr {
                        kind: ExprKind::Name(symbol.generated),
                        span: callee.span.clone(),
                    };
                    for key in keys {
                        let span = action.span.generated("index");
                        action = Expr {
                            kind: ExprKind::Index(Box::new(action), Box::new(key)),
                            span,
                        };
                    }
                    expression.kind = ExprKind::Call(Box::new(action), rewritten);
                    return Ok(());
                }
            }

            if let ExprKind::Name(name) = &callee.kind
                && !self.locals.contains(name)
                && let Some(first) = arguments.first()
                && let Some(path) = instance_path(first)
                && let Some(reference) = self.environment.instances.get(&path.instance)
            {
                let member = if path.members.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", path.member())
                };
                if let Some(symbol) = reference.members.get(&member).cloned()
                    && (reference.functions.contains(&symbol.generated)
                        || reference.updates.contains(&symbol.generated))
                {
                    if reference.external && !symbol.public {
                        return Err(expression.span.error(format!(
                            "{member} is not public in instance {}",
                            path.instance
                        )));
                    }
                    let selector = crate::structure::expression_text(first);
                    if reference.mapped && reference.updates.contains(&symbol.generated) {
                        return Err(expression.span.error(format!(
                            "update {name} cannot be called through mapped instance {selector}; mapped instances own no state"
                        )));
                    }
                    let levels = path.members.len() + 1;
                    self.path_indices(&expression.span, reference, &path, levels, false)?;
                    let mut authored = std::mem::take(arguments);
                    authored.remove(0);
                    let mut rewritten = Vec::new();
                    for (_, mut index) in path.indices {
                        self.expr(&mut index)?;
                        rewritten.push(index);
                    }
                    for mut argument in authored {
                        self.expr(&mut argument)?;
                        rewritten.push(argument);
                    }
                    expression.kind = ExprKind::Call(
                        Box::new(Expr {
                            kind: ExprKind::Name(symbol.generated),
                            span: callee.span.clone(),
                        }),
                        rewritten,
                    );
                    return Ok(());
                }
            }
            if let ExprKind::Name(name) = &callee.kind
                && !self.locals.contains(name)
                && let Some(symbol) = self.environment.globals.get(name)
                && self.lift.calls.contains(&symbol.generated)
                && let Some(index) = &self.current_index
            {
                arguments.insert(
                    0,
                    Expr {
                        kind: ExprKind::Name(index.clone()),
                        span: callee.span.generated(index),
                    },
                );
            }
        }
        if let Some(path) = instance_path(expression)
            && let Some(reference) = self.environment.instances.get(&path.instance)
        {
            let member = path.member();
            if let Some(symbol) = reference.members.get(&member).cloned() {
                if reference.external && !symbol.public {
                    return Err(expression.span.error(format!(
                        "{member} is not public in instance {}",
                        path.instance
                    )));
                }
                if self.write_target
                    && reference.states.contains(&symbol.generated)
                    && (self.initial_write || reference.external)
                {
                    let target = crate::structure::expression_text(expression);
                    let message = if self.initial_write {
                        format!(
                            "instance {} keeps its own init; give it a different start through a module parameter",
                            path.instance
                        )
                    } else {
                        format!(
                            "only instance {}'s own actions may write {target}",
                            path.instance
                        )
                    };
                    return Err(expression.span.error(message));
                }
                let mut value = Expr {
                    kind: ExprKind::Name(symbol.generated.clone()),
                    span: expression.span.clone(),
                };
                let shared = reference.shared.contains(&symbol.generated);
                let levels = path.members.len();
                self.path_indices(&expression.span, reference, &path, levels, shared)?;
                let fair = reference.actions.contains(&symbol.generated) && self.fairness_target;
                if fair {
                    let parameters = reference.parameters.get(&symbol.generated);
                    self.fair_indices(expression, &path, parameters.map_or(&[], Vec::as_slice))?;
                }
                let (mut indices, mut keys) = (Vec::new(), Vec::new());
                for (depth, mut index) in path.indices {
                    self.expr(&mut index)?;
                    if depth < levels {
                        indices.push((depth, index));
                    } else {
                        keys.push(index);
                    }
                }
                let inner = |depth: usize| expression.span.generated(format_args!("path:{depth}"));
                let mut depth = 0;
                if fair {
                } else if reference.actions.contains(&symbol.generated)
                    || (reference.callables.contains(&symbol.generated) && !indices.is_empty())
                {
                    value.span = inner(0);
                    depth = 1;
                    let indices = indices.into_iter().map(|(_, index)| index).collect();
                    value = Expr {
                        kind: ExprKind::Call(Box::new(value), indices),
                        span: expression.span.clone(),
                    };
                } else if shared {
                    let mut inner_keys = Vec::new();
                    for (at, index) in indices {
                        if at > 0 {
                            inner_keys.push(index);
                            continue;
                        }
                        let mut base = value.clone();
                        base.span = inner(0);
                        if let Some(read) = self.shared_index(base, reference, index, expression)? {
                            (value, depth) = (read, 1);
                        }
                    }
                    keys.splice(0..0, inner_keys);
                } else {
                    keys.splice(0..0, indices.into_iter().map(|(_, index)| index));
                }
                for key in keys {
                    value.span = inner(depth);
                    depth += 1;
                    value = Expr {
                        kind: ExprKind::Index(Box::new(value), Box::new(key)),
                        span: expression.span.clone(),
                    };
                }
                *expression = value;
                return Ok(());
            }
        }
        if let ExprKind::Member(base, member) = &expression.kind
            && let ExprKind::Name(namespace) = &base.kind
            && !self.locals.contains(namespace)
            && let Some(module) = self.environment.namespaces.get(namespace)
        {
            if module.stateful_template {
                return Err(expression.span.error(instance_required_message(
                    namespace,
                    &module.parameters,
                    Some(member),
                )));
            }
            let Some(symbol) = module.symbols.get(member) else {
                return Err(expression
                    .span
                    .error(format!("{} has no name {member}", module.package)));
            };
            if module.boundary && !symbol.public {
                return Err(expression
                    .span
                    .error(format!("{member} is not public in {}", module.package)));
            }
            expression.kind = ExprKind::Name(symbol.generated.clone());
            return Ok(());
        }
        if matches!(expression.kind, ExprKind::Name(_) | ExprKind::Prime(_)) {
            return self.name(expression, true);
        }
        match &mut expression.kind {
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::String(_)
            | ExprKind::Unreachable(_) => {}
            ExprKind::Name(_) | ExprKind::Prime(_) => unreachable!("a name is rewritten above"),
            ExprKind::Parenthesized(value) => self.expr(value)?,
            ExprKind::Unary(_, value)
            | ExprKind::After(value)
            | ExprKind::Member(value, _)
            | ExprKind::Position(value, _) => self.expr(value)?,
            ExprKind::Temporal(_, value) => self.block(value)?,
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                self.expr(left)?;
                self.expr(right)?;
            }
            ExprKind::Call(callee, arguments) => {
                if matches!(&callee.kind, ExprKind::Name(name) if !name.contains('.')) {
                    self.name(callee, false)?;
                } else if self.namespace_call(callee) {
                } else {
                    self.expr(callee)?;
                }
                for argument in arguments {
                    self.expr(argument)?;
                }
            }
            ExprKind::Tuple(values) => {
                for value in values {
                    self.expr(value)?;
                }
            }
            ExprKind::Record {
                constructor,
                copy,
                fields,
            } => {
                self.hidden_name(constructor, &expression.span, || {
                    format!("unknown record constructor {constructor}")
                })?;
                self.global_name(constructor);
                if let Some(copy) = copy {
                    self.expr(copy)?;
                }
                for (_, value, _) in fields {
                    self.expr(value)?;
                }
            }
            ExprKind::Slice(value, start, stop) => {
                self.expr(value)?;
                if let Some(start) = start {
                    self.expr(start)?;
                }
                if let Some(stop) = stop {
                    self.expr(stop)?;
                }
            }
            ExprKind::MapLiteral { spread, entries } => {
                if let Some(spread) = spread {
                    self.expr(spread)?;
                }
                for (key, value) in entries {
                    self.expr(key)?;
                    self.expr(value)?;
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
                let before = self.locals.checkpoint();
                self.binders(binders)?;
                self.block(value)?;
                self.locals.restore(before);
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
                let before = self.locals.checkpoint();
                self.binders(binders)?;
                self.expr(value)?;
                if let Some(predicate) = predicate {
                    self.block(predicate)?;
                }
                self.locals.restore(before);
            }
            ExprKind::Quant {
                binder,
                pattern,
                domain,
                value,
                ..
            } => {
                self.expr(domain)?;
                let before = self.locals.checkpoint();
                if !matches!(pattern, Some(Pattern::Name(name)) if Pattern::names_constructor(name))
                {
                    self.bind(binder);
                }
                if let Some(pattern) = pattern {
                    self.pattern(pattern)?;
                }
                self.block(value)?;
                self.locals.restore(before);
            }
            ExprKind::Lambda(parameters, result, body) => {
                self.params(parameters)?;
                self.optional_type(result)?;
                self.with_params(parameters, |rewrite| rewrite.block(body))?;
            }
            ExprKind::Case(value, arms) => {
                self.expr(value)?;
                for (pattern, body) in arms {
                    let before = self.locals.checkpoint();
                    self.pattern(pattern)?;
                    self.block(body)?;
                    self.locals.restore(before);
                }
            }
        }
        Ok(())
    }
}
