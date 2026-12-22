use super::*;

impl Checker<'_> {
    pub(super) fn expr_call(&mut self, e: &Expr, env: &Env, temporal: bool) -> Result<Ty> {
        let ExprKind::Call(callee, args) = &e.kind else {
            unreachable!("expression dispatch")
        };
        let t = {
            if let ExprKind::Prime(name) = &callee.kind
                && self
                    .indices
                    .get(name)
                    .is_some_and(|index| matches!(self.declarations[*index].kind, DeclKind::Fn(..)))
            {
                let arguments = args
                    .iter()
                    .map(expression_key)
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(e.span.error(format!(
                        "{name} is a function and has no next state; only its result changes; write {name}({arguments})'"
                    )));
            }
            if matches!(&callee.kind, ExprKind::Name(name) if name == "$enabled") {
                let [target] = args.as_slice() else {
                    unreachable!("parser builds one enabled operand")
                };
                let result = self.enabled(target, env, temporal, &e.span)?;
                self.model.source_types.insert(e.span.clone(), result);
                return Ok(result);
            }
            if let ExprKind::Name(name) = &callee.kind
                && env.get(name).is_none()
                && (self.model.names.is_mapped_property(name)
                    || self.model.names.is_indexed_property(name))
            {
                self.step_name_read(name, &e.span)?;
            }
            if let ExprKind::Name(name) = &callee.kind {
                self.bare_action_read(name, e, callee)?;
            }
            if matches!(&callee.kind, ExprKind::Name(name) if name == "print") {
                return Err(e.span.error(
                    "Talia has no print; traces show state values, and talia eval shows a constant",
                ));
            }
            if let ExprKind::Name(name) = &callee.kind
                && let Some(index) = self.indices.get(name).copied()
                && matches!(
                    self.declarations[index].kind,
                    DeclKind::Action(..) | DeclKind::Branch(..)
                )
            {
                if self.prime_context == PrimeContext::Temporal {
                    return Err(e.span.error(TEMPORAL_STEP_PLACEMENT));
                }
                if !self.prime_context.reads_steps() {
                    return Err(e.span.error(if self.synthetic_eval {
                            format!("{name} cannot be used as a value here")
                        } else {
                            "actions cannot be used as values; use the action in step, or test it in a step invariant".into()
                        }));
                }
                let Type::Function(parameters, _) =
                    self.model.types.get(self.model.globals[name]).clone()
                else {
                    unreachable!("action has a function type")
                };
                if parameters.len() != args.len() {
                    return Err(e.span.error(format!("wrong argument count for {name}")));
                }
                for (argument, parameter) in args.iter().zip(parameters) {
                    let actual = self.expr(argument, env, temporal)?;
                    self.model
                        .types
                        .unify_found_first(actual, parameter, &argument.span)?;
                }
                let result = self.scalar(Type::Bool);
                self.model.source_types.insert(e.span.clone(), result);
                return Ok(result);
            }
            if let ExprKind::Name(constructor) = &callee.kind
                && self.model.constructors.contains_key(constructor)
            {
                let owner = &self.model.constructors[constructor];
                let expected =
                    self.model.records.get(owner).and_then(|record| {
                        record.constructor_fields(constructor).map(<[_]>::to_vec)
                    });
                let fields = if let Some([(field, _)]) = expected.as_deref()
                    && let [argument] = args.as_slice()
                {
                    Some(vec![(
                        field.clone(),
                        argument.clone(),
                        argument.span.clone(),
                    )])
                } else if args
                    .iter()
                    .all(|argument| matches!(argument.kind, ExprKind::Name(_)))
                {
                    Some(
                        args.iter()
                            .map(|argument| {
                                let ExprKind::Name(name) = &argument.kind else {
                                    unreachable!("plain-name constructor argument")
                                };
                                (
                                    self.model.names.short(name).to_string(),
                                    argument.clone(),
                                    argument.span.clone(),
                                )
                            })
                            .collect::<Vec<_>>(),
                    )
                } else {
                    None
                };
                if let Some(fields) = fields {
                    let t = self.record_expression(e, constructor, None, &fields, env, temporal)?;
                    self.model.source_types.insert(e.span.clone(), t);
                    return Ok(t);
                }
            }
            if let Some(source_name) = call_name(callee)
                && let Some(name) = crate::modules::option_helper(&source_name)
                && !env.contains_key("option")
            {
                let actuals = args
                    .iter()
                    .map(|argument| self.expr(argument, env, temporal))
                    .collect::<Result<Vec<_>>>()?;
                let (function_type, result) =
                    self.authored_call(name, &args.iter().collect::<Vec<_>>(), &actuals, &e.span)?;
                self.model
                    .source_types
                    .insert(callee.span.clone(), function_type);
                self.model.source_types.insert(e.span.clone(), result);
                self.model
                    .resolved_calls
                    .insert(e.span.clone(), name.into());
                return Ok(result);
            }
            if let ExprKind::Name(name) = &callee.kind
                && !env.contains_key(name)
                && self
                    .indices
                    .get(name)
                    .is_some_and(|index| matches!(self.declarations[*index].kind, DeclKind::Fn(..)))
            {
                if unprefixed_kinds(name).is_some() {
                    self.model.authored_calls.insert(e.span.clone());
                }
                let actuals = args
                    .iter()
                    .map(|argument| self.expr(argument, env, temporal))
                    .collect::<Result<Vec<_>>>()?;
                let (function_type, result) =
                    self.authored_call(name, &args.iter().collect::<Vec<_>>(), &actuals, &e.span)?;
                self.model
                    .source_types
                    .insert(callee.span.clone(), function_type);
                self.model.source_types.insert(e.span.clone(), result);
                return Ok(result);
            }
            if let Some(name) = call_name(callee) {
                let authored = !name.contains('.')
                    && self.indices.get(&name).is_some_and(|index| {
                        matches!(self.declarations[*index].kind, DeclKind::Fn(..))
                    });
                if !authored
                    && !env.contains_key(name.split('.').next().unwrap())
                    && let Some(t) =
                        self.builtin(&name, args, env, temporal, &e.span, &callee.span)?
                {
                    self.model.source_types.insert(e.span.clone(), t);
                    return Ok(t);
                }
                if authored && !env.contains_key(&name) && unprefixed_kinds(&name).is_some() {
                    self.model.authored_calls.insert(e.span.clone());
                }
            }
            let f = self.expr(callee, env, temporal)?;
            let a = args
                .iter()
                .map(|a| self.expr(a, env, temporal))
                .collect::<Result<Vec<_>>>()?;
            let r = self.model.types.fresh();
            self.apply_type(f, Type::Function(a, r), &e.span)?;
            r
        };
        self.model.source_types.insert(e.span.clone(), t);
        Ok(t)
    }
}
