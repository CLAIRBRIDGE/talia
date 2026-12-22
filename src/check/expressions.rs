use super::*;

impl Checker<'_> {
    pub(super) fn expr(&mut self, e: &Expr, env: &Env, temporal: bool) -> Result<Ty> {
        crate::stack::maybe_grow(|| self.expr_inner(e, env, temporal))
    }

    pub(super) fn expr_inner(&mut self, e: &Expr, env: &Env, temporal: bool) -> Result<Ty> {
        let t = match &e.kind {
            ExprKind::Parenthesized(value) => self.expr(value, env, temporal)?,
            ExprKind::Int(_) => self.scalar(Type::Int),
            ExprKind::Bool(_) => self.scalar(Type::Bool),
            ExprKind::String(value) => {
                if let Some(character) = value.chars().find(|c| {
                    *c as u32 > 255 || (c.is_control() && !matches!(c, '\n' | '\r' | '\t'))
                }) {
                    return Err(e.span.error(format!(
                        "string character U+{:04X} is unsupported by the current TLA+ backend",
                        character as u32
                    )));
                }
                self.scalar(Type::String)
            }
            ExprKind::Unreachable(_) => {
                let ty = self.model.types.fresh();
                self.unreachable_uses.push((ty, e.span.clone()));
                ty
            }
            ExprKind::Tuple(values) => {
                let values = values
                    .iter()
                    .map(|value| self.expr(value, env, temporal))
                    .collect::<Result<Vec<_>>>()?;
                self.scalar(Type::Tuple(values))
            }
            ExprKind::Name(..) => return self.expr_name(e, env, temporal),
            ExprKind::Prime(..) => return self.expr_prime(e),
            ExprKind::After(..) => return self.expr_after(e, env, temporal),
            ExprKind::Unary(op, value) => {
                let v = self.expr(value, env, temporal)?;
                self.want(v, if op == "!" { Type::Bool } else { Type::Int }, &e.span)?;
                v
            }
            ExprKind::Binary(..) => {
                return self.binary_expr(e, env, temporal);
            }
            ExprKind::Index(map, key) => {
                let m = self.expr(map, env, temporal)?;
                let k = self.expr(key, env, temporal)?;
                let v = self.model.types.fresh();
                match self.model.types.get(m).clone() {
                    Type::Map(expected, value) => {
                        self.model.types.unify_found_first(k, expected, &key.span)?;
                        self.model.types.unify(v, value, &e.span)?;
                    }
                    Type::List(value) => {
                        self.want(k, Type::Int, &key.span)?;
                        self.model.types.unify(v, value, &e.span)?;
                    }
                    Type::Var => self.deferred.push(Deferred {
                        kind: DeferredKind::Index { key: k },
                        selector: m,
                        result: v,
                        selector_name: expression_label(map),
                        span: e.span.clone(),
                    }),
                    _ => {
                        return Err(map.span.error(format!(
                            "indexing needs a map or a list; {} is {}",
                            expression_label(map),
                            self.model.types.show(m)
                        )));
                    }
                }
                v
            }
            ExprKind::Position(tuple, position) => {
                let tuple_type = self.expr(tuple, env, temporal)?;
                match self.model.types.get(tuple_type).clone() {
                    Type::Tuple(values) => values.get(*position).copied().ok_or_else(|| {
                        e.span.error(format!(
                            "tuple position {position} is out of range for {} positions",
                            values.len()
                        ))
                    })?,
                    Type::Var => {
                        let result = self.model.types.fresh();
                        self.deferred.push(Deferred {
                            kind: DeferredKind::Position {
                                position: *position,
                            },
                            selector: tuple_type,
                            result,
                            selector_name: expression_label(tuple),
                            span: e.span.clone(),
                        });
                        result
                    }
                    _ => {
                        return Err(tuple.span.error(format!(
                            "tuple position access needs a tuple, found {}",
                            self.model.types.show(tuple_type)
                        )));
                    }
                }
            }
            ExprKind::Slice(list, start, stop) => {
                let list_type = self.expr(list, env, temporal)?;
                let element = self.model.types.fresh();
                self.want(list_type, Type::List(element), &list.span)?;
                for bound in [start.as_deref(), stop.as_deref()].into_iter().flatten() {
                    let bound_type = self.expr(bound, env, temporal)?;
                    self.want(bound_type, Type::Int, &bound.span)?;
                }
                list_type
            }
            ExprKind::Member(..) => return self.expr_member(e, env, temporal),
            ExprKind::MapLiteral { spread, entries } => {
                let key = self.model.types.fresh();
                let value = self.model.types.fresh();
                let map_type = self.scalar(Type::Map(key, value));
                if let Some(source) = spread {
                    let source_type = self.expr(source, env, temporal)?;
                    self.model
                        .types
                        .unify(map_type, source_type, &source.span)?;
                }
                for (entry_key, entry_value) in entries {
                    let actual_key = self.expr(entry_key, env, temporal)?;
                    let actual_value = self.expr(entry_value, env, temporal)?;
                    self.model.types.unify(key, actual_key, &entry_key.span)?;
                    self.model
                        .types
                        .unify(value, actual_value, &entry_value.span)?;
                }
                if self.model.types.contains_function(key)
                    || self.model.types.contains_function(value)
                {
                    return Err(e.span.error("function values cannot be stored in a map"));
                }
                if spread.is_none() {
                    self.record_map_literal(e, entries, env);
                }
                map_type
            }
            ExprKind::Record {
                constructor,
                copy,
                fields,
            } => self.record_expression(e, constructor, copy.as_deref(), fields, env, temporal)?,
            ExprKind::Quant {
                universal,
                binder,
                binder_span,
                pattern,
                domain,
                value,
                temporal: false,
                ..
            } => {
                let d = self.expr(domain, env, temporal)?;
                let k = match self.model.types.get(d).clone() {
                    Type::Set(element) | Type::List(element) => element,
                    Type::Var => {
                        let element = self.model.types.fresh();
                        self.want(d, Type::Set(element), &domain.span)?;
                        element
                    }
                    _ => {
                        return Err(domain.span.error(format!(
                            "a quantifier domain must be a set or list; {} is {}",
                            expression_label(domain),
                            self.model.types.show(d)
                        )));
                    }
                };
                let mut inner = env.clone();
                if let Some(pattern) = pattern {
                    let place = if *universal {
                        "an `all` binder"
                    } else {
                        "an `any` binder"
                    };
                    self.bind_pattern(pattern, k, &mut inner, binder_span, place)?;
                } else {
                    self.bind(&mut inner, binder, k, binder_span)?;
                }
                let v = self.block(value, &inner, temporal)?;
                self.want(v, Type::Bool, &value.span)?;
                v
            }
            ExprKind::Map { binders, value } => {
                let mut inner = env.clone();
                let mut keys = Vec::with_capacity(binders.len());
                for Binder {
                    name,
                    span,
                    pattern,
                    domain,
                } in binders
                {
                    let domain_type = self.expr(domain, &inner, temporal)?;
                    let key = self.model.types.fresh();
                    self.want(domain_type, Type::Set(key), &domain.span)?;
                    if let Some(pattern) = pattern {
                        self.bind_pattern(pattern, key, &mut inner, span, "a map comprehension")?;
                    } else {
                        self.bind(&mut inner, name, key, span)?;
                    }
                    keys.push(key);
                }
                let value_type = self.block(value, &inner, temporal)?;
                let key = if keys.len() == 1 {
                    keys[0]
                } else {
                    self.scalar(Type::Tuple(keys))
                };
                if self.model.types.contains_function(key)
                    || self.model.types.contains_function(value_type)
                {
                    return Err(e.span.error("function values cannot be stored in a map"));
                }
                self.scalar(Type::Map(key, value_type))
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => {
                let mut inner = env.clone();
                for Binder {
                    name,
                    span,
                    pattern,
                    domain,
                } in binders
                {
                    let d = self.expr(domain, &inner, temporal)?;
                    let k = self.model.types.fresh();
                    self.want(d, Type::Set(k), &domain.span)?;
                    if let Some(pattern) = pattern {
                        self.bind_pattern(pattern, k, &mut inner, span, "a set image")?;
                    } else {
                        self.bind(&mut inner, name, k, span)?;
                    }
                }
                if let Some(predicate) = predicate {
                    let p = self.block(predicate, &inner, temporal)?;
                    self.want(p, Type::Bool, &predicate.span)?;
                }
                let v = self.expr(value, &inner, temporal)?;
                if self.model.types.contains_function(v) {
                    return Err(e.span.error("function values cannot be stored in a set"));
                }
                self.scalar(Type::Set(v))
            }
            ExprKind::SetFilter { binders, predicate } => {
                let mut inner = env.clone();
                let mut keys = Vec::with_capacity(binders.len());
                for Binder {
                    name,
                    span,
                    pattern,
                    domain,
                } in binders
                {
                    let domain_type = self.expr(domain, &inner, temporal)?;
                    let key = self.model.types.fresh();
                    self.want(domain_type, Type::Set(key), &domain.span)?;
                    if let Some(pattern) = pattern {
                        self.bind_pattern(pattern, key, &mut inner, span, "a set filter")?;
                    } else {
                        self.bind(&mut inner, name, key, span)?;
                    }
                    keys.push(key);
                }
                let predicate_type = self.block(predicate, &inner, temporal)?;
                self.want(predicate_type, Type::Bool, &predicate.span)?;
                let key = if keys.len() == 1 {
                    keys[0]
                } else {
                    self.scalar(Type::Tuple(keys))
                };
                self.scalar(Type::Set(key))
            }
            ExprKind::ListMap {
                binders,
                value,
                predicate,
            } => {
                let mut inner = env.clone();
                for Binder {
                    name,
                    span,
                    pattern,
                    domain,
                } in binders
                {
                    let domain_type = self.expr(domain, &inner, temporal)?;
                    let element = self.model.types.fresh();
                    self.want(domain_type, Type::List(element), &domain.span)?;
                    if let Some(pattern) = pattern {
                        self.bind_pattern(pattern, element, &mut inner, span, "a list image")?;
                    } else {
                        self.bind(&mut inner, name, element, span)?;
                    }
                }
                if let Some(predicate) = predicate {
                    let predicate_type = self.block(predicate, &inner, temporal)?;
                    self.want(predicate_type, Type::Bool, &predicate.span)?;
                }
                let value_type = self.expr(value, &inner, temporal)?;
                self.scalar(Type::List(value_type))
            }
            ExprKind::ListFilter { binders, predicate } => {
                let mut inner = env.clone();
                let mut elements = Vec::with_capacity(binders.len());
                for Binder {
                    name,
                    span,
                    pattern,
                    domain,
                } in binders
                {
                    let domain_type = self.expr(domain, &inner, temporal)?;
                    let element = self.model.types.fresh();
                    self.want(domain_type, Type::List(element), &domain.span)?;
                    if let Some(pattern) = pattern {
                        self.bind_pattern(pattern, element, &mut inner, span, "a list filter")?;
                    } else {
                        self.bind(&mut inner, name, element, span)?;
                    }
                    elements.push(element);
                }
                let predicate_type = self.block(predicate, &inner, temporal)?;
                self.want(predicate_type, Type::Bool, &predicate.span)?;
                let element = if elements.len() == 1 {
                    elements[0]
                } else {
                    self.scalar(Type::Tuple(elements))
                };
                self.scalar(Type::List(element))
            }
            ExprKind::Quant { temporal: true, .. } => {
                return Err(e.span.error(
                    "infinite time quantification is supported only in the recognized spec pattern",
                ));
            }
            ExprKind::Lambda(args, ret, body) => {
                let ts = args.iter().map(|_| self.model.types.fresh()).collect();
                let r = self.model.types.fresh();
                let f = self.scalar(Type::Function(ts, r));
                let mut inner = env.clone();
                for (n, t) in self.arguments(f, args)? {
                    self.bind(&mut inner, &n, t, &e.span)?;
                }
                let value = self.block(body, &inner, temporal)?;
                self.model.types.unify(r, value, &body.span)?;
                if let Some(ret) = ret {
                    let rt = self.annotation(ret)?;
                    self.model.types.unify_found_first(r, rt, &ret.span)?;
                }
                f
            }
            ExprKind::Case(..) => return self.expr_case(e, env, temporal),
            ExprKind::Temporal(_, b) => {
                if !temporal {
                    return Err(e
                        .span
                        .error("temporal expression is not allowed in a state/pure expression"));
                }
                let actions = self.step_action_names();
                let bound = env.iter().map(|(name, _)| name.as_str()).collect::<Bound>();
                if self.prime_context == PrimeContext::Temporal
                    && let Some(step) =
                        temporal_step_form(e, &actions.iter().map(String::as_str).collect(), &bound)
                {
                    self.prime_context = PrimeContext::TemporalStep;
                    let value = self.block(step, env, false);
                    self.prime_context = PrimeContext::Temporal;
                    let value = value?;
                    self.want(value, Type::Bool, &step.span)?;
                    return Ok(value);
                }
                let value = self.block(b, env, true)?;
                self.want(value, Type::Bool, &b.span)?;
                value
            }
            ExprKind::Call(..) => return self.expr_call(e, env, temporal),
        };
        self.model.source_types.insert(e.span.clone(), t);
        Ok(t)
    }
}
