use super::*;

impl Normalizer<'_> {
    pub(super) fn expr(&mut self, e: &Expr, env: &Scope) -> Result<Value> {
        crate::stack::maybe_grow(|| self.expr_inner(e, env))
    }

    pub(super) fn expr_inner(&mut self, e: &Expr, env: &Scope) -> Result<Value> {
        let (kind, level) = match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::String(_) => {
                (e.kind.clone(), Level::Constant)
            }
            ExprKind::Parenthesized(value) => {
                return self.expr(value, env);
            }
            ExprKind::Tuple(values) => {
                let values = values
                    .iter()
                    .map(|value| self.expr(value, env))
                    .collect::<Result<Vec<_>>>()?;
                let level = values
                    .iter()
                    .fold(Level::Constant, |level, value| level.max(value.level));
                for value in &values {
                    self.data(value, "tuple element")?;
                }
                (
                    ExprKind::Tuple(values.into_iter().map(|value| value.expression).collect()),
                    level,
                )
            }
            ExprKind::Name(name) => {
                if let Some(value) = env.get(name) {
                    return Ok(value.clone());
                }
                (
                    e.kind.clone(),
                    self.levels.get(name).copied().unwrap_or(Level::Constant),
                )
            }
            ExprKind::Prime(_) => (e.kind.clone(), Level::Action),
            ExprKind::After(value) => {
                return self.fixed_after(value, env);
            }
            ExprKind::Unary(op, a) => {
                let a = self.expr(a, env)?;
                if op != "!" {
                    self.data(&a, "arithmetic")?;
                }
                (ExprKind::Unary(op.clone(), Box::new(a.expression)), a.level)
            }
            ExprKind::Binary(..) => return self.binary_value(e, env),
            ExprKind::Index(a, b) => {
                let (a, b) = (self.expr(a, env)?, self.expr(b, env)?);
                self.data(&a, "map lookup")?;
                self.data(&b, "map key")?;
                let level = a.level.max(b.level);
                (
                    ExprKind::Index(Box::new(a.expression), Box::new(b.expression)),
                    level,
                )
            }
            ExprKind::Position(value, position) => {
                let value = self.expr(value, env)?;
                self.data(&value, "tuple position")?;
                (
                    ExprKind::Position(Box::new(value.expression), *position),
                    value.level,
                )
            }
            ExprKind::Slice(value, start, stop) => {
                let value = self.expr(value, env)?;
                self.data(&value, "list slice")?;
                let start = start
                    .as_ref()
                    .map(|bound| self.expr(bound, env))
                    .transpose()?;
                let stop = stop
                    .as_ref()
                    .map(|bound| self.expr(bound, env))
                    .transpose()?;
                let mut level = value.level;
                for bound in start.iter().chain(stop.iter()) {
                    self.data(bound, "list slice bound")?;
                    level = level.max(bound.level);
                }
                (
                    ExprKind::Slice(
                        Box::new(value.expression),
                        start.map(|bound| Box::new(bound.expression)),
                        stop.map(|bound| Box::new(bound.expression)),
                    ),
                    level,
                )
            }
            ExprKind::MapLiteral { spread, entries } => {
                let spread = spread
                    .as_ref()
                    .map(|value| self.expr(value, env))
                    .transpose()?;
                let mut level = spread.as_ref().map_or(Level::Constant, |value| value.level);
                if let Some(value) = &spread {
                    self.data(value, "map spread")?;
                }
                let mut normalized = Vec::new();
                for (key, value) in entries {
                    let key = self.expr(key, env)?;
                    let value = self.expr(value, env)?;
                    self.data(&key, "map key")?;
                    self.data(&value, "map value")?;
                    level = level.max(key.level).max(value.level);
                    normalized.push((key.expression, value.expression));
                }
                (
                    ExprKind::MapLiteral {
                        spread: spread.map(|value| Box::new(value.expression)),
                        entries: normalized,
                    },
                    level,
                )
            }
            ExprKind::Quant {
                binder,
                binder_span,
                pattern,
                domain,
                value,
                temporal: false,
                ..
            } => {
                let domain = self.expr(domain, env)?;
                self.data(&domain, "finite domain")?;
                let (name, matcher, inner) = self.normalized_binder(
                    binder,
                    pattern.as_ref(),
                    binder_span,
                    Level::Constant,
                    env,
                );
                let (normalized_body, value_level) = self.block(value, &inner)?;
                let value = Value {
                    expression: normalized_body.value,
                    level: value_level,
                };
                let level = domain.level.max(value.level);
                let ExprKind::Quant { universal, .. } = e.kind else {
                    unreachable!()
                };
                self.temporal_domain(&domain, &value)?;
                let value = if let Some((input, pattern)) = matcher {
                    self.pattern_case(
                        &e.span,
                        input,
                        pattern,
                        value.expression,
                        Some(self.bool_expr(&e.span, universal)),
                    )
                } else {
                    value.expression
                };
                (
                    ExprKind::Quant {
                        universal,
                        binder: name,
                        binder_span: binder_span.clone(),
                        pattern: None,
                        domain: Box::new(domain.expression),
                        value: value_block(value, &e.span),
                        temporal: false,
                    },
                    level,
                )
            }
            ExprKind::Map { binders, value } => {
                let (binders, inner, mut level) =
                    self.normalized_comprehension_binders(binders, env, &e.span, false)?;
                let (value, value_level) = self.block(value, &inner)?;
                self.data(
                    &Value {
                        expression: value.value.clone(),
                        level: value_level,
                    },
                    "map value",
                )?;
                level = level.max(value_level);
                (
                    ExprKind::Map {
                        binders,
                        value: Box::new(value),
                    },
                    level,
                )
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => {
                let (normalized_binders, inner, mut level) =
                    self.normalized_comprehension_binders(binders, env, &e.span, false)?;
                let predicate = predicate
                    .as_ref()
                    .map(|predicate| self.block(predicate, &inner))
                    .transpose()?;
                if let Some((predicate, predicate_level)) = &predicate {
                    self.data(
                        &Value {
                            expression: predicate.value.clone(),
                            level: *predicate_level,
                        },
                        "set image predicate",
                    )?;
                    level = level.max(*predicate_level);
                }
                let value = self.expr(value, &inner)?;
                self.data(&value, "set image value")?;
                level = level.max(value.level);
                (
                    ExprKind::SetMap {
                        binders: normalized_binders,
                        value: Box::new(value.expression),
                        predicate: predicate.map(|(block, _)| Box::new(block)),
                    },
                    level,
                )
            }
            ExprKind::SetFilter { binders, predicate } => {
                let (binders, inner, mut level) =
                    self.normalized_comprehension_binders(binders, env, &e.span, false)?;
                let (predicate_block, predicate_level) = self.block(predicate, &inner)?;
                let predicate = Value {
                    expression: predicate_block.value,
                    level: predicate_level,
                };
                self.data(&predicate, "set filter predicate")?;
                level = level.max(predicate.level);
                (
                    ExprKind::SetFilter {
                        binders,
                        predicate: value_block(predicate.expression, &e.span),
                    },
                    level,
                )
            }
            ExprKind::ListMap {
                binders,
                value,
                predicate,
            } => {
                let (binders, inner, mut level) =
                    self.normalized_comprehension_binders(binders, env, &e.span, true)?;
                let predicate = predicate
                    .as_ref()
                    .map(|predicate| self.block(predicate, &inner))
                    .transpose()?;
                if let Some((predicate, predicate_level)) = &predicate {
                    self.data(
                        &Value {
                            expression: predicate.value.clone(),
                            level: *predicate_level,
                        },
                        "list image predicate",
                    )?;
                    level = level.max(*predicate_level);
                }
                let value = self.expr(value, &inner)?;
                self.data(&value, "list image value")?;
                level = level.max(value.level);
                (
                    ExprKind::ListMap {
                        binders,
                        value: Box::new(value.expression),
                        predicate: predicate.map(|(block, _)| Box::new(block)),
                    },
                    level,
                )
            }
            ExprKind::ListFilter { binders, predicate } => {
                let (binders, inner, mut level) =
                    self.normalized_comprehension_binders(binders, env, &e.span, true)?;
                let (predicate_block, predicate_level) = self.block(predicate, &inner)?;
                let predicate = Value {
                    expression: predicate_block.value,
                    level: predicate_level,
                };
                self.data(&predicate, "list filter predicate")?;
                level = level.max(predicate.level);
                (
                    ExprKind::ListFilter {
                        binders,
                        predicate: value_block(predicate.expression, &e.span),
                    },
                    level,
                )
            }
            ExprKind::Temporal(op, body) => {
                let (body, _) = self.block(body, env)?;
                (
                    ExprKind::Temporal(op.clone(), Box::new(body)),
                    Level::Temporal,
                )
            }
            ExprKind::Case(value, arms) => {
                let value = self.expr(value, env)?;
                self.data(&value, "case input")?;
                if let [(pattern @ Pattern::Tuple(_), body)] = arms.as_slice() {
                    let inner =
                        self.pattern_extraction_scope(pattern, &value.expression, value.level, env);
                    let (body, body_level) = self.block(body, &inner)?;
                    self.data(
                        &Value {
                            expression: body.value.clone(),
                            level: body_level,
                        },
                        "case result",
                    )?;
                    return Ok(Value {
                        expression: body.value,
                        level: value.level.max(body_level),
                    });
                }
                let mut level = value.level;
                let mut normalized = vec![];
                for (pattern, body) in arms {
                    let mut pattern = pattern.clone();
                    let mut inner = env.clone();
                    if let Pattern::Constructor { name, fields, .. } = &mut pattern {
                        let positional_field = self
                            .model
                            .constructors
                            .get(name)
                            .and_then(|owner| self.model.records.get(owner))
                            .and_then(|record| record.constructor_fields(name))
                            .and_then(|fields| match fields {
                                [(field, _)] => Some(field.clone()),
                                _ => None,
                            });
                        for field in fields {
                            if !field.named
                                && let Some(positional) = &positional_field
                            {
                                field.name = positional.clone();
                            }
                            if field.binding == "_" {
                                continue;
                            }
                            let authored = field.binding.clone();
                            let binding = self.variable(&authored, &field.span, value.level);
                            let ExprKind::Name(name) = &binding.expression.kind else {
                                unreachable!()
                            };
                            field.binding = name.clone();
                            inner.insert(authored, binding);
                        }
                    }
                    let (body, arm_level) = self.block(body, &inner)?;
                    self.data(
                        &Value {
                            expression: body.value.clone(),
                            level: arm_level,
                        },
                        "case result",
                    )?;
                    level = level.max(arm_level);
                    normalized.push((pattern, body));
                }
                (
                    ExprKind::Case(Box::new(value.expression), normalized),
                    level,
                )
            }
            ExprKind::Call(..) => return self.call_expression(e, env),
            ExprKind::Record {
                constructor,
                copy,
                fields,
            } => {
                let copy = copy
                    .as_ref()
                    .map(|value| self.expr(value, env))
                    .transpose()?;
                let mut level = copy.as_ref().map_or(Level::Constant, |value| value.level);
                let mut normalized = Vec::new();
                for (name, value, span) in fields {
                    let value = self.expr(value, env)?;
                    self.data(&value, "record field")?;
                    level = level.max(value.level);
                    normalized.push((name.clone(), value.expression, span.clone()));
                }
                (
                    ExprKind::Record {
                        constructor: constructor.clone(),
                        copy: copy.map(|value| Box::new(value.expression)),
                        fields: normalized,
                    },
                    level,
                )
            }
            ExprKind::Member(record, field) => {
                let record = self.expr(record, env)?;
                (
                    ExprKind::Member(Box::new(record.expression), field.clone()),
                    record.level,
                )
            }
            ExprKind::Lambda(args, ret, body) => {
                let mut args = args.clone();
                let mut inner = env.clone();
                inner.extend(self.parameters(&mut args));
                let (body, level) = self.block(body, &inner)?;
                (ExprKind::Lambda(args, ret.clone(), Box::new(body)), level)
            }
            _ => (e.kind.clone(), Level::State),
        };
        Ok(self.node(e, kind, level))
    }
}
