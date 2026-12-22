use super::*;

impl Normalizer<'_> {
    pub(super) fn call_expression(&mut self, e: &Expr, env: &Scope) -> Result<Value> {
        let ExprKind::Call(f, args) = &e.kind else {
            unreachable!("call dispatch")
        };
        let (kind, level) = {
            let f = f.unparenthesized();
            if matches!(&f.kind, ExprKind::Name(name) if name == "$enabled") {
                let target = args.first().expect("checked enabled operand");
                let (name, arguments) = Self::action_reference(target)?;
                let arguments = arguments
                    .iter()
                    .map(|argument| self.expr(argument, env))
                    .collect::<Result<Vec<_>>>()?;
                let expression = Expr {
                    kind: ExprKind::Call(
                        Box::new(Expr {
                            kind: ExprKind::Name(format!("$enabled${name}")),
                            span: f.span.clone(),
                        }),
                        arguments
                            .into_iter()
                            .map(|argument| argument.expression)
                            .collect(),
                    ),
                    span: e.span.clone(),
                };
                return Ok(Value {
                    expression,
                    level: Level::State,
                });
            }
            if matches!(&f.kind, ExprKind::Name(name) if name == "$guard") {
                return self.guard_reference(
                    args.first().expect("generated guard operand"),
                    env,
                    &e.span,
                );
            }
            if let ExprKind::Name(constructor) = &f.kind
                && self.model.constructors.contains_key(constructor)
            {
                let owner = &self.model.constructors[constructor];
                let declared = self.model.records[owner]
                    .constructor_fields(constructor)
                    .expect("checked constructor");
                let positional = matches!((declared, args.as_slice()), ([_], [_]));
                if !positional
                    && !args.iter().all(|argument| {
                        matches!(argument.unparenthesized().kind, ExprKind::Name(_))
                    })
                {
                    unreachable!("checker accepts only positional or punned constructor calls");
                }
                let mut level = Level::Constant;
                let mut fields = Vec::with_capacity(args.len());
                for (index, argument) in args.iter().enumerate() {
                    let name = if positional {
                        declared[index].0.clone()
                    } else {
                        let ExprKind::Name(name) = &argument.unparenthesized().kind else {
                            unreachable!("plain-name constructor argument")
                        };
                        self.model.names.short(name).to_string()
                    };
                    let value = self.expr(argument, env)?;
                    self.data(&value, "record field")?;
                    level = level.max(value.level);
                    fields.push((name, value.expression, argument.span.clone()));
                }
                return Ok(self.node(
                    e,
                    ExprKind::Record {
                        constructor: constructor.clone(),
                        copy: None,
                        fields,
                    },
                    level,
                ));
            }
            if let ExprKind::Name(name) = &f.kind
                && !env.contains_key(name)
                && let Some((params, body)) = self.helpers.get(name).copied()
            {
                let values = args
                    .iter()
                    .map(|a| self.expr(a, env))
                    .collect::<Result<Vec<_>>>()?;
                let temporal_arguments = values.iter().any(|v| v.level == Level::Temporal);
                let arguments = values.iter().map(|v| v.expression.clone()).collect();
                let signature = (name.clone(), values.iter().map(|v| v.level).collect());
                if self.active_helpers.contains(name) {
                    let level = values
                        .iter()
                        .fold(Level::Constant, |level, value| level.max(value.level));
                    return Ok(self.node(e, ExprKind::Call(Box::new(f.clone()), arguments), level));
                }
                if !temporal_arguments && let Some(level) = self.call_levels.get(&signature) {
                    return Ok(self.node(
                        e,
                        ExprKind::Call(Box::new(f.clone()), arguments),
                        *level,
                    ));
                }
                let contract_scope = (temporal_arguments && self.has_requires(name)).then(|| {
                    params
                        .iter()
                        .zip(&values)
                        .filter(|(p, _)| p.name != "_")
                        .map(|(p, value)| (p.name.clone(), value.clone()))
                        .collect::<Scope>()
                });
                let call_values = values.clone();
                let values = if temporal_arguments {
                    self.range_checked_arguments(params, values, &e.span)
                } else {
                    values
                };
                self.active_helpers.insert(name.clone());
                let result = self.apply(params, body, values, &Scope::new());
                self.active_helpers.remove(name);
                let result = result?;
                let result = if temporal_arguments {
                    let result = self.range_checked_result(name, result, &e.span);
                    self.argument_ranges_at_call(name, params, &call_values, result, &e.span)
                } else {
                    result
                };
                if temporal_arguments {
                    if let Some(scope) = contract_scope {
                        let requires = self
                            .model
                            .declarations
                            .iter()
                            .find_map(|declaration| {
                                if declaration.name != *name {
                                    return None;
                                }
                                let DeclKind::Fn(function) = &declaration.kind else {
                                    return None;
                                };
                                function.requires.clone()
                            })
                            .expect("contract-bearing helper");
                        let requires = self.expr(&requires, &scope)?;
                        return Ok(self.node(
                            e,
                            ExprKind::Call(
                                Box::new(Expr {
                                    kind: ExprKind::Name(format!("$requires${name}")),
                                    span: f.span.clone(),
                                }),
                                vec![requires.expression, result.expression],
                            ),
                            result.level.max(requires.level),
                        ));
                    }
                    return Ok(result);
                }
                if self.expand_helpers
                    && result.level != Level::Constant
                    && !self.has_requires(name)
                    && !self.has_decreases(name)
                    && !self.has_ranged_signature(name)
                {
                    return Ok(result);
                }
                self.call_levels.insert(signature, result.level);
                return Ok(self.node(
                    e,
                    ExprKind::Call(Box::new(f.clone()), arguments),
                    result.level,
                ));
            }
            if let ExprKind::Lambda(params, result, body) = &f.kind {
                let values = args
                    .iter()
                    .map(|a| self.expr(a, env))
                    .collect::<Result<Vec<_>>>()?;
                if !super::values::ranged_signature(params, result.as_ref()) {
                    return self.apply(params, body, values, env);
                }
                let lambda = self.expr(f, env)?;
                let level = values
                    .iter()
                    .fold(lambda.level, |level, value| level.max(value.level));
                let arguments = values.into_iter().map(|value| value.expression).collect();
                let call = ExprKind::Call(Box::new(lambda.expression), arguments);
                return Ok(self.node(e, call, level));
            }
            let name = self
                .model
                .resolved_builtin(e)
                .map(str::to_owned)
                .or_else(|| {
                    call_name(f).filter(|name| !env.contains_key(name.split('.').next().unwrap()))
                });
            if matches!(
                name.as_deref(),
                Some("all.values.set" | "all.values.list" | "any.values.set" | "any.values.list")
            ) {
                let collection = self.expr(&args[0], env)?;
                self.data(&collection, "Boolean collection")?;
                let universal = name.as_deref().unwrap().starts_with("all.");
                let element = self.variable("value", &e.span, Level::Constant);
                let ExprKind::Name(binder) = &element.expression.kind else {
                    unreachable!()
                };
                let binder = binder.clone();
                let (domain, value) = if name.as_deref().unwrap().ends_with(".set") {
                    (collection.expression, element.expression)
                } else {
                    let generated_span = e.span.generated("list.length");
                    let one = Expr {
                        kind: ExprKind::Int("1".into()),
                        span: e.span.clone(),
                    };
                    let length = Expr {
                        kind: ExprKind::Call(
                            Box::new(Expr {
                                kind: ExprKind::Member(
                                    Box::new(Expr {
                                        kind: ExprKind::Name("list".into()),
                                        span: generated_span.clone(),
                                    }),
                                    "length".into(),
                                ),
                                span: generated_span.clone(),
                            }),
                            vec![collection.expression.clone()],
                        ),
                        span: generated_span,
                    };
                    let domain = Expr {
                        kind: ExprKind::Binary(
                            "..".into(),
                            Box::new(one.clone()),
                            Box::new(length),
                        ),
                        span: e.span.clone(),
                    };
                    let index = Expr {
                        kind: ExprKind::Binary(
                            "-".into(),
                            Box::new(element.expression),
                            Box::new(one),
                        ),
                        span: e.span.clone(),
                    };
                    let value = Expr {
                        kind: ExprKind::Index(Box::new(collection.expression), Box::new(index)),
                        span: e.span.clone(),
                    };
                    (domain, value)
                };
                return Ok(self.node(
                    e,
                    ExprKind::Quant {
                        universal,
                        binder,
                        binder_span: e.span.clone(),
                        pattern: None,
                        domain: Box::new(domain),
                        value: value_block(value, &e.span),
                        temporal: false,
                    },
                    collection.level,
                ));
            }
            if matches!(
                name.as_deref(),
                Some(
                    "all"
                        | "any"
                        | "map.from_keys"
                        | "set.filter"
                        | "set.map"
                        | "list.filter"
                        | "list.map"
                )
            ) {
                let domain = self.expr(&args[0], env)?;
                self.data(&domain, "finite domain")?;
                let binder_name = match &args[1].unparenthesized().kind {
                    ExprKind::Lambda(params, _, _) => params.first().map(|p| p.name.clone()),
                    ExprKind::Name(name) => self
                        .helpers
                        .get(name)
                        .and_then(|(params, _)| params.first().map(|p| p.name.clone())),
                    _ => None,
                }
                .unwrap_or_else(|| "_".into());
                let key = self.variable(&binder_name, &e.span, Level::Constant);
                let ExprKind::Name(binder) = &key.expression.kind else {
                    unreachable!()
                };
                let binder = binder.clone();
                let value = self.callback(&args[1], key, env)?;
                let level = domain.level.max(value.level);
                let kind = if name.as_deref() == Some("map.from_keys") {
                    self.data(&value, "map value")?;
                    ExprKind::Map {
                        binders: vec![Binder {
                            name: binder,
                            span: e.span.clone(),
                            pattern: None,
                            domain: domain.expression,
                        }],
                        value: value_block(value.expression, &e.span),
                    }
                } else if name.as_deref() == Some("set.filter") {
                    self.data(&value, "set filter predicate")?;
                    ExprKind::SetFilter {
                        binders: vec![Binder {
                            name: binder,
                            span: e.span.clone(),
                            pattern: None,
                            domain: domain.expression,
                        }],
                        predicate: value_block(value.expression, &e.span),
                    }
                } else if name.as_deref() == Some("set.map") {
                    self.data(&value, "set image value")?;
                    ExprKind::SetMap {
                        binders: vec![Binder {
                            name: binder,
                            span: e.span.clone(),
                            pattern: None,
                            domain: domain.expression,
                        }],
                        value: Box::new(value.expression),
                        predicate: None,
                    }
                } else if name.as_deref() == Some("list.filter") {
                    self.data(&value, "list filter predicate")?;
                    ExprKind::ListFilter {
                        binders: vec![Binder {
                            name: binder,
                            span: e.span.clone(),
                            pattern: None,
                            domain: domain.expression,
                        }],
                        predicate: value_block(value.expression, &e.span),
                    }
                } else if name.as_deref() == Some("list.map") {
                    self.data(&value, "list image value")?;
                    ExprKind::ListMap {
                        binders: vec![Binder {
                            name: binder,
                            span: e.span.clone(),
                            pattern: None,
                            domain: domain.expression,
                        }],
                        value: Box::new(value.expression),
                        predicate: None,
                    }
                } else {
                    self.temporal_domain(&domain, &value)?;
                    ExprKind::Quant {
                        universal: name.as_deref() == Some("all"),
                        binder,
                        binder_span: e.span.clone(),
                        pattern: None,
                        domain: Box::new(domain.expression),
                        value: value_block(value.expression, &e.span),
                        temporal: false,
                    }
                };
                return Ok(self.node(e, kind, level));
            }
            let values = args
                .iter()
                .map(|a| self.expr(a, env))
                .collect::<Result<Vec<_>>>()?;
            let mut level = Level::Constant;
            for value in &values {
                self.data(value, "function argument")?;
                level = level.max(value.level);
            }
            let callee = match &f.kind {
                ExprKind::Name(name) if env.contains_key(name) => env[name].expression.clone(),
                _ => f.clone(),
            };
            (
                ExprKind::Call(
                    Box::new(callee),
                    values.into_iter().map(|v| v.expression).collect(),
                ),
                level,
            )
        };
        Ok(self.node(e, kind, level))
    }

    fn argument_ranges_at_call(
        &mut self,
        name: &str,
        parameters: &[Param],
        values: &[Value],
        result: Value,
        span: &Span,
    ) -> Value {
        let boolean = result.level == Level::Temporal
            || self.model.declarations.iter().any(|declaration| {
                declaration.name == name
                    && matches!(&declaration.kind, DeclKind::Fn(function)
                        if function.result.as_ref().is_some_and(|ty| ty.name == "Bool" && ty.args.is_empty()))
            });
        let mut expression = result.expression;
        let mut level = result.level;
        for (parameter, value) in parameters.iter().zip(values).rev() {
            let Some(annotation) = parameter
                .annotation
                .as_ref()
                .filter(|a| super::values::ranged(a))
            else {
                continue;
            };
            if value.level == Level::Temporal {
                continue;
            }
            level = level.max(value.level);
            let bound = self.variable(&parameter.name, span, value.level);
            let ExprKind::Name(generated) = &bound.expression.kind else {
                unreachable!("generated range-check input is a name")
            };
            let (body, continuation) = if boolean {
                (
                    Expr {
                        kind: ExprKind::Bool(true),
                        span: span.clone(),
                    },
                    Some(expression),
                )
            } else {
                (expression, None)
            };
            let check = Expr {
                kind: ExprKind::Call(
                    Box::new(Expr {
                        kind: ExprKind::Lambda(
                            vec![Param {
                                name: generated.clone(),
                                annotation: Some(annotation.clone()),
                                span: parameter.span.clone(),
                            }],
                            None,
                            Box::new(Block {
                                bindings: Vec::new(),
                                value: body,
                                span: span.clone(),
                            }),
                        ),
                        span: span.clone(),
                    }),
                    vec![value.expression.clone()],
                ),
                span: span.clone(),
            };
            expression = if let Some(continuation) = continuation {
                self.binary(span, "&&", check, continuation)
            } else {
                check
            };
        }
        Value { expression, level }
    }
}
