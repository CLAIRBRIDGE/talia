use super::*;

impl Normalizer<'_> {
    pub(super) fn type_ranges(&mut self, annotation: &mut TypeSyntax, scope: &Scope) -> Result<()> {
        if let Some(bounds) = &mut annotation.range {
            for bound in [&mut bounds.0, &mut bounds.1] {
                let v = self.expr(bound, scope)?;
                self.data(&v, "range bound")?;
                *bound = v.expression;
            }
        }
        for argument in &mut annotation.args {
            self.type_ranges(argument, scope)?;
        }
        Ok(())
    }

    pub(super) fn data(&self, value: &Value, operation: &str) -> Result<()> {
        if value.level == Level::Temporal {
            Err(value.expression.span.error(format!(
                "{operation} requires a current-state value; this expression describes an execution"
            )))
        } else {
            Ok(())
        }
    }

    pub(super) fn temporal_domain(&self, domain: &Value, body: &Value) -> Result<()> {
        if body.level == Level::Temporal && domain.level != Level::Constant {
            return Err(domain
                .expression
                .span
                .error("temporal quantification requires a constant domain in this backend"));
        }
        Ok(())
    }

    pub(super) fn node(&self, original: &Expr, kind: ExprKind, level: Level) -> Value {
        Value {
            expression: Expr {
                kind,
                span: original.span.clone(),
            },
            level,
        }
    }

    pub(super) fn binary(&self, span: &Span, op: &str, a: Expr, b: Expr) -> Expr {
        Expr {
            kind: ExprKind::Binary(op.into(), Box::new(a), Box::new(b)),
            span: span.clone(),
        }
    }

    pub(super) fn not(&self, expression: Expr) -> Expr {
        Expr {
            span: expression.span.clone(),
            kind: ExprKind::Unary("!".into(), Box::new(expression)),
        }
    }

    pub(super) fn equivalent(&self, span: &Span, a: Expr, b: Expr) -> Expr {
        self.binary(span, "<=>", a, b)
    }

    pub(super) fn binary_value(&mut self, root: &Expr, env: &Scope) -> Result<Value> {
        enum Work<'a> {
            Visit(&'a Expr),
            Combine(&'a Expr, &'a Expr, &'a str),
        }

        let mut work = vec![Work::Visit(root)];
        let mut values = Vec::new();
        while let Some(item) = work.pop() {
            match item {
                Work::Visit(expression) => {
                    if let ExprKind::Binary(operator, left, right) = &expression.kind {
                        work.push(Work::Combine(expression, left, operator));
                        work.push(Work::Visit(right));
                        work.push(Work::Visit(left));
                    } else {
                        values.push(self.expr(expression, env)?);
                    }
                }
                Work::Combine(original, authored_left, operator) => {
                    let right = values.pop().expect("right binary value");
                    let left = values.pop().expect("left binary value");
                    let boolean_equality = matches!(operator, "==" | "!=")
                        && self
                            .model
                            .source_types
                            .get(&authored_left.span)
                            .is_some_and(|ty| matches!(self.model.types.get(*ty), Type::Bool))
                        && match &original.kind {
                            ExprKind::Binary(_, _, authored_right) => self
                                .model
                                .source_types
                                .get(&authored_right.span)
                                .is_some_and(|ty| matches!(self.model.types.get(*ty), Type::Bool)),
                            _ => false,
                        };
                    let level = left.level.max(right.level);
                    let expression = if operator == "<=>" || boolean_equality {
                        let equivalent =
                            self.equivalent(&original.span, left.expression, right.expression);
                        if operator == "!=" {
                            self.not(equivalent)
                        } else {
                            equivalent
                        }
                    } else {
                        if !matches!(operator, "&&" | "||" | "=>") {
                            self.data(&left, &format!("operator {operator}"))?;
                            self.data(&right, &format!("operator {operator}"))?;
                        }
                        Expr {
                            kind: ExprKind::Binary(
                                operator.into(),
                                Box::new(left.expression),
                                Box::new(right.expression),
                            ),
                            span: original.span.clone(),
                        }
                    };
                    values.push(Value { expression, level });
                }
            }
        }
        Ok(values.pop().expect("normalized binary root"))
    }

    pub(super) fn block(&mut self, b: &Block, outer: &Scope) -> Result<(Block, Level)> {
        let mut env = outer.clone();
        for (name, expression) in &b.bindings {
            self.value_binding(expression)?;
            let value = self.expr(expression, &env)?;
            if name != "_" {
                env.insert(name.clone(), value);
            }
        }
        let value = self.expr(&b.value, &env)?;
        Ok((
            Block {
                bindings: vec![],
                value: value.expression,
                span: b.span.clone(),
            },
            value.level,
        ))
    }

    pub(super) fn value_binding(&self, expression: &Expr) -> Result<()> {
        if self
            .model
            .source_types
            .get(&expression.span)
            .is_some_and(|ty| matches!(self.model.types.get(*ty), Type::Function(..)))
        {
            return Err(expression
                .span
                .error("function values can only be passed as function arguments"));
        }
        Ok(())
    }

    pub(super) fn apply(
        &mut self,
        args: &[Param],
        body: &Block,
        values: Vec<Value>,
        outer: &Scope,
    ) -> Result<Value> {
        let mut env = outer.clone();
        for (arg, value) in args.iter().zip(values) {
            if arg.name != "_" {
                env.insert(arg.name.clone(), value);
            }
        }
        let (body, level) = self.block(body, &env)?;
        Ok(Value {
            expression: body.value,
            level,
        })
    }

    pub(super) fn fixed_after(&mut self, expression: &Expr, env: &Scope) -> Result<Value> {
        let mut inner = env.clone();
        let mut parameters = Vec::new();
        let mut arguments = Vec::new();
        for (name, value) in env {
            if value.level < Level::State {
                continue;
            }
            let parameter = self.variable(name, &expression.span, value.level);
            let ExprKind::Name(generated) = &parameter.expression.kind else {
                unreachable!("generated fixed input is a name")
            };
            let generated = generated.clone();
            inner.insert(name.clone(), parameter);
            parameters.push(Param {
                name: generated,
                annotation: None,
                span: expression.span.clone(),
            });
            arguments.push(value.expression.clone());
        }
        let value = self.expr(expression, &inner)?;
        let after = Expr {
            kind: ExprKind::After(Box::new(value.expression)),
            span: expression.span.clone(),
        };
        let expression = if parameters.is_empty() {
            after
        } else {
            let function = Expr {
                kind: ExprKind::Lambda(
                    parameters,
                    None,
                    Box::new(Block {
                        bindings: Vec::new(),
                        value: after,
                        span: expression.span.clone(),
                    }),
                ),
                span: expression.span.clone(),
            };
            Expr {
                kind: ExprKind::Call(Box::new(function), arguments),
                span: expression.span.clone(),
            }
        };
        Ok(Value {
            expression,
            level: Level::Action,
        })
    }

    pub(super) fn has_decreases(&self, name: &str) -> bool {
        self.model.declarations.iter().any(|declaration| {
            declaration.name == name
                && matches!(&declaration.kind, DeclKind::Fn(function) if function.decreases.is_some())
        })
    }

    pub(super) fn has_requires(&self, name: &str) -> bool {
        self.model.declarations.iter().any(|declaration| {
            declaration.name == name
                && matches!(&declaration.kind, DeclKind::Fn(function) if function.requires.is_some())
        })
    }

    pub(super) fn range_checked_arguments(
        &mut self,
        parameters: &[Param],
        values: Vec<Value>,
        span: &Span,
    ) -> Vec<Value> {
        parameters
            .iter()
            .zip(values)
            .map(|(parameter, value)| {
                let Some(annotation) = parameter.annotation.as_ref().filter(|a| ranged(a)) else {
                    return value;
                };
                if value.level == Level::Temporal {
                    return value;
                }
                let bound = self.variable(&parameter.name, span, value.level);
                let ExprKind::Name(generated) = &bound.expression.kind else {
                    unreachable!("generated range-check input is a name")
                };
                let function = Expr {
                    kind: ExprKind::Lambda(
                        vec![Param {
                            name: generated.clone(),
                            annotation: Some(annotation.clone()),
                            span: parameter.span.clone(),
                        }],
                        None,
                        Box::new(Block {
                            bindings: Vec::new(),
                            value: bound.expression.clone(),
                            span: span.clone(),
                        }),
                    ),
                    span: span.clone(),
                };
                Value {
                    expression: Expr {
                        kind: ExprKind::Call(Box::new(function), vec![value.expression]),
                        span: span.clone(),
                    },
                    level: value.level,
                }
            })
            .collect()
    }

    pub(super) fn range_checked_result(&mut self, name: &str, result: Value, span: &Span) -> Value {
        if result.level == Level::Temporal {
            return result;
        }
        let annotation = self.model.declarations.iter().find_map(|declaration| {
            if declaration.name != name {
                return None;
            }
            match &declaration.kind {
                DeclKind::Fn(function) => function.result.clone().filter(ranged),
                _ => None,
            }
        });
        let Some(annotation) = annotation else {
            return result;
        };
        let bound = self.variable(&format!("{name} return value"), span, result.level);
        let ExprKind::Name(generated) = &bound.expression.kind else {
            unreachable!("generated range-check input is a name")
        };
        let function = Expr {
            kind: ExprKind::Lambda(
                vec![Param {
                    name: generated.clone(),
                    annotation: Some(annotation),
                    span: span.clone(),
                }],
                None,
                Box::new(Block {
                    bindings: Vec::new(),
                    value: bound.expression.clone(),
                    span: span.clone(),
                }),
            ),
            span: span.clone(),
        };
        Value {
            expression: Expr {
                kind: ExprKind::Call(Box::new(function), vec![result.expression]),
                span: span.clone(),
            },
            level: result.level,
        }
    }

    pub(super) fn has_ranged_signature(&self, name: &str) -> bool {
        self.model.declarations.iter().any(|declaration| {
            declaration.name == name
                && matches!(&declaration.kind, DeclKind::Fn(function)
                    if ranged_signature(&function.parameters, function.result.as_ref()))
        })
    }

    pub(super) fn callback(&mut self, f: &Expr, value: Value, env: &Scope) -> Result<Value> {
        let f = f.unparenthesized();
        match &f.kind {
            ExprKind::Lambda(args, result, body) => {
                if !ranged_signature(args, result.as_ref()) {
                    return self.apply(args, body, vec![value], env);
                }
                let lambda = self.expr(f, env)?;
                let level = lambda.level.max(value.level);
                Ok(self.kept_callback(f, lambda.expression, value, true, level))
            }
            ExprKind::Name(name) if !env.contains_key(name) && self.helpers.contains_key(name) => {
                let (args, body) = self.helpers[name];
                let result = self.apply(args, body, vec![value.clone()], &Scope::new())?;
                let ranged = self.has_ranged_signature(name);
                if ranged || self.has_requires(name) {
                    return Ok(self.kept_callback(f, f.clone(), value, ranged, result.level));
                }
                Ok(result)
            }
            _ => Err(f
                .span
                .error("higher-order helper parameters are unsupported")),
        }
    }

    fn kept_callback(
        &mut self,
        f: &Expr,
        function: Expr,
        value: Value,
        ranged: bool,
        level: Level,
    ) -> Value {
        let call = f.span.generated("callback call");
        let mut argument = value.expression;
        if let Some(type_id) = self.model.source_type(f)
            && let Type::Function(parameters, result) = self.model.types.get(type_id)
        {
            self.callback_types.push((call.clone(), *result));
            if ranged && let Some(parameter) = parameters.first() {
                argument.span = f.span.generated("callback argument");
                self.callback_types
                    .push((argument.span.clone(), *parameter));
            }
        }
        Value {
            expression: Expr {
                kind: ExprKind::Call(Box::new(function), vec![argument]),
                span: call,
            },
            level,
        }
    }

    pub(super) fn normalized_comprehension_binders(
        &mut self,
        binders: &[Binder],
        env: &Scope,
        span: &Span,
        list: bool,
    ) -> Result<(Vec<Binder>, Scope, Level)> {
        let mut inner = env.clone();
        let mut normalized = Vec::with_capacity(binders.len());
        let mut level = Level::Constant;
        for Binder {
            name,
            span: binder_span,
            pattern,
            domain,
        } in binders
        {
            let normalized_domain = self.expr(domain, &inner)?;
            self.data(&normalized_domain, "finite domain")?;
            level = level.max(normalized_domain.level);
            let display = pattern
                .as_ref()
                .map_or_else(|| name.clone(), Self::pattern_label);
            let key = self.variable(&display, binder_span, Level::Constant);
            let ExprKind::Name(fresh) = &key.expression.kind else {
                unreachable!()
            };
            let fresh = fresh.clone();
            let mut domain = normalized_domain.expression;
            if let Some(pattern) = pattern {
                inner = self.pattern_extraction_scope(
                    pattern,
                    &key.expression,
                    Level::Constant,
                    &inner,
                );
                if let Some(matches) = self.pattern_predicate(pattern, &key.expression, span) {
                    let binders = vec![Binder {
                        name: fresh.clone(),
                        span: binder_span.clone(),
                        pattern: None,
                        domain,
                    }];
                    domain = Expr {
                        kind: if list {
                            ExprKind::ListFilter {
                                binders,
                                predicate: value_block(matches, span),
                            }
                        } else {
                            ExprKind::SetFilter {
                                binders,
                                predicate: value_block(matches, span),
                            }
                        },
                        span: span.clone(),
                    };
                }
            } else {
                inner.insert(name.clone(), key);
            }
            normalized.push(Binder {
                name: fresh,
                span: binder_span.clone(),
                pattern: None,
                domain,
            });
        }
        Ok((normalized, inner, level))
    }
}

pub(super) fn ranged(ty: &TypeSyntax) -> bool {
    ty.range.is_some() || ty.args.iter().any(ranged)
}

pub(super) fn ranged_signature(parameters: &[Param], result: Option<&TypeSyntax>) -> bool {
    parameters
        .iter()
        .filter_map(|parameter| parameter.annotation.as_ref())
        .any(ranged)
        || result.is_some_and(ranged)
}
