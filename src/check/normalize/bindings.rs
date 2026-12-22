use super::*;

impl Normalizer<'_> {
    pub(super) fn fresh(&mut self) -> String {
        self.serial += 1;
        format!("$bound_{}", self.serial)
    }

    pub(super) fn variable(&mut self, name: &str, span: &Span, level: Level) -> Value {
        let fresh = self.fresh();
        let authored = self.model.names.binder_text(name);
        self.binding_names.insert(fresh.clone(), authored);
        Value {
            expression: Expr {
                kind: ExprKind::Name(fresh),
                span: span.clone(),
            },
            level,
        }
    }

    pub(super) fn pattern_label(pattern: &Pattern) -> String {
        match pattern {
            Pattern::Name(name) => name.clone(),
            Pattern::Tuple(elements) => format!(
                "({})",
                elements
                    .iter()
                    .map(Self::pattern_label)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Pattern::Constructor { name, fields, rest } => {
                let mut items = fields
                    .iter()
                    .map(|field| {
                        if field.name == field.binding {
                            field.name.clone()
                        } else {
                            format!("{}: {}", field.name, field.binding)
                        }
                    })
                    .collect::<Vec<_>>();
                if *rest {
                    items.push("..".into());
                }
                format!("{name}({})", items.join(", "))
            }
        }
    }

    pub(super) fn pattern_predicate(
        &self,
        pattern: &Pattern,
        input: &Expr,
        span: &Span,
    ) -> Option<Expr> {
        match pattern {
            Pattern::Name(name) if Pattern::names_constructor(name) => Some(self.pattern_case(
                span,
                input.clone(),
                Pattern::Name(name.clone()),
                self.bool_expr(span, true),
                Some(self.bool_expr(span, false)),
            )),
            Pattern::Name(_) => None,
            Pattern::Constructor { name, .. } => Some(self.pattern_case(
                span,
                input.clone(),
                Pattern::Constructor {
                    name: name.clone(),
                    fields: vec![],
                    rest: true,
                },
                self.bool_expr(span, true),
                Some(self.bool_expr(span, false)),
            )),
            Pattern::Tuple(elements) => elements
                .iter()
                .enumerate()
                .filter_map(|(position, element)| {
                    let value = Expr {
                        kind: ExprKind::Position(Box::new(input.clone()), position),
                        span: input.span.clone(),
                    };
                    self.pattern_predicate(element, &value, span)
                })
                .reduce(|left, right| self.binary(span, "&&", left, right)),
        }
    }

    pub(super) fn normalized_binder(
        &mut self,
        binder: &str,
        pattern: Option<&Pattern>,
        span: &Span,
        level: Level,
        env: &Scope,
    ) -> (String, Option<(Expr, Pattern)>, Scope) {
        let display = pattern.map_or_else(|| binder.to_string(), Self::pattern_label);
        let key = self.variable(&display, span, level);
        let ExprKind::Name(name) = &key.expression.kind else {
            unreachable!()
        };
        let name = name.clone();
        let mut inner = env.clone();
        if let Some(pattern @ Pattern::Tuple(_)) = pattern {
            let inner = self.pattern_extraction_scope(pattern, &key.expression, level, env);
            let matcher = self
                .pattern_predicate(pattern, &key.expression, span)
                .map(|predicate| (predicate, Pattern::Name("True".into())));
            return (name, matcher, inner);
        }
        let normalized = pattern.map(|pattern| {
            let mut pattern = pattern.clone();
            if let Pattern::Constructor { fields, .. } = &mut pattern {
                for field in fields {
                    if field.binding == "_" {
                        continue;
                    }
                    let authored = field.binding.clone();
                    let binding = self.variable(&authored, &field.span, level);
                    let ExprKind::Name(fresh) = &binding.expression.kind else {
                        unreachable!()
                    };
                    field.binding = fresh.clone();
                    inner.insert(authored, binding);
                }
            }
            pattern
        });
        if pattern.is_none() {
            inner.insert(binder.to_string(), key.clone());
        }
        let matcher = normalized.map(|pattern| (key.expression, pattern));
        (name, matcher, inner)
    }

    pub(super) fn pattern_case(
        &self,
        span: &Span,
        input: Expr,
        pattern: Pattern,
        value: Expr,
        fallback: Option<Expr>,
    ) -> Expr {
        let mut arms = vec![(
            pattern,
            Block {
                bindings: vec![],
                value,
                span: span.clone(),
            },
        )];
        if let Some(value) = fallback {
            arms.push((
                Pattern::Name("_".into()),
                Block {
                    bindings: vec![],
                    value,
                    span: span.clone(),
                },
            ));
        }
        Expr {
            kind: ExprKind::Case(Box::new(input), arms),
            span: span.clone(),
        }
    }

    pub(super) fn bool_expr(&self, span: &Span, value: bool) -> Expr {
        Expr {
            kind: ExprKind::Bool(value),
            span: span.clone(),
        }
    }

    pub(super) fn pattern_extraction_scope(
        &mut self,
        pattern: &Pattern,
        input: &Expr,
        level: Level,
        env: &Scope,
    ) -> Scope {
        let mut inner = env.clone();
        if let Pattern::Name(name) = pattern {
            if name != "_" && !Pattern::names_constructor(name) {
                inner.insert(
                    name.clone(),
                    Value {
                        expression: input.clone(),
                        level,
                    },
                );
            }
            return inner;
        }
        if let Pattern::Tuple(_) = pattern {
            fn names(
                pattern: &Pattern,
                path: &mut Vec<usize>,
                output: &mut Vec<(Vec<usize>, String)>,
            ) {
                match pattern {
                    Pattern::Name(name) if name != "_" && !Pattern::names_constructor(name) => {
                        output.push((path.clone(), name.clone()))
                    }
                    Pattern::Tuple(elements) => {
                        for (position, element) in elements.iter().enumerate() {
                            path.push(position);
                            names(element, path, output);
                            path.pop();
                        }
                    }
                    Pattern::Name(_) | Pattern::Constructor { .. } => {}
                }
            }
            fn projection(
                pattern: &Pattern,
                path: &mut Vec<usize>,
                target: &[usize],
                binding: &str,
            ) -> Pattern {
                match pattern {
                    Pattern::Tuple(elements) => Pattern::Tuple(
                        elements
                            .iter()
                            .enumerate()
                            .map(|(position, element)| {
                                path.push(position);
                                let projected = projection(element, path, target, binding);
                                path.pop();
                                projected
                            })
                            .collect(),
                    ),
                    Pattern::Name(_) if path.as_slice() == target => Pattern::Name(binding.into()),
                    Pattern::Name(_) | Pattern::Constructor { .. } => Pattern::Name("_".into()),
                }
            }
            let mut bindings = Vec::new();
            names(pattern, &mut Vec::new(), &mut bindings);
            for (path, authored) in bindings {
                let binding = self.variable(&authored, &input.span, level);
                let ExprKind::Name(fresh) = &binding.expression.kind else {
                    unreachable!()
                };
                let extraction = projection(pattern, &mut Vec::new(), &path, fresh);
                inner.insert(
                    authored,
                    Value {
                        expression: self.pattern_case(
                            &input.span,
                            input.clone(),
                            extraction,
                            binding.expression,
                            None,
                        ),
                        level,
                    },
                );
            }
            fn constructors<'p>(
                pattern: &'p Pattern,
                path: &mut Vec<usize>,
                output: &mut Vec<(Vec<usize>, &'p Pattern)>,
            ) {
                match pattern {
                    Pattern::Constructor { .. } => output.push((path.clone(), pattern)),
                    Pattern::Tuple(elements) => {
                        for (position, element) in elements.iter().enumerate() {
                            path.push(position);
                            constructors(element, path, output);
                            path.pop();
                        }
                    }
                    Pattern::Name(_) => {}
                }
            }
            let mut nested = Vec::new();
            constructors(pattern, &mut Vec::new(), &mut nested);
            for (path, element) in nested {
                let value = path.iter().fold(input.clone(), |value, position| Expr {
                    kind: ExprKind::Position(Box::new(value), *position),
                    span: input.span.clone(),
                });
                inner = self.pattern_extraction_scope(element, &value, level, &inner);
            }
            return inner;
        }
        let Pattern::Constructor { name, fields, .. } = pattern else {
            unreachable!()
        };
        let positional_field = self
            .model
            .constructors
            .get(name)
            .and_then(|owner| self.model.records.get(owner))
            .and_then(|record| record.constructor_fields(name))
            .and_then(|fields| match fields {
                [(field, _)] => Some(field.as_str()),
                _ => None,
            });
        for field in fields {
            if field.binding == "_" {
                continue;
            }
            let binding = self.variable(&field.binding, &field.span, level);
            let ExprKind::Name(fresh) = &binding.expression.kind else {
                unreachable!()
            };
            let extraction_pattern = Pattern::Constructor {
                name: name.clone(),
                fields: vec![PatternField {
                    name: if field.named {
                        field.name.clone()
                    } else {
                        positional_field.unwrap_or(&field.name).into()
                    },
                    binding: fresh.clone(),
                    named: true,
                    span: field.span.clone(),
                }],
                rest: true,
            };
            inner.insert(
                field.binding.clone(),
                Value {
                    expression: self.pattern_case(
                        &field.span,
                        input.clone(),
                        extraction_pattern,
                        binding.expression,
                        None,
                    ),
                    level,
                },
            );
        }
        inner
    }

    pub(super) fn parameters(&mut self, args: &mut [Param]) -> Scope {
        let mut env = Scope::new();
        for arg in args {
            let value = self.variable(&arg.name, &arg.span, Level::State);
            if arg.name != "_" {
                env.insert(arg.name.clone(), value.clone());
            }
            if let ExprKind::Name(name) = &value.expression.kind {
                arg.name = name.clone();
            }
        }
        env
    }
}
