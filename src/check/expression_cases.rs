use super::*;

impl Checker<'_> {
    pub(super) fn expr_case(&mut self, e: &Expr, env: &Env, temporal: bool) -> Result<Ty> {
        let ExprKind::Case(value, arms) = &e.kind else {
            unreachable!("expression dispatch")
        };
        let t = {
            let input = self.expr(value, env, temporal)?;
            if arms
                .iter()
                .any(|(pattern, _)| matches!(pattern, Pattern::Tuple(_)))
            {
                if arms.len() != 1 || !matches!(arms[0].0, Pattern::Tuple(_)) {
                    return Err(e
                        .span
                        .error("a tuple pattern is exhaustive; use one tuple-pattern case arm"));
                }
                let (pattern, body) = &arms[0];
                let mut body_env = env.clone();
                self.bind_pattern(pattern, input, &mut body_env, &body.span, "a case arm")?;
                self.nested_case_constructors(pattern, input, &e.span);
                return self.block(body, &body_env, temporal);
            }
            if arms
                .iter()
                .any(|(pattern, _)| pattern.constructor_name() != "_")
                && matches!(
                    self.model.types.get(input),
                    Type::Int
                        | Type::String
                        | Type::Set(_)
                        | Type::List(_)
                        | Type::Map(_, _)
                        | Type::Function(_, _)
                )
            {
                return Err(e
                    .span
                    .error("a case pattern is an enum constructor, True, False or _"));
            }
            let result = self.model.types.fresh();
            let mut seen = BTreeSet::new();
            for (i, (pattern, body)) in arms.iter().enumerate() {
                let pattern_name = pattern.constructor_name();
                if !seen.insert(pattern_name.to_string()) {
                    return Err(body.span.error("duplicate case pattern"));
                }
                let mut body_env = env.clone();
                if pattern_name == "_" {
                    if i + 1 != arms.len() {
                        return Err(body.span.error("wildcard must be the last case arm"));
                    }
                    if matches!(pattern, Pattern::Constructor { .. }) {
                        return Err(body.span.error("the wildcard pattern cannot have fields"));
                    }
                } else if pattern_name == "True" || pattern_name == "False" {
                    if matches!(pattern, Pattern::Constructor { .. }) {
                        return Err(body.span.error("Boolean case patterns cannot have fields"));
                    }
                    let pattern = self.scalar(Type::Bool);
                    self.model.types.unify(input, pattern, &value.span)?;
                } else if let Some(name) = self.model.constructors.get(pattern_name).cloned() {
                    if let Some(record) = self.model.records.get(&name).cloned() {
                        let expected = record
                            .constructor_fields(pattern_name)
                            .expect("known constructor fields");
                        match pattern {
                            Pattern::Name(_) if !expected.is_empty() => {
                                return Err(body.span.error(format!(
                                        "constructor {pattern_name} has fields; list every field or end the pattern with `..`"
                                    )));
                            }
                            Pattern::Name(_) => {
                                let (_, instance) = self.record_instance(&name);
                                self.model.types.unify(input, instance, &value.span)?;
                            }
                            Pattern::Constructor { .. } => self.bind_constructor_pattern(
                                pattern,
                                input,
                                &mut body_env,
                                &body.span,
                            )?,
                            Pattern::Tuple(_) => unreachable!("tuple case handled above"),
                        }
                    } else {
                        if matches!(pattern, Pattern::Constructor { .. }) {
                            return Err(body
                                .span
                                .error(format!("enum constructor {pattern_name} has no fields")));
                        }
                        let pattern = self.scalar(Type::Enum(name));
                        self.model.types.unify(input, pattern, &value.span)?;
                    }
                } else if Pattern::names_constructor(pattern_name) {
                    return Err(body.span.error(format!(
                        "unknown case constructor {pattern_name}\n{}",
                        constructor_name_help(pattern_name)
                    )));
                } else {
                    return Err(body
                        .span
                        .error(format!("unknown case constructor {pattern_name}")));
                }
                let facts = if pattern_name == "True" {
                    self.narrowing_facts(value, true, env)
                } else {
                    FactSet::default()
                };
                let t =
                    self.with_narrowing(facts, |checker| checker.block(body, &body_env, temporal))?;
                self.model.types.unify(result, t, &body.value.span)?;
            }
            self.cases.push((
                input,
                arms.iter()
                    .map(|(pattern, _)| pattern.constructor_name().to_string())
                    .collect(),
                e.span.clone(),
            ));
            result
        };
        self.model.source_types.insert(e.span.clone(), t);
        Ok(t)
    }

    fn nested_case_constructors(&mut self, pattern: &Pattern, input: Ty, span: &Span) {
        match pattern {
            Pattern::Name(name) if Pattern::names_constructor(name) => {
                self.cases.push((input, vec![name.clone()], span.clone()));
            }
            Pattern::Name(_) => {}
            Pattern::Constructor { name, .. } => {
                self.cases.push((input, vec![name.clone()], span.clone()));
            }
            Pattern::Tuple(elements) => {
                let Type::Tuple(types) = self.model.types.get(input).clone() else {
                    unreachable!("a bound tuple pattern has a tuple type")
                };
                for (element, ty) in elements.iter().zip(types) {
                    self.nested_case_constructors(element, ty, span);
                }
            }
        }
    }
}
