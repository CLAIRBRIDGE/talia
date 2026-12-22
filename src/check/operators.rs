use super::*;

impl Checker<'_> {
    pub(super) fn binary_expr(
        &mut self,
        expression: &Expr,
        env: &Env,
        temporal: bool,
    ) -> Result<Ty> {
        enum Work<'a> {
            Visit(&'a Expr, FactSet),
            Combine(&'a Expr, &'a str, &'a Expr, &'a Expr),
        }

        let mut work = vec![Work::Visit(expression, self.narrowed_options.clone())];
        let mut values = Vec::new();
        let mut narrowing_cache = HashMap::new();
        while let Some(item) = work.pop() {
            match item {
                Work::Visit(expression, facts) => {
                    if let ExprKind::Binary(operator, left, right) = &expression.kind {
                        let mut right_facts = facts.clone();
                        right_facts.extend(match operator.as_str() {
                            "&&" | "=>" => {
                                self.narrowing_facts_cached(left, true, env, &mut narrowing_cache)
                            }
                            "||" => {
                                self.narrowing_facts_cached(left, false, env, &mut narrowing_cache)
                            }
                            _ => FactSet::default(),
                        });
                        work.push(Work::Combine(expression, operator, left, right));
                        work.push(Work::Visit(right, right_facts));
                        work.push(Work::Visit(left, facts));
                    } else {
                        let saved = std::mem::replace(&mut self.narrowed_options, facts);
                        let result = self.expr(expression, env, temporal);
                        self.narrowed_options = saved;
                        values.push(result?);
                    }
                }
                Work::Combine(expression, operator, left, right) => {
                    let right_type = values.pop().expect("right binary type");
                    let left_type = values.pop().expect("left binary type");
                    values.push(
                        self.binary_types(
                            expression, operator, left, right, left_type, right_type,
                        )?,
                    );
                }
            }
        }
        Ok(values.pop().expect("binary expression type"))
    }

    pub(super) fn binary_types(
        &mut self,
        expression: &Expr,
        operator: &str,
        left: &Expr,
        right: &Expr,
        left_type: Ty,
        right_type: Ty,
    ) -> Result<Ty> {
        let result = match operator {
            "??" => {
                let name = "talia__option__unwrap_or";
                let arguments = [left, right];
                let (function_type, result) = self.authored_call(
                    name,
                    &arguments,
                    &[left_type, right_type],
                    &expression.span,
                )?;
                self.model
                    .implicit_call_indices
                    .entry(expression.span.clone())
                    .or_insert(self.model.implicit_calls.len());
                self.model.implicit_calls.push(ImplicitCall {
                    name: name.into(),
                    function_type,
                    span: expression.span.clone(),
                });
                result
            }
            "&&" | "||" | "=>" | "<=>" => {
                self.want(left_type, Type::Bool, &left.span)?;
                self.want(right_type, Type::Bool, &right.span)?;
                self.scalar(Type::Bool)
            }
            "==" | "!=" => {
                self.model
                    .types
                    .unify(left_type, right_type, &expression.span)?;
                if self.model.types.contains_function(left_type) {
                    return Err(expression.span.error("function values cannot be compared"));
                }
                self.scalar(Type::Bool)
            }
            "union" | "intersect" | "subseteq" => {
                let element = self.model.types.fresh();
                self.want(left_type, Type::Set(element), &left.span)?;
                self.want(right_type, Type::Set(element), &right.span)?;
                self.reject_mixed_set_operators(expression, operator, left, right)?;
                if operator == "subseteq" {
                    self.scalar(Type::Bool)
                } else {
                    left_type
                }
            }
            "in" | "notin" => {
                let result = self.scalar(Type::Bool);
                match self.model.types.get(right_type).clone() {
                    Type::Set(element) | Type::List(element) => {
                        self.model
                            .types
                            .unify_found_first(left_type, element, &left.span)?;
                    }
                    Type::Map(key, _) => {
                        self.model
                            .types
                            .unify_found_first(left_type, key, &left.span)?;
                    }
                    Type::Var => self.deferred.push(Deferred {
                        kind: DeferredKind::Contains { element: left_type },
                        selector: right_type,
                        result,
                        selector_name: expression_label(right),
                        span: expression.span.clone(),
                    }),
                    _ => {
                        return Err(right.span.error(format!(
                            "in needs a set, list, or map; {} is {}",
                            expression_label(right),
                            self.model.types.show(right_type)
                        )));
                    }
                }
                result
            }
            "+" => match (
                self.model.types.get(left_type).clone(),
                self.model.types.get(right_type).clone(),
            ) {
                (Type::List(left_element), Type::List(right_element)) => {
                    self.model
                        .types
                        .unify(left_element, right_element, &expression.span)?;
                    left_type
                }
                (Type::Var, Type::List(element)) => {
                    self.want(left_type, Type::List(element), &left.span)?;
                    left_type
                }
                (Type::List(element), Type::Var) => {
                    self.want(right_type, Type::List(element), &right.span)?;
                    left_type
                }
                (Type::List(_), _) | (_, Type::List(_)) => {
                    return Err(expression.span.error(format!(
                        "cannot add {} and {}; to add one element, write xs + [x]",
                        self.model.types.show(left_type),
                        self.model.types.show(right_type)
                    )));
                }
                _ => {
                    self.want(left_type, Type::Int, &left.span)?;
                    self.want(right_type, Type::Int, &right.span)?;
                    left_type
                }
            },
            "-" => match (
                self.model.types.get(left_type).clone(),
                self.model.types.get(right_type).clone(),
            ) {
                (Type::Set(left_element), Type::Set(right_element)) => {
                    self.model
                        .types
                        .unify(left_element, right_element, &expression.span)?;
                    self.reject_mixed_set_operators(expression, operator, left, right)?;
                    left_type
                }
                (Type::Set(_), _) => {
                    return Err(expression.span.error(format!(
                        "cannot subtract {} from {}; to remove one element, write {} - {{{}}}",
                        self.model.types.show(right_type),
                        self.model.types.show(left_type),
                        expression_label(left),
                        expression_label(right)
                    )));
                }
                (_, Type::Set(_)) => {
                    return Err(expression.span.error(format!(
                        "cannot subtract {} from {}",
                        self.model.types.show(right_type),
                        self.model.types.show(left_type)
                    )));
                }
                _ => {
                    self.want(left_type, Type::Int, &left.span)?;
                    self.want(right_type, Type::Int, &right.span)?;
                    left_type
                }
            },
            "*" | "//" | "%" | "^" | "<" | ">" | "<=" | ">=" | ".." => {
                self.want(left_type, Type::Int, &left.span)?;
                self.want(right_type, Type::Int, &right.span)?;
                if operator == ".." {
                    self.scalar(Type::Set(left_type))
                } else if ["<", ">", "<=", ">="].contains(&operator) {
                    self.scalar(Type::Bool)
                } else {
                    left_type
                }
            }
            _ => {
                return Err(expression.span.error(format!(
                    "operator {operator} is only supported in the recognized spec pattern"
                )));
            }
        };
        self.model
            .source_types
            .insert(expression.span.clone(), result);
        Ok(result)
    }

    pub(super) fn reject_mixed_set_operators(
        &self,
        expression: &Expr,
        current: &str,
        left: &Expr,
        right: &Expr,
    ) -> Result<()> {
        fn set_operator(value: &Expr) -> Option<(&str, &Expr, &Expr)> {
            match &value.kind {
                ExprKind::Binary(operator, first, second)
                    if matches!(operator.as_str(), "union" | "intersect" | "subseteq" | "-") =>
                {
                    Some((operator.as_str(), first.as_ref(), second.as_ref()))
                }
                _ => None,
            }
        }
        if let Some((previous, first, second)) = set_operator(left)
            && previous != current
        {
            return Err(expression.span.error(format!(
                "mixed set operators need parentheses; write either ({}) {current} {} or {} {previous} ({} {current} {})",
                crate::structure::expression_text(left),
                crate::structure::expression_text(right),
                crate::structure::expression_text(first),
                crate::structure::expression_text(second),
                crate::structure::expression_text(right),
            )));
        }
        if let Some((next, second, third)) = set_operator(right)
            && next != current
        {
            return Err(expression.span.error(format!(
                "mixed set operators need parentheses; write either ({} {current} {}) {next} {} or {} {current} ({})",
                crate::structure::expression_text(left),
                crate::structure::expression_text(second),
                crate::structure::expression_text(third),
                crate::structure::expression_text(left),
                crate::structure::expression_text(right),
            )));
        }
        Ok(())
    }
}
