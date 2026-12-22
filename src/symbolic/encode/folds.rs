use super::distinct::FirstItems;
use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn apply_fold_function(
        &mut self,
        function: ExprId,
        arguments: Vec<Term>,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Term, String> {
        let (parameters, body) = match self.model.expression(function).kind.clone() {
            ExprKind::Operator(symbol) => {
                let DefinitionKind::Function { parameters, body } = self.definitions[symbol.0]
                    .ok_or_else(|| {
                        located(
                            &self.model.expression(function).origin,
                            "fold callback has no definition",
                        )
                    })?
                else {
                    return self.unsupported(function, "non-function fold callback");
                };
                (parameters.clone(), *body)
            }
            ExprKind::Lambda { parameters, body } => (parameters, body),
            _ => return self.unsupported(function, "unspecialized fold callback"),
        };
        let saved = parameters
            .iter()
            .map(|parameter| environment[parameter.0].clone())
            .collect::<Vec<_>>();
        for (parameter, argument) in parameters.iter().zip(arguments) {
            environment[parameter.0] = Some(argument);
        }
        let operator = match self.model.expression(function).kind {
            ExprKind::Operator(symbol) => Some(symbol),
            _ => None,
        };
        let result = (|| {
            if let Some(symbol) = operator {
                let sites = vec![function; parameters.len()];
                self.function_argument_ranges(&parameters, &sites, depth, environment, active)?;
                self.ordinary_function_requires(symbol, function, depth, environment, active)?;
            }
            self.lambda_ranges(function, None, depth, environment, active)?;
            let result = self.expr_scoped(body, depth, environment, active)?;
            if let Some(symbol) = operator {
                self.function_result_range(symbol, body, &result, depth, environment, active)?;
            }
            self.lambda_ranges(function, Some(&result), depth, environment, active)?;
            Ok::<_, String>(result)
        })();
        for (parameter, value) in parameters.iter().zip(saved) {
            environment[parameter.0] = value;
        }
        result
    }

    pub(super) fn fold_set_items(
        &mut self,
        set: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<DomainItem>, String> {
        Ok(self.fold_set_cover(set, depth, environment, active)?.0)
    }

    fn fold_set_cover(
        &mut self,
        set: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(Vec<DomainItem>, bool), String> {
        let expression = self.model.expression(set);
        if let ExprKind::Name(symbol) = &expression.kind
            && let Some(DefinitionKind::Value(value)) = self.definitions[symbol.0]
        {
            return self.fold_set_cover(*value, depth, environment, active);
        }
        if let ExprKind::Builtin(Builtin::SetOf, values) = &expression.kind {
            let mut constants = values
                .iter()
                .map(|value| {
                    self.constant(*value, &mut HashMap::new())
                        .map(|constant| (constant, *value))
                })
                .collect::<Result<Vec<_>, _>>();
            if let Ok(constants) = &mut constants {
                constant_order::sort(constants, |(value, _)| value, self.model, self.pick_ranks());
                constants.dedup_by(|(left, _), (right, _)| left == right);
                let items = constants
                    .iter()
                    .map(|(_, value)| {
                        Ok(DomainItem {
                            value: self.expr(*value, depth, environment, active)?,
                            condition: "true".into(),
                        })
                    })
                    .collect::<Result<_, String>>()?;
                return Ok((items, true));
            }
        }
        if let ExprKind::Builtin(
            Builtin::SetUnion | Builtin::SetIntersect | Builtin::SetDifference,
            arguments,
        ) = &expression.kind
        {
            let mut candidates = Vec::new();
            for argument in arguments {
                candidates.extend(
                    self.fold_set_items(*argument, depth, environment, active)?
                        .into_iter()
                        .map(|item| item.value),
                );
            }
            candidates.sort_by(|left, right| left.text.cmp(&right.text));
            candidates.dedup_by(|left, right| left.text == right.text);
            let set = self.expr(set, depth, environment, active)?;
            let items = candidates
                .into_iter()
                .map(|value| DomainItem {
                    condition: format!("(select {} {})", set.text, value.text),
                    value,
                })
                .collect();
            return Ok((items, false));
        }
        let ValueType::Set(element) = &expression.ty else {
            unreachable!("typed set fold")
        };
        if let Some(candidates) = self.finite_terms(element, &core::Refinement::None)?
            && candidates.len() <= MAX_FOLD_DOMAIN
        {
            let set = self.expr(set, depth, environment, active)?;
            let items = candidates
                .into_iter()
                .map(|value| DomainItem {
                    condition: format!("(select {} {})", set.text, value.text),
                    value,
                })
                .collect();
            return Ok((items, true));
        }
        Ok((self.old_domain(set, depth, environment, active)?, false))
    }

    fn fold_first_items(
        &self,
        id: ExprId,
        depth: usize,
        (mut items, distinct): (Vec<DomainItem>, bool),
    ) -> Result<(Vec<DomainItem>, Option<FirstItems>), String> {
        let Some(element) = items.first().map(|item| item.value.ty.clone()) else {
            return Ok((items, None));
        };
        if distinct {
            return Ok((items, None));
        }
        let pairs = items
            .iter()
            .map(|item| (item.value.text.clone(), item.condition.clone()))
            .collect::<Vec<_>>();
        let first = self.first_items(
            &format!("fold_{}_{depth}", self.binder_key(id)),
            &element,
            &pairs,
        )?;
        for (item, condition) in items.iter_mut().zip(&first.conditions) {
            item.condition = condition.clone();
        }
        items.retain(|item| item.condition != "false");
        Ok((items, Some(first)))
    }

    pub(super) fn fold_map_items(
        &mut self,
        map: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<DomainItem>, String> {
        if let ExprKind::MapLiteral(entries) = &self.model.expression(map).kind {
            let mut constants = entries
                .iter()
                .map(|(key, _)| {
                    self.constant(*key, &mut HashMap::new())
                        .map(|constant| (constant, *key))
                })
                .collect::<Result<Vec<_>, _>>();
            if let Ok(constants) = &mut constants {
                constant_order::sort(constants, |(value, _)| value, self.model, self.pick_ranks());
                constants.dedup_by(|(left, _), (right, _)| left == right);
                return constants
                    .iter()
                    .map(|(_, key)| {
                        Ok(DomainItem {
                            value: self.expr(*key, depth, environment, active)?,
                            condition: "true".into(),
                        })
                    })
                    .collect();
            }
        }
        let map_term = self.expr(map, depth, environment, active)?;
        let ValueType::Map(key, value) = &map_term.ty else {
            unreachable!("typed map fold")
        };
        let candidates = self
            .finite_terms(key, &core::Refinement::None)?
            .ok_or_else(|| {
                located(
                    &self.model.expression(map).origin,
                    "not supported on --engine symbolic yet: a map fold whose key type is not finite",
                )
            })?;
        if candidates.len() > MAX_FINITE_DOMAIN {
            return Err(located(
                &self.model.expression(map).origin,
                "not supported on --engine symbolic yet: a map fold whose key type is not finite",
            ));
        }
        let domain = format!("({} {})", map_domain_selector(key, value), map_term.text);
        Ok(candidates
            .into_iter()
            .map(|value| DomainItem {
                condition: format!("(select {domain} {})", value.text),
                value,
            })
            .collect())
    }

    pub(super) fn fold_list_items(
        &mut self,
        list: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<DomainItem>, String> {
        let list = self.expr(list, depth, environment, active)?;
        let ValueType::List(element) = &list.ty else {
            unreachable!("typed list fold")
        };
        let values = format!("({} {})", list_values_selector(element), list.text);
        let length = format!("({} {})", list_length_selector(element), list.text);
        Ok((0..self.list_bound)
            .map(|index| DomainItem {
                condition: format!("(< {index} {length})"),
                value: Term {
                    text: format!("(select {values} {index})"),
                    ty: (**element).clone(),
                },
            })
            .collect())
    }

    pub(super) fn fold_builtin(
        &mut self,
        id: ExprId,
        builtin: Builtin,
        arguments: &[ExprId],
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let (items, map, callback, mut result, sum_by) = match builtin {
            Builtin::FoldSet => (
                self.fold_set_cover(arguments[0], depth, environment, active)?,
                None,
                arguments[1],
                self.expr(arguments[2], depth, environment, active)?,
                false,
            ),
            Builtin::FoldFunctionOn => (
                self.fold_set_cover(arguments[1], depth, environment, active)?,
                Some(self.expr(arguments[0], depth, environment, active)?),
                arguments[2],
                self.expr(arguments[3], depth, environment, active)?,
                false,
            ),
            Builtin::FoldFunction => (
                (
                    self.fold_map_items(arguments[0], depth, environment, active)?,
                    true,
                ),
                Some(self.expr(arguments[0], depth, environment, active)?),
                arguments[1],
                self.expr(arguments[2], depth, environment, active)?,
                false,
            ),
            Builtin::SumBy => (
                self.fold_set_cover(arguments[0], depth, environment, active)?,
                None,
                arguments[1],
                Term {
                    text: "0".into(),
                    ty: ValueType::Int,
                },
                true,
            ),
            Builtin::FoldList => (
                (
                    self.fold_list_items(arguments[0], depth, environment, active)?,
                    true,
                ),
                None,
                arguments[1],
                self.expr(arguments[2], depth, environment, active)?,
                false,
            ),
            _ => unreachable!("non-fold builtin"),
        };
        let (items, first) = self.fold_first_items(id, depth, items)?;
        let error_start = self.errors.len();
        let observation_start = self.observations.len();
        let assertion_start = self.pending_assertions.len();
        for (index, item) in items.into_iter().enumerate() {
            let item_active = and(&[active.into(), item.condition.clone()]);
            let value = if let Some(map) = &map {
                let ValueType::Map(key, value) = &map.ty else {
                    unreachable!("typed map fold")
                };
                let membership = format!(
                    "(select ({} {}) {})",
                    map_domain_selector(key, value),
                    map.text,
                    item.value.text
                );
                self.errors.push(ErrorSite {
                    condition: and(&[item_active.clone(), format!("(not {membership})")]),
                    span: expression.origin.clone(),
                    message: "map lookup key is absent".into(),
                });
                Term {
                    text: format!(
                        "(select ({} {}) {})",
                        map_values_selector(key, value),
                        map.text,
                        item.value.text
                    ),
                    ty: (**value).clone(),
                }
            } else {
                item.value
            };
            let result_name = format!("fold_result_{}_{}_{}", self.binder_key(id), depth, index);
            let result_variable = Term {
                text: result_name.clone(),
                ty: result.ty.clone(),
            };
            let error_start = self.errors.len();
            let observation_start = self.observations.len();
            let assertion_start = self.pending_assertions.len();
            let next = if sum_by {
                let projected = self.apply_fold_function(
                    callback,
                    vec![value],
                    depth,
                    environment,
                    &item_active,
                )?;
                Term {
                    text: format!("(+ {result_name} {})", projected.text),
                    ty: ValueType::Int,
                }
            } else {
                self.apply_fold_function(
                    callback,
                    vec![result_variable, value],
                    depth,
                    environment,
                    &item_active,
                )?
            };
            for error in &mut self.errors[error_start..] {
                error.condition = format!(
                    "(let (({result_name} {})) {})",
                    result.text, error.condition
                );
            }
            for observation in &mut self.observations[observation_start..] {
                observation.condition = format!(
                    "(let (({result_name} {})) {})",
                    result.text, observation.condition
                );
                observation.term = format!(
                    "(let (({result_name} {})) {})",
                    result.text, observation.term
                );
            }
            for assertion in &mut self.pending_assertions[assertion_start..] {
                *assertion = format!("(let (({result_name} {})) {assertion})", result.text);
            }
            let result_type = result.ty;
            result = if item.condition == "true" {
                Term {
                    text: format!("(let (({result_name} {})) {})", result.text, next.text),
                    ty: result_type,
                }
            } else {
                Term {
                    text: format!(
                        "(let (({result_name} {})) (ite {} {} {result_name}))",
                        result.text, item.condition, next.text
                    ),
                    ty: result_type,
                }
            };
        }
        if let Some(first) = first {
            for error in &mut self.errors[error_start..] {
                error.condition = first.wrap(&error.condition);
            }
            for observation in &mut self.observations[observation_start..] {
                observation.condition = first.wrap(&observation.condition);
                observation.term = first.wrap(&observation.term);
            }
            for assertion in &mut self.pending_assertions[assertion_start..] {
                *assertion = first.wrap(assertion);
            }
            result.text = first.wrap(&result.text);
        }
        result.ty = expression.ty.clone();
        Ok(result)
    }
}
