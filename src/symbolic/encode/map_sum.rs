use super::*;

impl Encoder<'_> {
    pub(super) fn expr_map_sum(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let ExprKind::Builtin(Builtin::MapSumOn, arguments) = &expression.kind else {
            unreachable!("map sum dispatch")
        };
        let map = self.expr(arguments[0], depth, environment, active)?;
        let keys = self.expr(arguments[1], depth, environment, active)?;
        let items = self
            .sum_key_candidates(arguments[1], depth, environment, active)
            .map_err(|reason| {
                located(
                    &expression.origin,
                    &format!("map.sum_on on Z3 requires a sound finite bound on keys: {reason}"),
                )
            })?;
        if items.len() > MAX_FOLD_DOMAIN {
            return self.unsupported(id, "map.sum_on key bound exceeds 10001 elements");
        }
        let ValueType::Map(key, value) = &map.ty else {
            unreachable!("typed map sum")
        };
        let domain = format!("({} {})", map_domain_selector(key, value), map.text);
        let values = format!("({} {})", map_values_selector(key, value), map.text);
        let mut bindings = vec![("sum_seen_0".into(), set_term(&keys.ty, &[])?)];
        let mut terms = Vec::new();
        let mut seen = BTreeSet::new();
        for item in items
            .into_iter()
            .filter(|item| seen.insert(item.value.text.clone()))
        {
            let index = terms.len();
            let key = item.value.text;
            let member = format!("(select {} {key})", keys.text);
            self.errors.push(ErrorSite {
                condition: and(&[
                    active.into(),
                    member.clone(),
                    format!("(not (select {domain} {key}))"),
                ]),
                span: expression.origin.clone(),
                message: "map lookup key is absent".into(),
            });
            terms.push(format!(
                "(ite (and {member} (not (select sum_seen_{index} {key}))) (select {values} {key}) 0)"
            ));
            bindings.push((
                format!("sum_seen_{}", index + 1),
                format!("(store sum_seen_{index} {key} true)"),
            ));
        }
        let sum = if terms.is_empty() {
            "0".into()
        } else {
            format!("(+ {})", terms.join(" "))
        };
        self.finish_expression(
            expression,
            Term {
                text: let_chain(&bindings, &sum),
                ty: ValueType::Int,
            },
            active,
        )
    }

    fn sum_key_candidates(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<DomainItem>, String> {
        let expression = self.model.expression(id);
        match &expression.kind {
            ExprKind::Name(symbol) | ExprKind::Prime(symbol) => {
                if let Some(DefinitionKind::Value(value)) = self.definitions[symbol.0] {
                    return self.sum_key_candidates(*value, depth, environment, active);
                }
                if let Some(core::Refinement::Set(refinement)) = self.model.refinements.get(symbol)
                    && let ValueType::Set(element) = &expression.ty
                    && let Some(values) = self.sum_refined_keys(element, refinement)?
                {
                    return Ok(values
                        .into_iter()
                        .map(|value| DomainItem {
                            value,
                            condition: "true".into(),
                        })
                        .collect());
                }
            }
            ExprKind::After(value) => {
                return self.sum_key_candidates(*value, depth + 1, environment, active);
            }
            ExprKind::Builtin(Builtin::MapKeys, arguments) => {
                return self.sum_map_keys(arguments[0], depth, environment, active);
            }
            ExprKind::Builtin(Builtin::SetUnion, arguments) => {
                let mut items =
                    self.sum_key_candidates(arguments[0], depth, environment, active)?;
                items.extend(self.sum_key_candidates(arguments[1], depth, environment, active)?);
                return Ok(items);
            }
            ExprKind::Builtin(
                Builtin::SetIntersect | Builtin::SetDifference | Builtin::SetRemove,
                arguments,
            ) => {
                return self.sum_key_candidates(arguments[0], depth, environment, active);
            }
            ExprKind::Builtin(Builtin::SetInsert, arguments) => {
                let mut items =
                    self.sum_key_candidates(arguments[0], depth, environment, active)?;
                items.push(DomainItem {
                    value: self.expr(arguments[1], depth, environment, active)?,
                    condition: "true".into(),
                });
                return Ok(items);
            }
            _ => {}
        }
        let range = match &expression.kind {
            ExprKind::Binary(Binary::Range, low, high) => Some((*low, *high)),
            ExprKind::Builtin(Builtin::Range, arguments) => Some((arguments[0], arguments[1])),
            _ => None,
        };
        if let Some((low, high)) = range
            && let Some(values) = self.sum_integer_keys(low, high)?
        {
            return Ok(values
                .into_iter()
                .map(|value| DomainItem {
                    value,
                    condition: "true".into(),
                })
                .collect());
        }
        self.fold_set_items(id, depth, environment, active)
    }

    fn sum_map_keys(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<DomainItem>, String> {
        match &self.model.expression(id).kind {
            ExprKind::Name(symbol) | ExprKind::Prime(symbol) => {
                if let Some(DefinitionKind::Value(value)) = self.definitions[symbol.0] {
                    return self.sum_map_keys(*value, depth, environment, active);
                }
                if let Some((_, domain)) = self
                    .model
                    .fixed_domains
                    .iter()
                    .find(|(state, _)| state == symbol)
                {
                    return self.sum_key_candidates(*domain, depth, environment, active);
                }
                if let Some(core::Refinement::Map(refinement, _)) =
                    self.model.refinements.get(symbol)
                    && let ValueType::Map(key, _) = &self.model.expression(id).ty
                    && let Some(values) = self.sum_refined_keys(key, refinement)?
                {
                    return Ok(values
                        .into_iter()
                        .map(|value| DomainItem {
                            value,
                            condition: "true".into(),
                        })
                        .collect());
                }
            }
            ExprKind::After(value) => {
                return self.sum_map_keys(*value, depth + 1, environment, active);
            }
            ExprKind::MapLiteral(entries) => {
                return entries
                    .iter()
                    .map(|(key, _)| {
                        Ok(DomainItem {
                            value: self.expr(*key, depth, environment, active)?,
                            condition: "true".into(),
                        })
                    })
                    .collect();
            }
            ExprKind::Map { binders, .. } if binders.len() == 1 => {
                return self.sum_key_candidates(binders[0].1, depth, environment, active);
            }
            _ => {}
        }
        self.fold_map_items(id, depth, environment, active)
    }

    fn sum_refined_keys(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
    ) -> Result<Option<Vec<Term>>, String> {
        if let (ValueType::Int, core::Refinement::Range { low, high, .. }) = (ty, refinement)
            && let Some(values) = self.sum_integer_keys(*low, *high)?
        {
            return Ok(Some(values));
        }
        self.finite_terms(ty, refinement)
    }

    fn sum_integer_keys(&self, low: ExprId, high: ExprId) -> Result<Option<Vec<Term>>, String> {
        use crate::backend::list_bounds::integer_interval;
        let (Some((low, _)), Some((_, high))) = (
            integer_interval(self.model, low, &self.list_state_bounds),
            integer_interval(self.model, high, &self.list_state_bounds),
        ) else {
            return Ok(None);
        };
        if high.saturating_sub(low) >= MAX_FOLD_DOMAIN as i128 {
            return Err("integer key range exceeds 10001 elements".into());
        }
        Ok(Some(
            (low..=high)
                .map(|value| Term {
                    text: decimal_to_smt(&value.to_string()),
                    ty: ValueType::Int,
                })
                .collect(),
        ))
    }
}
