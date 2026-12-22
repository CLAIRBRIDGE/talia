use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_control(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Quant {
                universal,
                binder,
                domain,
                value,
            } => {
                self.quantifier_domain = true;
                let items = self.domain(*domain, depth, environment, active);
                self.quantifier_domain = false;
                let enumerable = items
                    .as_ref()
                    .is_ok_and(|items| items.len() <= MAX_EXPANDED_BODY_COPIES);
                let within_budget = self.expand_quantifier_nest.unwrap_or_else(|| {
                    enumerable
                        && items
                            .as_ref()
                            .is_ok_and(|items| self.quantifier_fits_budget(items.len(), *value))
                });
                let expand = enumerable
                    && (within_budget
                        || items
                            .as_ref()
                            .is_ok_and(|items| items.len() <= MAX_FINITE_DOMAIN));
                if !expand {
                    let finite_error = items.as_ref().err().cloned();
                    let name = format!("quant_{}_{}", self.binder_key(id), depth);
                    let Some((element, membership)) =
                        self.symbolic_domain(*domain, &name, depth, environment, active)?
                    else {
                        return Err(finite_error.unwrap_or_else(|| {
                                located(
                                    &self.model.expression(*domain).origin,
                                    "not supported on --engine symbolic yet: this large quantified domain",
                                )
                            }));
                    };
                    let bound = Term {
                        text: name.clone(),
                        ty: element.clone(),
                    };
                    let body_active = and(&[active.into(), membership.clone()]);
                    let error_start = self.errors.len();
                    let observation_start = self.observations.len();
                    let saved_mode = self.expand_quantifier_nest.replace(within_budget);
                    let body = self.with_symbolic_binder(
                        environment,
                        &[(*binder, bound)],
                        |encoder, environment| {
                            encoder.expr_scoped(*value, depth, environment, &body_active)
                        },
                    );
                    self.expand_quantifier_nest = saved_mode;
                    let body = body?;
                    for error in &mut self.errors[error_start..] {
                        error.condition = format!(
                            "(exists (({name} {})) (and {membership} {}))",
                            values::cached_sort(&self.sort_cache, &element)?,
                            error.condition
                        );
                    }
                    self.observations.truncate(observation_start);
                    let text = if *universal {
                        format!(
                            "(forall (({name} {})) (=> {membership} {}))",
                            values::cached_sort(&self.sort_cache, &element)?,
                            body.text
                        )
                    } else {
                        format!(
                            "(exists (({name} {})) (and {membership} {}))",
                            values::cached_sort(&self.sort_cache, &element)?,
                            body.text
                        )
                    };
                    return Ok(Term { text, ty });
                }
                let items = items.expect("enumerable quantifier domain");
                let saved_mode = self.expand_quantifier_nest.replace(within_budget);
                let _profile = if saved_mode.is_none() {
                    crate::observe::span("symbolic-expand-quantifier")
                } else {
                    None
                };
                let saved = environment[binder.0].clone();
                let terms = items
                    .into_iter()
                    .map(|item| {
                        environment[binder.0] = Some(item.value);
                        if item.condition == "true" {
                            return self
                                .expr(*value, depth, environment, active)
                                .map(|term| term.text);
                        }
                        let item_active = and(&[active.into(), item.condition.clone()]);
                        let value = self.expr(*value, depth, environment, &item_active)?;
                        Ok(if *universal {
                            format!("(=> {} {})", item.condition, value.text)
                        } else {
                            and(&[item.condition, value.text])
                        })
                    })
                    .collect::<Result<Vec<_>, String>>();
                environment[binder.0] = saved;
                self.expand_quantifier_nest = saved_mode;
                let terms = terms?;
                Term {
                    text: if *universal { and(&terms) } else { or(&terms) },
                    ty,
                }
            }
            ExprKind::Case { value, arms } => {
                let value = self.expr(*value, depth, environment, active)?;
                let mut previous = Vec::new();
                let mut encoded_arms = Vec::new();
                for (pattern, body) in arms {
                    let condition = pattern_condition(pattern, &value.text);
                    let mut selection = previous
                        .iter()
                        .map(|term: &String| format!("(not {term})"))
                        .collect::<Vec<_>>();
                    if !matches!(pattern, Pattern::Otherwise) {
                        selection.push(condition.clone());
                    }
                    let selected = and(&selection);
                    let body_active = and(&[active.into(), selected]);
                    let saved = match pattern {
                        Pattern::Record {
                            owner,
                            constructor,
                            bindings,
                            ..
                        } => bindings
                            .iter()
                            .map(|(field, symbol)| {
                                let saved = environment[symbol.0].clone();
                                let ty = self.model.records[owner].constructors[constructor]
                                    .iter()
                                    .find(|(name, _)| name == field)
                                    .map(|(_, ty)| ty.clone())
                                    .expect("checked pattern field");
                                environment[symbol.0] = Some(Term {
                                    text: format!(
                                        "({} {})",
                                        record_selector(*owner, constructor, field),
                                        value.text
                                    ),
                                    ty,
                                });
                                (*symbol, saved)
                            })
                            .collect::<Vec<_>>(),
                        Pattern::Tuple { bindings } => bindings
                            .iter()
                            .map(|(path, symbol)| {
                                let saved = environment[symbol.0].clone();
                                let mut selected = value.text.clone();
                                let mut selected_ty = value.ty.clone();
                                for position in path {
                                    let ValueType::Tuple(elements) = &selected_ty else {
                                        unreachable!("checked tuple pattern path")
                                    };
                                    selected = format!(
                                        "({} {selected})",
                                        tuple_selector(&selected_ty, *position)
                                    );
                                    selected_ty = elements[*position].clone();
                                }
                                environment[symbol.0] = Some(Term {
                                    text: selected,
                                    ty: selected_ty,
                                });
                                (*symbol, saved)
                            })
                            .collect::<Vec<_>>(),
                        _ => vec![],
                    };
                    let body = self.expr(*body, depth, environment, &body_active)?;
                    for (symbol, saved) in saved {
                        environment[symbol.0] = saved;
                    }
                    encoded_arms.push((condition.clone(), body.text));
                    previous.push(condition);
                }
                let mut encoded = None;
                for (condition, body) in encoded_arms.into_iter().rev() {
                    encoded = Some(match encoded {
                        None => body,
                        Some(other) => format!("(ite {condition} {body} {other})"),
                    });
                }
                Term {
                    text: encoded.ok_or_else(|| located(&expression.origin, "empty case"))?,
                    ty,
                }
            }
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }
}
