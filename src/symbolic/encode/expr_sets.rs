use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_sets(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Builtin(Builtin::SetEmpty, _) => Term {
                text: self.cached_default(&ty)?,
                ty,
            },
            ExprKind::Builtin(Builtin::SetOf, values) => {
                let items = values
                    .iter()
                    .map(|value| {
                        Ok(DomainItem {
                            value: self.expr(*value, depth, environment, active)?,
                            condition: "true".into(),
                        })
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                Term {
                    text: set_term(&ty, &items)?,
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::SetInsert, arguments)
            | ExprKind::Builtin(Builtin::SetRemove, arguments) => {
                let set = self.expr(arguments[0], depth, environment, active)?;
                let value = self.expr(arguments[1], depth, environment, active)?;
                let present = matches!(&expression.kind, ExprKind::Builtin(Builtin::SetInsert, _));
                Term {
                    text: format!("(store {} {} {present})", set.text, value.text),
                    ty,
                }
            }
            ExprKind::Builtin(
                builtin @ (Builtin::SetUnion | Builtin::SetIntersect | Builtin::SetDifference),
                arguments,
            ) => {
                let left = self.expr(arguments[0], depth, environment, active)?;
                let right = self.expr(arguments[1], depth, environment, active)?;
                let text = match builtin {
                    Builtin::SetUnion => format!("((_ map or) {} {})", left.text, right.text),
                    Builtin::SetIntersect => {
                        format!("((_ map and) {} {})", left.text, right.text)
                    }
                    Builtin::SetDifference => {
                        format!("((_ map and) {} ((_ map not) {}))", left.text, right.text)
                    }
                    _ => unreachable!(),
                };
                Term { text, ty }
            }
            ExprKind::Builtin(Builtin::SetContains, arguments) => {
                let item = self.expr(arguments[1], depth, environment, active)?;
                if let ExprKind::Builtin(Builtin::ListPermutations, inputs) =
                    &self.model.expression(arguments[0]).kind
                    && smt_value_type(&self.model.expression(arguments[0]).ty)
                {
                    return self.permutations(
                        arguments[0],
                        inputs[0],
                        depth,
                        environment,
                        active,
                        Some(&item),
                    );
                }
                let set = self.expr(arguments[0], depth, environment, active)?;
                Term {
                    text: format!("(select {} {})", set.text, item.text),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::SetIsEmpty, arguments) => {
                let set = self.expr(arguments[0], depth, environment, active)?;
                Term {
                    text: format!("(= {} {})", set.text, self.cached_default(&set.ty)?),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ChoiceGuard, arguments) => {
                if self.model.constant_domain(arguments[0]) {
                    let items = self.old_domain(arguments[0], depth, environment, active)?;
                    if items.is_empty() {
                        self.errors.push(ErrorSite {
                            condition: active.into(),
                            span: expression.origin.clone(),
                            message: "choose has no candidates (empty choice)".into(),
                        });
                    }
                }
                Term {
                    text: "true".into(),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::SetIsSubset, arguments) => {
                let left = self.expr(arguments[0], depth, environment, active)?;
                let right = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::Set(element) = &left.ty else {
                    unreachable!("typed subset")
                };
                let binder = format!("subset_{}", self.binder_key(id));
                Term {
                    text: format!(
                        "(forall (({binder} {})) (=> (select {} {binder}) (select {} {binder})))",
                        values::cached_sort(&self.sort_cache, element)?,
                        left.text,
                        right.text
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::SetPick, arguments) => {
                self.pick_term(id, arguments[0], depth, environment, active, ty)?
            }
            ExprKind::Builtin(Builtin::SetSize, arguments) => {
                if let ExprKind::Builtin(Builtin::MapKeys, map_arguments) =
                    &self.model.expression(arguments[0]).kind
                {
                    let map = self.expr(map_arguments[0], depth, environment, active)?;
                    let ValueType::Map(key, value) = &map.ty else {
                        unreachable!("typed map keys")
                    };
                    return Ok(Term {
                        text: format!("({} {})", map_size_selector(key, value), map.text),
                        ty,
                    });
                }
                let set = self.expr(arguments[0], depth, environment, active)?;
                let items = match self.domain(arguments[0], depth, environment, active) {
                    Ok(items) => items,
                    Err(_) => {
                        let ValueType::Set(element) = &set.ty else {
                            unreachable!("typed set size")
                        };
                        self.finite_terms(element, &core::Refinement::None)?
                            .filter(|items| items.len() <= MAX_FINITE_DOMAIN)
                            .ok_or_else(|| located(
                                &expression.origin,
                                "not supported on --engine symbolic yet: set.size requires a small finite element domain or an enumerable set expression",
                            ))?
                        .into_iter()
                        .map(|value| DomainItem {
                            condition: format!("(select {} {})", set.text, value.text),
                            value,
                        })
                        .collect()
                    }
                };
                let ValueType::Set(element) = &set.ty else {
                    unreachable!("typed set size")
                };
                let set_name = format!("size_set_{}_{depth}", self.binder_key(id));
                let items = items
                    .into_iter()
                    .map(|item| {
                        let condition = format!("(select {set_name} {})", item.value.text);
                        (item.value.text, condition)
                    })
                    .collect::<Vec<_>>();
                let first = self.first_items(
                    &format!("size_{}_{depth}", self.binder_key(id)),
                    element,
                    &items,
                )?;
                Term {
                    text: format!(
                        "(let (({set_name} {})) {})",
                        set.text,
                        first.wrap(&first.count())
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::SetSubsets, arguments) => {
                let subsets = self.subsets_domain(id, arguments[0], depth, environment, active)?;
                Term {
                    text: set_term(&ty, &subsets)?,
                    ty,
                }
            }
            ExprKind::SetFilter { binders, predicate } if binders.len() == 1 => {
                let (binder, domain) = binders[0];
                let domain = self.expr(domain, depth, environment, active)?;
                let ValueType::Set(element) = &domain.ty else {
                    unreachable!("typed set filter domain")
                };
                let mut items = Vec::new();
                if self
                    .filter_domain(
                        binders,
                        0,
                        *predicate,
                        &ty,
                        depth,
                        environment,
                        active,
                        "true",
                        &mut Vec::new(),
                        &mut items,
                        Some(self.candidate_limit()),
                    )
                    .is_ok()
                {
                    return Ok(Term {
                        text: set_term(&ty, &items)?,
                        ty,
                    });
                }
                let name = format!("filter_{}_{}", self.binder_key(id), depth);
                let bound = Term {
                    text: name.clone(),
                    ty: (**element).clone(),
                };
                let membership = format!("(select {} {name})", domain.text);
                let predicate_active = and(&[active.into(), membership.clone()]);
                let error_start = self.errors.len();
                let observation_start = self.observations.len();
                let predicate = self.with_symbolic_binder(
                    environment,
                    &[(binder, bound)],
                    |encoder, environment| {
                        encoder.expr_scoped(*predicate, depth, environment, &predicate_active)
                    },
                )?;
                for error in &mut self.errors[error_start..] {
                    error.condition = format!(
                        "(exists (({name} {})) (and {membership} {}))",
                        values::cached_sort(&self.sort_cache, element)?,
                        error.condition
                    );
                }
                self.observations.truncate(observation_start);
                Term {
                    text: format!(
                        "(lambda (({name} {})) (and {membership} {}))",
                        values::cached_sort(&self.sort_cache, element)?,
                        predicate.text
                    ),
                    ty,
                }
            }
            ExprKind::SetFilter { .. } | ExprKind::SetMap { .. } => {
                let items = self.domain(id, depth, environment, active)?;
                Term {
                    text: set_term(&ty, &items)?,
                    ty,
                }
            }
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }
}
