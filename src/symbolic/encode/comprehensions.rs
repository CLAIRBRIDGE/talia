use super::*;

impl<'a> Encoder<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn filter_domain(
        &mut self,
        binders: &[(SymbolId, ExprId)],
        index: usize,
        predicate: ExprId,
        result_ty: &ValueType,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        condition: &str,
        values: &mut Vec<Term>,
        output: &mut Vec<DomainItem>,
        max_items: Option<usize>,
    ) -> Result<(), String> {
        let Some((binder, domain)) = binders.get(index) else {
            let item_active = and(&[active.into(), condition.into()]);
            let predicate = self.expr(predicate, depth, environment, &item_active)?;
            let value = if values.len() == 1 {
                values[0].clone()
            } else {
                let ValueType::Set(element) = result_ty else {
                    unreachable!("typed set filter")
                };
                Term {
                    text: format!(
                        "({} {})",
                        tuple_constructor(element),
                        values
                            .iter()
                            .map(|value| value.text.as_str())
                            .collect::<Vec<_>>()
                            .join(" ")
                    ),
                    ty: (**element).clone(),
                }
            };
            output.push(DomainItem {
                value,
                condition: and(&[condition.into(), predicate.text]),
            });
            return Ok(());
        };
        let domain_active = and(&[active.into(), condition.into()]);
        let items = self.domain(*domain, depth, environment, &domain_active)?;
        if max_items.is_some_and(|limit| items.len() > limit) {
            return self.unsupported(*domain, "this large filter domain");
        }
        let saved = environment[binder.0].clone();
        for item in items {
            environment[binder.0] = Some(item.value.clone());
            values.push(item.value);
            let condition = and(&[condition.into(), item.condition]);
            self.filter_domain(
                binders,
                index + 1,
                predicate,
                result_ty,
                depth,
                environment,
                active,
                &condition,
                values,
                output,
                None,
            )?;
            values.pop();
        }
        environment[binder.0] = saved;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn set_map_domain(
        &mut self,
        binders: &[(SymbolId, ExprId)],
        index: usize,
        value: ExprId,
        predicate: Option<ExprId>,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        condition: &str,
        output: &mut Vec<DomainItem>,
    ) -> Result<(), String> {
        let Some((binder, domain)) = binders.get(index) else {
            let item_active = and(&[active.into(), condition.into()]);
            let condition = if let Some(predicate) = predicate {
                let predicate = self.expr(predicate, depth, environment, &item_active)?;
                and(&[condition.into(), predicate.text])
            } else {
                condition.into()
            };
            let item_active = and(&[active.into(), condition.clone()]);
            output.push(DomainItem {
                value: self.expr(value, depth, environment, &item_active)?,
                condition,
            });
            return Ok(());
        };
        let domain_active = and(&[active.into(), condition.into()]);
        let items = self.domain(*domain, depth, environment, &domain_active)?;
        let saved = environment[binder.0].clone();
        for item in items {
            environment[binder.0] = Some(item.value);
            let condition = and(&[condition.into(), item.condition]);
            self.set_map_domain(
                binders,
                index + 1,
                value,
                predicate,
                depth,
                environment,
                active,
                &condition,
                output,
            )?;
        }
        environment[binder.0] = saved;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn map_items(
        &mut self,
        binders: &[(SymbolId, ExprId)],
        index: usize,
        value: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        condition: &str,
        keys: &mut Vec<Term>,
        output: &mut Vec<(Term, Term, String)>,
    ) -> Result<(), String> {
        let Some((binder, domain)) = binders.get(index) else {
            let key = if keys.len() == 1 {
                keys[0].clone()
            } else {
                let ty = ValueType::tuple(keys.iter().map(|key| key.ty.clone()).collect());
                Term {
                    text: format!(
                        "({} {})",
                        tuple_constructor(&ty),
                        keys.iter()
                            .map(|key| key.text.as_str())
                            .collect::<Vec<_>>()
                            .join(" ")
                    ),
                    ty,
                }
            };
            let item_active = and(&[active.into(), condition.into()]);
            output.push((
                key,
                self.expr(value, depth, environment, &item_active)?,
                condition.into(),
            ));
            return Ok(());
        };
        let domain_active = and(&[active.into(), condition.into()]);
        let items = self.domain(*domain, depth, environment, &domain_active)?;
        let saved = environment[binder.0].clone();
        for item in items {
            environment[binder.0] = Some(item.value.clone());
            keys.push(item.value);
            let condition = and(&[condition.into(), item.condition]);
            self.map_items(
                binders,
                index + 1,
                value,
                depth,
                environment,
                active,
                &condition,
                keys,
                output,
            )?;
            keys.pop();
        }
        environment[binder.0] = saved;
        Ok(())
    }
}
