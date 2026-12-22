use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn ordered_set_to_list(
        &mut self,
        id: ExprId,
        argument: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let set = self.expr(argument, depth, environment, active)?;
        let ValueType::Set(element) = &set.ty else {
            unreachable!("typed set.to_list")
        };
        let mut domain = self.old_domain(argument, depth, environment, active)?;
        let mut seen = BTreeSet::new();
        domain.retain(|item| seen.insert(item.value.text.clone()));
        let set_name = format!("ordered_set_{}_{}", self.binder_key(id), depth);
        let raw_items = domain
            .iter()
            .map(|item| {
                let membership = format!("(select {} {})", set.text, item.value.text);
                (item.value.text.clone(), membership)
            })
            .collect::<Vec<_>>();
        let raw = self.first_items(
            &format!("ordered_raw_{}_{depth}", self.binder_key(id)),
            element,
            &raw_items,
        )?;
        let raw_size = raw.wrap(&format!("(> {} {})", raw.count(), self.list_bound));
        let items = domain
            .iter()
            .map(|item| {
                let membership = format!("(select {set_name} {})", item.value.text);
                (item.value.text.clone(), membership)
            })
            .collect::<Vec<_>>();
        let present = self.first_items(
            &format!("ordered_first_{}_{depth}", self.binder_key(id)),
            element,
            &items,
        )?;
        self.errors.push(ErrorSite {
            condition: and(&[active.into(), raw_size]),
            span: expression.origin.clone(),
            message: format!(
                "list exceeds the computed symbolic capacity of {}",
                self.list_bound
            ),
        });

        let list_type = ValueType::List(element.clone());
        let fallback = self.cached_default(element)?;
        let mut output = self.cached_default(&list_type)?;
        for (position, item) in domain.iter().enumerate() {
            let list_name = format!(
                "ordered_list_{}_{}_{}",
                self.binder_key(id),
                depth,
                position
            );
            let item_name = format!(
                "ordered_item_{}_{}_{}",
                self.binder_key(id),
                depth,
                position
            );
            let present_name = format!(
                "ordered_present_{}_{}_{}",
                self.binder_key(id),
                depth,
                position
            );
            let values = format!("({} {list_name})", list_values_selector(element));
            let length = format!("({} {list_name})", list_length_selector(element));
            let rank_terms = (0..self.list_bound)
                .map(|index| {
                    Ok(format!(
                        "(ite (and (< {index} {length}) {}) 1 0)",
                        ordered_less(
                            element,
                            &format!("(select {values} {index})"),
                            &item_name,
                            self.model,
                            self.list_bound,
                        )?
                    ))
                })
                .collect::<Result<Vec<_>, String>>()?;
            let rank = if rank_terms.is_empty() {
                "0".into()
            } else {
                format!("(+ {})", rank_terms.join(" "))
            };
            let rank_name = format!(
                "ordered_rank_{}_{}_{}",
                self.binder_key(id),
                depth,
                position
            );
            let array = bounded_array(element, &fallback, self.list_bound, |index| {
                format!(
                    "(ite (not {present_name}) (select {values} {index}) (ite (< {index} {rank_name}) (select {values} {index}) (ite (= {index} {rank_name}) {item_name} (ite (< {index} (+ {length} 1)) (select {values} (- {index} 1)) {fallback}))))"
                )
            })?;
            output = format!(
                "(let (({list_name} {output}) ({item_name} {}) ({present_name} {})) (let (({rank_name} {rank})) ({} {array} (+ {length} (ite {present_name} 1 0)))))",
                item.value.text,
                present.conditions[position],
                list_constructor(element),
            );
        }
        Ok(Term {
            text: format!(
                "(let (({set_name} {})) {})",
                set.text,
                present.wrap(&output)
            ),
            ty: expression.ty.clone(),
        })
    }

    pub(super) fn ordered_extreme(
        &mut self,
        id: ExprId,
        builtin: Builtin,
        argument: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let collection = self.expr(argument, depth, environment, active)?;
        let (element, items, empty_condition, message) = match &collection.ty {
            ValueType::Set(element) => {
                let mut domain = self.old_domain(argument, depth, environment, active)?;
                let mut seen = BTreeSet::new();
                domain.retain(|item| seen.insert(item.value.text.clone()));
                let items = domain
                    .into_iter()
                    .map(|item| DomainItem {
                        condition: format!("(select {} {})", collection.text, item.value.text),
                        value: item.value,
                    })
                    .collect::<Vec<_>>();
                let present = or(&items
                    .iter()
                    .map(|item| item.condition.clone())
                    .collect::<Vec<_>>());
                let message = if builtin == Builtin::SetMax {
                    "set.max requires a non-empty set"
                } else {
                    "set.min requires a non-empty set"
                };
                (
                    (**element).clone(),
                    items,
                    format!("(not {present})"),
                    message,
                )
            }
            ValueType::List(element) => {
                let values = format!("({} {})", list_values_selector(element), collection.text);
                let length = format!("({} {})", list_length_selector(element), collection.text);
                let items = (0..self.list_bound)
                    .map(|index| DomainItem {
                        condition: format!("(< {index} {length})"),
                        value: Term {
                            text: format!("(select {values} {index})"),
                            ty: (**element).clone(),
                        },
                    })
                    .collect::<Vec<_>>();
                let message = if builtin == Builtin::ListMax {
                    "list.max requires a non-empty list"
                } else {
                    "list.min requires a non-empty list"
                };
                (
                    (**element).clone(),
                    items,
                    format!("(= {length} 0)"),
                    message,
                )
            }
            _ => unreachable!("typed ordered collection"),
        };
        self.errors.push(ErrorSite {
            condition: and(&[active.into(), empty_condition]),
            span: expression.origin.clone(),
            message: message.into(),
        });
        let mut selected = self.cached_default(&element)?;
        let mut seen = "false".to_string();
        let mut bindings = Vec::new();
        for (position, item) in items.iter().enumerate() {
            let selected_name = format!(
                "extreme_value_{}_{}_{}",
                self.binder_key(id),
                depth,
                position
            );
            let seen_name = format!(
                "extreme_seen_{}_{}_{}",
                self.binder_key(id),
                depth,
                position
            );
            let present_name = format!(
                "extreme_present_{}_{}_{}",
                self.binder_key(id),
                depth,
                position
            );
            let item_name = format!(
                "extreme_item_{}_{}_{}",
                self.binder_key(id),
                depth,
                position
            );
            let replace = if matches!(builtin, Builtin::SetMax | Builtin::ListMax) {
                ordered_less(
                    &element,
                    &selected_name,
                    &item_name,
                    self.model,
                    self.list_bound,
                )?
            } else {
                ordered_less(
                    &element,
                    &item_name,
                    &selected_name,
                    self.model,
                    self.list_bound,
                )?
            };
            bindings.push((selected_name.clone(), selected));
            bindings.push((seen_name.clone(), seen));
            bindings.push((present_name.clone(), item.condition.clone()));
            bindings.push((item_name.clone(), item.value.text.clone()));
            selected = format!(
                "(ite {present_name} (ite {seen_name} (ite {replace} {item_name} {selected_name}) {item_name}) {selected_name})"
            );
            seen = format!("(or {seen_name} {present_name})");
        }
        Ok(Term {
            text: let_chain(&bindings, &selected),
            ty: expression.ty.clone(),
        })
    }
}
