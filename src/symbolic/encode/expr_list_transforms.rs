use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_list_transforms(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Builtin(Builtin::ListFilter, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list filter")
                };
                let values = format!("({} {})", list_values_selector(element), list.text);
                let length = format!("({} {})", list_length_selector(element), list.text);
                let fallback = self.cached_default(element)?;
                let mut output = format!(
                    "((as const (Array Int {})) {fallback})",
                    self.cached_sort(element)?
                );
                let mut output_length = "0".to_string();
                let mut bindings = Vec::new();
                for index in 0..self.list_bound {
                    let present = format!("(< {index} {length})");
                    let item = Term {
                        text: format!("(select {values} {index})"),
                        ty: (**element).clone(),
                    };
                    let predicate = self.apply_fold_function(
                        arguments[1],
                        vec![item.clone()],
                        depth,
                        environment,
                        &and(&[active.into(), present.clone()]),
                    )?;
                    let keep = and(&[present, predicate.text]);
                    let output_name =
                        format!("filter_values_{}_{}_{}", self.binder_key(id), depth, index);
                    let length_name =
                        format!("filter_length_{}_{}_{}", self.binder_key(id), depth, index);
                    let keep_name =
                        format!("filter_keep_{}_{}_{}", self.binder_key(id), depth, index);
                    bindings.push((output_name.clone(), output));
                    bindings.push((length_name.clone(), output_length));
                    bindings.push((keep_name.clone(), keep));
                    output = format!(
                        "(ite {keep_name} (store {output_name} {length_name} {}) {output_name})",
                        item.text
                    );
                    output_length = format!("(+ {length_name} (ite {keep_name} 1 0))");
                }
                Term {
                    text: let_chain(
                        &bindings,
                        &format!("({} {output} {output_length})", list_constructor(element)),
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListMap, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let ValueType::List(input) = &list.ty else {
                    unreachable!("typed list map")
                };
                let ValueType::List(output) = &ty else {
                    unreachable!("typed list map result")
                };
                let values = format!("({} {})", list_values_selector(input), list.text);
                let length = format!("({} {})", list_length_selector(input), list.text);
                let mut mapped = Vec::with_capacity(self.list_bound);
                for index in 0..self.list_bound {
                    let present = format!("(< {index} {length})");
                    let item = Term {
                        text: format!("(select {values} {index})"),
                        ty: (**input).clone(),
                    };
                    mapped.push(self.apply_fold_function(
                        arguments[1],
                        vec![item],
                        depth,
                        environment,
                        &and(&[active.into(), present]),
                    )?);
                }
                let fallback = self.cached_default(output)?;
                let array = bounded_array(output, &fallback, self.list_bound, |index| {
                    format!(
                        "(ite (< {index} {length}) {} {fallback})",
                        mapped[index].text
                    )
                })?;
                Term {
                    text: format!("({} {array} {length})", list_constructor(output)),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListRemoveAt, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let index = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list remove_at")
                };
                let list_name = format!("remove_at_list_{}_{}", self.binder_key(id), depth);
                let index_name = format!("remove_at_index_{}_{}", self.binder_key(id), depth);
                let length = format!("({} {list_name})", list_length_selector(element));
                self.errors.push(ErrorSite {
                    condition: and(&[
                        active.into(),
                        format!(
                            "(or (< {} 0) (>= {} ({} {})))",
                            index.text,
                            index.text,
                            list_length_selector(element),
                            list.text
                        ),
                    ]),
                    span: expression.origin.clone(),
                    message: "list.remove_at index is out of range".into(),
                });
                let old = format!("({} {list_name})", list_values_selector(element));
                let fallback = self.cached_default(element)?;
                let array = bounded_array(element, &fallback, self.list_bound, |position| {
                    format!(
                        "(ite (< {position} (- {length} 1)) (select {old} (ite (< {position} {index_name}) {position} (+ {position} 1))) {fallback})"
                    )
                })?;
                Term {
                    text: format!(
                        "(let (({list_name} {}) ({index_name} {})) ({} {array} (- {length} 1)))",
                        list.text,
                        index.text,
                        list_constructor(element),
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListRemoveAll, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let wanted = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list remove_all")
                };
                let list_name = format!("remove_all_list_{}_{}", self.binder_key(id), depth);
                let wanted_name = format!("remove_all_wanted_{}_{}", self.binder_key(id), depth);
                let values = format!("({} {list_name})", list_values_selector(element));
                let length = format!("({} {list_name})", list_length_selector(element));
                let fallback = self.cached_default(element)?;
                let mut output = format!(
                    "((as const (Array Int {})) {fallback})",
                    self.cached_sort(element)?
                );
                let mut output_length = "0".to_string();
                let mut bindings = Vec::new();
                for index in 0..self.list_bound {
                    let item = format!("(select {values} {index})");
                    let keep = format!("(and (< {index} {length}) (not (= {item} {wanted_name})))");
                    let output_name = format!(
                        "remove_all_values_{}_{}_{}",
                        self.binder_key(id),
                        depth,
                        index
                    );
                    let length_name = format!(
                        "remove_all_length_{}_{}_{}",
                        self.binder_key(id),
                        depth,
                        index
                    );
                    let keep_name = format!(
                        "remove_all_keep_{}_{}_{}",
                        self.binder_key(id),
                        depth,
                        index
                    );
                    bindings.push((output_name.clone(), output));
                    bindings.push((length_name.clone(), output_length));
                    bindings.push((keep_name.clone(), keep));
                    output = format!(
                        "(ite {keep_name} (store {output_name} {length_name} {item}) {output_name})"
                    );
                    output_length = format!("(+ {length_name} (ite {keep_name} 1 0))");
                }
                Term {
                    text: format!(
                        "(let (({list_name} {}) ({wanted_name} {})) {})",
                        list.text,
                        wanted.text,
                        let_chain(
                            &bindings,
                            &format!("({} {output} {output_length})", list_constructor(element))
                        ),
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListToSet, arguments) => {
                let mut list = self.expr(arguments[0], depth, environment, active)?;
                let list_name = format!("to_set_list_{}_{}", self.binder_key(id), depth);
                let list_text = std::mem::replace(&mut list.text, list_name.clone());
                Term {
                    text: format!(
                        "(let (({list_name} {list_text})) {})",
                        set_term(&ty, &self.list_to_set_items(&list))?
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListIndexOf, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let wanted = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list index_of")
                };
                let list_name = format!("index_of_list_{}_{}", self.binder_key(id), depth);
                let wanted_name = format!("index_of_wanted_{}_{}", self.binder_key(id), depth);
                let values = format!("({} {list_name})", list_values_selector(element));
                let length = format!("({} {list_name})", list_length_selector(element));
                let mut found = "-1".to_string();
                for index in (0..self.list_bound).rev() {
                    found = format!(
                        "(ite (and (< {index} {length}) (= (select {values} {index}) {wanted_name})) {index} {found})"
                    );
                }
                let raw_values = format!("({} {})", list_values_selector(element), list.text);
                let raw_length = format!("({} {})", list_length_selector(element), list.text);
                let mut error_found = "-1".to_string();
                for index in (0..self.list_bound).rev() {
                    error_found = format!(
                        "(ite (and (< {index} {raw_length}) (= (select {raw_values} {index}) {})) {index} {error_found})",
                        wanted.text
                    );
                }
                self.errors.push(ErrorSite {
                    condition: and(&[active.into(), format!("(= {error_found} -1)")]),
                    span: expression.origin.clone(),
                    message: "list.index_of element is absent".into(),
                });
                Term {
                    text: format!(
                        "(let (({list_name} {}) ({wanted_name} {})) {found})",
                        list.text, wanted.text
                    ),
                    ty,
                }
            }
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }

    pub(super) fn list_to_set_items(&self, list: &Term) -> Vec<DomainItem> {
        let ValueType::List(element) = &list.ty else {
            unreachable!("typed list to_set")
        };
        let values = format!("({} {})", list_values_selector(element), list.text);
        let length = format!("({} {})", list_length_selector(element), list.text);
        (0..self.list_bound)
            .map(|index| DomainItem {
                value: Term {
                    text: format!("(select {values} {index})"),
                    ty: (**element).clone(),
                },
                condition: format!("(< {index} {length})"),
            })
            .collect()
    }
}
