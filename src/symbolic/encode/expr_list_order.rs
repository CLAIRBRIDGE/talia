use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_list_order(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Builtin(Builtin::ListBounded, arguments) => {
                let capacity = self
                    .constant_int(arguments[1], environment)
                    .ok()
                    .map(|bound| bound.max(0) as usize)
                    .unwrap_or(self.list_bound)
                    .min(self.list_bound);
                let (elements, bound, element, candidates) = self.bounded_list_inputs(
                    id,
                    arguments[0],
                    arguments[1],
                    depth,
                    environment,
                    active,
                )?;
                let elements_name = format!("bounded_elements_{}_{}", self.binder_key(id), depth);
                let bound_name = format!("bounded_length_{}_{}", self.binder_key(id), depth);
                let items = bounded_sequence_items(
                    &element,
                    &candidates,
                    &elements_name,
                    &bound_name,
                    self.model,
                    capacity,
                )
                .map_err(|error| located(&expression.origin, &error))?;
                let base = format!(
                    "((as const (Array {} Bool)) false)",
                    self.cached_sort(&ValueType::List(element.clone()))?
                );
                let key = self.binder_key(id);
                let mut output = String::new();
                for position in (0..items.len()).rev() {
                    output.push_str(&format!("(let ((bounded_output_{key}_{depth}_{position} "));
                }
                output.push_str(&base);
                for (position, item) in items.iter().enumerate() {
                    let output_name = format!("bounded_output_{key}_{depth}_{position}");
                    let condition_name = format!("bounded_condition_{key}_{depth}_{position}");
                    output.push_str(&format!(
                        ") ({condition_name} {})) (ite {condition_name} (store {output_name} {} true) {output_name}))",
                        item.condition, item.value.text
                    ));
                }
                Term {
                    text: format!(
                        "(let (({elements_name} {}) ({bound_name} {})) {output})",
                        elements.text, bound.text
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(
                builtin @ (Builtin::ListIsPrefix | Builtin::ListIsStrictPrefix),
                arguments,
            ) => {
                let prefix = self.expr(arguments[0], depth, environment, active)?;
                let list = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::List(element) = &prefix.ty else {
                    unreachable!("typed list prefix")
                };
                let prefix_name = format!("prefix_{}_{}", self.binder_key(id), depth);
                let list_name = format!("prefix_list_{}_{}", self.binder_key(id), depth);
                let prefix_length = format!("({} {prefix_name})", list_length_selector(element));
                let list_length = format!("({} {list_name})", list_length_selector(element));
                let prefix_values = format!("({} {prefix_name})", list_values_selector(element));
                let list_values = format!("({} {list_name})", list_values_selector(element));
                let mut clauses = vec![if *builtin == Builtin::ListIsStrictPrefix {
                    format!("(< {prefix_length} {list_length})")
                } else {
                    format!("(<= {prefix_length} {list_length})")
                }];
                clauses.extend((0..self.list_bound).map(|index| {
                    format!(
                        "(=> (< {index} {prefix_length}) (= (select {prefix_values} {index}) (select {list_values} {index})))"
                    )
                }));
                Term {
                    text: format!(
                        "(let (({prefix_name} {}) ({list_name} {})) {})",
                        prefix.text,
                        list.text,
                        and(&clauses)
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListLongestCommonPrefix, arguments) => {
                let set = self.expr(arguments[0], depth, environment, active)?;
                let ValueType::Set(list_type) = &set.ty else {
                    unreachable!("typed longest_common_prefix set")
                };
                let ValueType::List(element) = list_type.as_ref() else {
                    unreachable!("typed longest_common_prefix lists")
                };
                let mut items = self.domain(arguments[0], depth, environment, active)?;
                let mut seen = BTreeSet::new();
                items.retain(|item| seen.insert(item.value.text.clone()));
                let set_name = format!("lcp_set_{}_{}", self.binder_key(id), depth);
                let error_nonempty = or(&items
                    .iter()
                    .map(|item| format!("(select {} {})", set.text, item.value.text))
                    .collect::<Vec<_>>());
                self.errors.push(ErrorSite {
                    condition: and(&[active.into(), format!("(not {error_nonempty})")]),
                    span: expression.origin.clone(),
                    message: "list.longest_common_prefix requires a non-empty set".into(),
                });
                let fallback_list = self.cached_default(list_type)?;
                let reference = items.iter().rev().fold(fallback_list, |reference, item| {
                    format!(
                        "(ite (select {set_name} {}) {} {reference})",
                        item.value.text, item.value.text
                    )
                });
                let reference_name = format!("lcp_reference_{}_{}", self.binder_key(id), depth);
                let reference_values =
                    format!("({} {reference_name})", list_values_selector(element));
                let mut prefix_active = "true".to_string();
                let mut length_terms = Vec::new();
                let mut bindings = Vec::new();
                for index in 0..self.list_bound {
                    let common = and(&items
                        .iter()
                        .map(|item| {
                            let membership = format!("(select {set_name} {})", item.value.text);
                            let length = format!(
                                "({} {})",
                                list_length_selector(element),
                                item.value.text
                            );
                            let values = format!(
                                "({} {})",
                                list_values_selector(element),
                                item.value.text
                            );
                            format!(
                                "(=> {membership} (and (< {index} {length}) (= (select {values} {index}) (select {reference_values} {index}))))"
                            )
                        })
                        .collect::<Vec<_>>());
                    let name = format!("lcp_prefix_{}_{}_{}", self.binder_key(id), depth, index);
                    bindings.push((name.clone(), and(&[prefix_active, common])));
                    prefix_active = name;
                    length_terms.push(format!("(ite {prefix_active} 1 0)"));
                }
                let length = if length_terms.is_empty() {
                    "0".into()
                } else {
                    format!("(+ {})", length_terms.join(" "))
                };
                let length_name = format!("lcp_length_{}_{}", self.binder_key(id), depth);
                bindings.push((length_name.clone(), length));
                let length = length_name;
                let fallback = self.cached_default(element)?;
                let array = bounded_array(element, &fallback, self.list_bound, |index| {
                    format!(
                        "(ite (< {index} {length}) (select {reference_values} {index}) {fallback})"
                    )
                })?;
                Term {
                    text: format!(
                        "(let (({set_name} {})) (let (({reference_name} {reference})) {}))",
                        set.text,
                        let_chain(
                            &bindings,
                            &format!("({} {array} {length})", list_constructor(element))
                        ),
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListRotate, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let offset = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list rotate")
                };
                let list_name = format!("rotate_list_{}_{}", self.binder_key(id), depth);
                let offset_name = format!("rotate_offset_{}_{}", self.binder_key(id), depth);
                let length = format!("({} {list_name})", list_length_selector(element));
                let values = format!("({} {list_name})", list_values_selector(element));
                let normalized = format!("(mod {offset_name} {length})");
                let fallback = self.cached_default(element)?;
                let array = bounded_array(element, &fallback, self.list_bound, |index| {
                    format!(
                        "(ite (< {index} {length}) (select {values} (mod (+ {index} {normalized}) {length})) {fallback})"
                    )
                })?;
                Term {
                    text: format!(
                        "(let (({list_name} {}) ({offset_name} {})) ({} {array} {length}))",
                        list.text,
                        offset.text,
                        list_constructor(element),
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListRotations, arguments) => {
                let mut list = self.expr(arguments[0], depth, environment, active)?;
                let list_name = format!("rotations_list_{}_{}", self.binder_key(id), depth);
                let list_text = std::mem::replace(&mut list.text, list_name.clone());
                Term {
                    text: format!(
                        "(let (({list_name} {list_text})) {})",
                        set_term(&ty, &self.list_rotation_items(&list)?)?
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListLexLeq, arguments) => {
                let left = self.expr(arguments[0], depth, environment, active)?;
                let right = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::List(element) = &left.ty else {
                    unreachable!("typed list lex_leq")
                };
                let left_name = format!("lex_left_{}_{}", self.binder_key(id), depth);
                let right_name = format!("lex_right_{}_{}", self.binder_key(id), depth);
                let left_length = format!("({} {left_name})", list_length_selector(element));
                let right_length = format!("({} {right_name})", list_length_selector(element));
                let left_values = format!("({} {left_name})", list_values_selector(element));
                let right_values = format!("({} {right_name})", list_values_selector(element));
                let mut order = "0".to_string();
                for index in 0..self.list_bound {
                    let left_item = format!("(select {left_values} {index})");
                    let right_item = format!("(select {right_values} {index})");
                    let comparison = format!(
                        "(ite (>= {index} {right_length}) 1 (ite (< {left_item} {right_item}) -1 (ite (> {left_item} {right_item}) 1 0)))"
                    );
                    let order_name =
                        format!("lex_order_{}_{}_{}", self.binder_key(id), depth, index);
                    order = format!(
                        "(let (({order_name} {order})) (ite (and (= {order_name} 0) (< {index} {left_length})) {comparison} {order_name}))"
                    );
                }
                Term {
                    text: format!(
                        "(let (({left_name} {}) ({right_name} {})) (<= {order} 0))",
                        left.text, right.text
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListPermutations, arguments) => {
                self.permutations(id, arguments[0], depth, environment, active, None)?
            }

            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }

    pub(super) fn list_rotation_items(&self, list: &Term) -> Result<Vec<DomainItem>, String> {
        let ValueType::List(element) = &list.ty else {
            unreachable!("typed list rotations")
        };
        let length = format!("({} {})", list_length_selector(element), list.text);
        let values = format!("({} {})", list_values_selector(element), list.text);
        let fallback = self.cached_default(element)?;
        let pair_type = ValueType::tuple(vec![ValueType::Int, list.ty.clone()]);
        (0..self.list_bound)
            .map(|offset| {
                let array = bounded_array(element, &fallback, self.list_bound, |index| {
                    format!(
                        "(ite (< {index} {length}) (select {values} (mod (+ {index} {offset}) {length})) {fallback})"
                    )
                })?;
                let rotated = format!("({} {array} {length})", list_constructor(element));
                Ok(DomainItem {
                    value: Term {
                        text: format!("({} {offset} {rotated})", tuple_constructor(&pair_type)),
                        ty: pair_type.clone(),
                    },
                    condition: format!("(< {offset} {length})"),
                })
            })
            .collect()
    }
}
