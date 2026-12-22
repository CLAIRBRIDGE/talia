use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_lists(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Builtin(builtin @ (Builtin::ListEmpty | Builtin::ListOf), arguments) => {
                let ValueType::List(element) = &ty else {
                    unreachable!("typed list")
                };
                if arguments.len() > self.list_bound {
                    return self.unsupported(
                        id,
                        &format!(
                            "list exceeds the computed symbolic capacity of {}",
                            self.list_bound
                        ),
                    );
                }
                let values = arguments
                    .iter()
                    .map(|argument| {
                        self.expr(*argument, depth, environment, active)
                            .map(|term| term.text)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let _ = builtin;
                Term {
                    text: list_term_from_text(element, &values, &self.cached_default(element)?),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListLength, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list length")
                };
                Term {
                    text: format!("({} {})", list_length_selector(element), list.text),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListIsEmpty, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list empty")
                };
                Term {
                    text: format!("(= ({} {}) 0)", list_length_selector(element), list.text),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListContains, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let wanted = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list contains")
                };
                let values = format!("({} {})", list_values_selector(element), list.text);
                let length = format!("({} {})", list_length_selector(element), list.text);
                let terms = (0..self.list_bound)
                    .map(|index| {
                        format!(
                            "(and (< {index} {length}) (= (select {values} {index}) {}))",
                            wanted.text
                        )
                    })
                    .collect::<Vec<_>>();
                Term {
                    text: or(&terms),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListFirst, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list first")
                };
                let length = format!("({} {})", list_length_selector(element), list.text);
                self.errors.push(ErrorSite {
                    condition: and(&[active.into(), format!("(= {length} 0)")]),
                    span: expression.origin.clone(),
                    message: "list.first requires a non-empty list".into(),
                });
                Term {
                    text: format!(
                        "(select ({} {}) 0)",
                        list_values_selector(element),
                        list.text
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListRest, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list rest")
                };
                let length = format!("({} {})", list_length_selector(element), list.text);
                self.errors.push(ErrorSite {
                    condition: and(&[active.into(), format!("(= {length} 0)")]),
                    span: expression.origin.clone(),
                    message: "list.rest requires a non-empty list".into(),
                });
                let old = format!("({} {})", list_values_selector(element), list.text);
                let fallback = self.cached_default(element)?;
                let array = bounded_array(element, &fallback, self.list_bound, |index| {
                    format!(
                        "(ite (< {index} (- {length} 1)) (select {old} {}) {fallback})",
                        index + 1
                    )
                })?;
                Term {
                    text: format!("({} {array} (- {length} 1))", list_constructor(element)),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListAppend, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let value = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list append")
                };
                let length = format!("({} {})", list_length_selector(element), list.text);
                self.errors.push(ErrorSite {
                    condition: and(&[active.into(), format!("(>= {length} {})", self.list_bound)]),
                    span: expression.origin.clone(),
                    message: format!(
                        "list exceeds the computed symbolic capacity of {}",
                        self.list_bound
                    ),
                });
                let list_name = format!("append_list_{}_{}", self.binder_key(id), depth);
                Term {
                    text: format!(
                        "(let (({list_name} {})) ({} (store ({} {list_name}) ({} {list_name}) {}) (+ ({} {list_name}) 1)))",
                        list.text,
                        list_constructor(element),
                        list_values_selector(element),
                        list_length_selector(element),
                        value.text,
                        list_length_selector(element),
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListConcat, arguments) => {
                let left = self.expr(arguments[0], depth, environment, active)?;
                let right = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::List(element) = &left.ty else {
                    unreachable!("typed list concat")
                };
                let left_len = format!("({} {})", list_length_selector(element), left.text);
                let right_len = format!("({} {})", list_length_selector(element), right.text);
                let total = format!("(+ {left_len} {right_len})");
                self.errors.push(ErrorSite {
                    condition: and(&[active.into(), format!("(> {total} {})", self.list_bound)]),
                    span: expression.origin.clone(),
                    message: format!(
                        "list exceeds the computed symbolic capacity of {}",
                        self.list_bound
                    ),
                });
                let left_values = format!("({} {})", list_values_selector(element), left.text);
                let right_values = format!("({} {})", list_values_selector(element), right.text);
                let fallback = self.cached_default(element)?;
                let array = bounded_array(element, &fallback, self.list_bound, |index| {
                    format!(
                        "(ite (< {index} {left_len}) (select {left_values} {index}) (ite (< {index} {total}) (select {right_values} (- {index} {left_len})) {fallback}))"
                    )
                })?;
                Term {
                    text: format!("({} {array} {total})", list_constructor(element)),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListIndex, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let index = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list index")
                };
                let length = format!("({} {})", list_length_selector(element), list.text);
                self.errors.push(ErrorSite {
                    condition: and(&[
                        active.into(),
                        format!("(or (< {} 0) (>= {} {length}))", index.text, index.text),
                    ]),
                    span: expression.origin.clone(),
                    message: "list index is out of range".into(),
                });
                Term {
                    text: format!(
                        "(select ({} {}) {})",
                        list_values_selector(element),
                        list.text,
                        index.text
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::ListSlice, arguments) => {
                let list = self.expr(arguments[0], depth, environment, active)?;
                let start = self.expr(arguments[1], depth, environment, active)?;
                let stop = self.expr(arguments[2], depth, environment, active)?;
                let ValueType::List(element) = &list.ty else {
                    unreachable!("typed list slice")
                };
                let length = format!("({} {})", list_length_selector(element), list.text);
                let normalize = |bound: &str| {
                    format!(
                        "(ite (< {bound} 0) (ite (< (+ {length} {bound}) 0) 0 (+ {length} {bound})) (ite (> {bound} {length}) {length} {bound}))"
                    )
                };
                let low = normalize(&start.text);
                let high = normalize(&stop.text);
                let size = format!("(ite (<= {high} {low}) 0 (- {high} {low}))");
                let old = format!("({} {})", list_values_selector(element), list.text);
                let fallback = self.cached_default(element)?;
                let array = bounded_array(element, &fallback, self.list_bound, |index| {
                    format!("(ite (< {index} {size}) (select {old} (+ {low} {index})) {fallback})")
                })?;
                Term {
                    text: format!("({} {array} {size})", list_constructor(element)),
                    ty,
                }
            }
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }
}
