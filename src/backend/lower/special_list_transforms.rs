use super::*;

impl Lowering<'_> {
    pub(super) fn special_list_transforms(
        &mut self,
        id: CoreExprId,
        kind: source::ExprKind,
    ) -> Option<TlaId> {
        use source::{Builtin as B, ExprKind as E};
        let result = match kind {
            E::Builtin(B::ListFilter, arguments) => {
                let sequence = self.expression(arguments[0]);
                let predicate = self.expression(arguments[1]);
                self.lambda_free_operator(predicate, ValueType::Bool, |lowering, predicate| {
                    let select = lowering.node(tla::Kind::Builtin(tla::Builtin::SelectSeq));
                    lowering.call_node(select, vec![sequence, predicate])
                })
            }
            E::Builtin(B::ListMap, arguments) => {
                let sequence = self.expression(arguments[0]);
                let value = self.expression(arguments[1]);
                let ValueType::List(element) = self.source.expression(arguments[0]).ty.clone()
                else {
                    unreachable!("typed list map source")
                };
                let result_type = self.source.expression(id).ty.clone();
                if self.apalache {
                    let ValueType::List(result_element) = result_type.clone() else {
                        unreachable!("typed list map result")
                    };
                    return Some(self.lambda_free_operator(
                        value,
                        result_element.as_ref().clone(),
                        |lowering, project| {
                            let base = lowering.empty_collection(&result_type);
                            let op = lowering.list_map_operator(
                                project,
                                element.as_ref().clone(),
                                result_type.clone(),
                            );
                            lowering.apalache_fold(
                                tla::Builtin::ApaFoldSeqLeft,
                                op,
                                base,
                                sequence,
                                result_type,
                            )
                        },
                    ));
                }
                let ValueType::Function(_, result) =
                    self.source.expression(arguments[1]).ty.clone()
                else {
                    unreachable!("typed list map callback")
                };
                self.lambda_free_operator(value, result.as_ref().clone(), |lowering, value| {
                    if let Some((index, domain, item)) = lowering.range_list_parts(sequence) {
                        let mapped = lowering.call_node(value, vec![item]);
                        return lowering.node(tla::Kind::Map {
                            binders: vec![(index, domain)],
                            value: mapped,
                        });
                    }
                    let index = lowering.fresh(ValueType::Int);
                    let one = lowering.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                    let length = lowering.node(tla::Kind::Builtin(tla::Builtin::Len));
                    let length = lowering.call_node(length, vec![sequence]);
                    let domain = lowering.node(tla::Kind::Binary(tla::Binary::Range, one, length));
                    let index_value = lowering.name(index);
                    let item = lowering.node(tla::Kind::Index(sequence, index_value));
                    let mapped = lowering.call_node(value, vec![item]);
                    lowering.node(tla::Kind::Map {
                        binders: vec![(index, domain)],
                        value: mapped,
                    })
                })
            }
            E::Builtin(B::ListRemoveAt, arguments) => {
                let list = self.expression(arguments[0]);
                let index = self.expression(arguments[1]);
                let length = self.list_length(list);
                let zero = self.zero();
                let nonnegative = self.less_equal(zero, index);
                let below = self.less(index, length);
                let inside = self.and(nonnegative, below);
                let message = self.message("list.remove_at index is out of range");
                let assertion = self.assertion(inside, message);
                let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let two = self.node(tla::Kind::Literal(tla::Literal::Int("2".into())));
                let suffix_start = self.add(index, two);
                let prefix = self.subsequence(list, one, index);
                let suffix = self.subsequence(list, suffix_start, length);
                let removed = self.node(tla::Kind::Binary(tla::Binary::Concat, prefix, suffix));
                let ty = self.source.expression(arguments[0]).ty.clone();
                let fallback = self.empty_collection(&ty);
                self.if_then_else(assertion, removed, fallback)
            }
            E::Builtin(B::ListRemoveAll, arguments) => {
                let list = self.expression(arguments[0]);
                let wanted = self.expression(arguments[1]);
                let ValueType::List(element) = self.source.expression(arguments[0]).ty.clone()
                else {
                    unreachable!("typed list remove_all")
                };
                let parameter = self.fresh(element.as_ref().clone());
                let value = self.name(parameter);
                let body = self.not_equal(value, wanted);
                let predicate = self.node(tla::Kind::Lambda {
                    parameters: vec![parameter],
                    body,
                });
                self.lambda_free_operator(predicate, ValueType::Bool, |lowering, predicate| {
                    let select = lowering.node(tla::Kind::Builtin(tla::Builtin::SelectSeq));
                    lowering.call_node(select, vec![list, predicate])
                })
            }
            E::Builtin(B::ListToSet, arguments) => {
                let list = self.expression(arguments[0]);
                let ValueType::List(_) = self.source.expression(arguments[0]).ty.clone() else {
                    unreachable!("typed list to_set")
                };
                let domain = self.domain(list);
                let index = self.fresh(ValueType::Int);
                let index_value = self.name(index);
                let item = self.index(list, index_value);
                self.node(tla::Kind::SetMap {
                    binders: vec![(index, domain)],
                    value: item,
                    predicate: None,
                })
            }
            E::Builtin(B::ListIndexOf, arguments) => {
                if let Some(value) = self.constant_list_index(arguments[0], arguments[1]) {
                    return Some(value);
                }
                let list = self.expression(arguments[0]);
                let wanted = self.expression(arguments[1]);
                let ValueType::List(element_type) = self.source.expression(arguments[0]).ty.clone()
                else {
                    unreachable!("typed list index_of")
                };
                if self.apalache {
                    self.list_index_fold(list, wanted, (*element_type).clone())
                } else {
                    self.list_index_choose(list, wanted)
                }
            }
            _ => return None,
        };
        Some(result)
    }

    fn list_index_choose(&mut self, list: TlaId, wanted: TlaId) -> TlaId {
        let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
        let length_function = self.node(tla::Kind::Builtin(tla::Builtin::Len));
        let length = self.node(tla::Kind::Call(length_function, vec![list]));
        let positions = self.node(tla::Kind::Binary(tla::Binary::Range, one, length));

        let any_position = self.fresh(ValueType::Int);
        let any_position_value = self.name(any_position);
        let any_item = self.index(list, any_position_value);
        let matches = self.equal(any_item, wanted);
        let present = self.any(any_position, positions, matches);
        let message = self.message("list.index_of element is absent");
        let assertion = self.assertion(present, message);

        let position = self.fresh(ValueType::Int);
        let position_value = self.name(position);
        let item = self.index(list, position_value);
        let here = self.equal(item, wanted);
        let before = self.fresh(ValueType::Int);
        let before_value = self.name(before);
        let before_item = self.index(list, before_value);
        let not_before = self.not_equal(before_item, wanted);
        let last_before = self.node(tla::Kind::Binary(tla::Binary::Sub, position_value, one));
        let earlier = self.node(tla::Kind::Binary(tla::Binary::Range, one, last_before));
        let first = self.all(before, earlier, not_before);
        let predicate = self.and(here, first);
        let chosen = self.choose(position, positions, predicate);
        let found = self.node(tla::Kind::Binary(tla::Binary::Sub, chosen, one));
        let fallback = self.zero();
        self.if_then_else(assertion, found, fallback)
    }

    fn list_index_fold(&mut self, list: TlaId, wanted: TlaId, element_type: ValueType) -> TlaId {
        let accumulator_type = ValueType::tuple(vec![ValueType::Int, ValueType::Int]);
        let accumulator = self.fresh(accumulator_type.clone());
        let element = self.fresh(element_type);
        let accumulator_value = self.name(accumulator);
        let element_value = self.name(element);
        let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
        let two = self.node(tla::Kind::Literal(tla::Literal::Int("2".into())));
        let index = self.index(accumulator_value, one);
        let found = self.index(accumulator_value, two);
        let zero = self.zero();
        let absent = self.less(found, zero);
        let matches = self.equal(element_value, wanted);
        let take = self.and(absent, matches);
        let next_found = self.if_then_else(take, index, found);
        let next_index = self.add(index, one);
        let next = self.node(tla::Kind::Tuple(vec![next_index, next_found]));
        let op = self.node(tla::Kind::Lambda {
            parameters: vec![accumulator, element],
            body: next,
        });
        let minus_one = self.node(tla::Kind::Literal(tla::Literal::Int("-1".into())));
        let zero = self.zero();
        let base = self.node(tla::Kind::Tuple(vec![zero, minus_one]));
        let folded = self.generated_list_fold(list, op, base, accumulator_type);
        let found = self.index(folded, two);
        let zero = self.zero();
        let present = self.less_equal(zero, found);
        let message = self.message("list.index_of element is absent");
        let assertion = self.assertion(present, message);
        let fallback = self.zero();
        self.if_then_else(assertion, found, fallback)
    }

    fn constant_list_index(&mut self, list: CoreExprId, wanted: CoreExprId) -> Option<TlaId> {
        use source::{Builtin as B, ExprKind as E};
        let E::Builtin(B::SetToList, arguments) = &self.source.expression(list).kind else {
            return None;
        };
        let set = arguments[0];
        if self.apalache || !self.total_constant_set(set) {
            return None;
        }
        let ValueType::List(element_type) = self.source.expression(list).ty.clone() else {
            unreachable!("typed list index_of")
        };
        let binder = self.fresh((*element_type).clone());
        let binder_value = self.name(binder);
        let values = self.expression(list);
        let body = self.list_index_fold(values, binder_value, (*element_type).clone());
        let domain = self.expression(set);
        let table = self.node(tla::Kind::Map {
            binders: vec![(binder, domain)],
            value: body,
        });
        let wanted = self.expression(wanted);
        let domain = self.domain(table);
        let present = self.contains(wanted, domain);
        let message = self.message("list.index_of element is absent");
        let assertion = self.assertion(present, message);
        let found = self.index(table, wanted);
        let fallback = self.zero();
        Some(self.if_then_else(assertion, found, fallback))
    }
}
