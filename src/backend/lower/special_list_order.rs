use super::*;

impl Lowering<'_> {
    pub(super) fn special_list_order(&mut self, kind: source::ExprKind) -> Option<TlaId> {
        use source::{Builtin as B, ExprKind as E};
        let result = match kind {
            E::Builtin(builtin @ (B::ListIsPrefix | B::ListIsStrictPrefix), arguments) => {
                let prefix = self.expression(arguments[0]);
                let list = self.expression(arguments[1]);
                let prefix_length = self.list_length(prefix);
                let list_length = self.list_length(list);
                let fits = self.less_equal(prefix_length, list_length);
                let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let left = self.subsequence(prefix, one, prefix_length);
                let right = self.subsequence(list, one, prefix_length);
                let same = self.equal(left, right);
                let prefix = self.and(fits, same);
                if builtin == B::ListIsStrictPrefix {
                    let shorter = self.less(prefix_length, list_length);
                    self.and(prefix, shorter)
                } else {
                    prefix
                }
            }
            E::Builtin(B::ListLongestCommonPrefix, arguments) => {
                let lists = self.expression(arguments[0]);
                let ValueType::Set(list_type) = self.source.expression(arguments[0]).ty.clone()
                else {
                    unreachable!("typed longest_common_prefix set")
                };
                let ValueType::List(element_type) = list_type.as_ref().clone() else {
                    unreachable!("typed longest_common_prefix lists")
                };
                let list_type = list_type.as_ref().clone();
                let pair_type = ValueType::tuple(vec![ValueType::Bool, list_type.clone()]);

                let accumulator = self.fresh(pair_type.clone());
                let list = self.fresh(list_type.clone());
                let accumulator_value = self.name(accumulator);
                let list_value = self.name(list);
                let first = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let second = self.node(tla::Kind::Literal(tla::Literal::Int("2".into())));
                let seen = self.index(accumulator_value, first);
                let prefix = self.index(accumulator_value, second);

                let prefix_accumulator_type =
                    ValueType::tuple(vec![ValueType::Bool, list_type.clone()]);
                let prefix_accumulator = self.fresh(prefix_accumulator_type.clone());
                let element = self.fresh((*element_type).clone());
                let prefix_accumulator_value = self.name(prefix_accumulator);
                let element_value = self.name(element);
                let matching = self.index(prefix_accumulator_value, first);
                let current = self.index(prefix_accumulator_value, second);
                let current_length = self.list_length(current);
                let list_length = self.list_length(list_value);
                let in_list = self.less(current_length, list_length);
                let next_index = self.add(current_length, first);
                let list_item = self.index(list_value, next_index);
                let equal = self.equal(element_value, list_item);
                let no = self.falsehood();
                let equal = self.if_then_else(in_list, equal, no);
                let keep = self.and(matching, equal);
                let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                let appended = self.call_node(append, vec![current, element_value]);
                let next_prefix = self.if_then_else(keep, appended, current);
                let pair = self.node(tla::Kind::Tuple(vec![keep, next_prefix]));
                let prefix_op = self.node(tla::Kind::Lambda {
                    parameters: vec![prefix_accumulator, element],
                    body: pair,
                });
                let empty_list = self.empty_collection(&list_type);
                let yes = self.truth();
                let prefix_base = self.node(tla::Kind::Tuple(vec![yes, empty_list]));
                let common_pair = self.generated_list_fold(
                    prefix,
                    prefix_op,
                    prefix_base,
                    prefix_accumulator_type,
                );
                let common = self.index(common_pair, second);
                let next_prefix = self.if_then_else(seen, common, list_value);
                let yes = self.truth();
                let next = self.node(tla::Kind::Tuple(vec![yes, next_prefix]));
                let set_op = self.node(tla::Kind::Lambda {
                    parameters: vec![accumulator, list],
                    body: next,
                });
                let no = self.falsehood();
                let empty_list = self.empty_collection(&list_type);
                let base = self.node(tla::Kind::Tuple(vec![no, empty_list]));
                let folded =
                    self.generated_set_fold(lists, set_op, base, list_type.clone(), pair_type);
                let seen = self.index(folded, first);
                let value = self.index(folded, second);
                let message = self.message("list.longest_common_prefix requires a non-empty set");
                let assertion = self.assertion(seen, message);
                let fallback = self.empty_collection(&list_type);
                self.if_then_else(assertion, value, fallback)
            }
            E::Builtin(B::ListRotate, arguments) => {
                let list = self.expression(arguments[0]);
                let offset = self.expression(arguments[1]);
                let ty = self.source.expression(arguments[0]).ty.clone();
                self.rotate_list(list, offset, &ty)
            }
            E::Builtin(B::ListRotations, arguments) => {
                let list = self.expression(arguments[0]);
                let ty = self.source.expression(arguments[0]).ty.clone();
                let length = self.list_length(list);
                let zero = self.zero();
                let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let last = self.sub(length, one);
                let offset = self.fresh(ValueType::Int);
                let offset_value = self.name(offset);
                let (domain, offset_value) = if self.apalache {
                    (self.domain(list), self.sub(offset_value, one))
                } else {
                    (self.range(zero, last), offset_value)
                };
                let rotated = self.rotate_list(list, offset_value, &ty);
                let pair = self.node(tla::Kind::Tuple(vec![offset_value, rotated]));
                self.node(tla::Kind::SetMap {
                    binders: vec![(offset, domain)],
                    value: pair,
                    predicate: None,
                })
            }
            E::Builtin(B::ListLexLeq, arguments) if !self.apalache => {
                let list_type = self.source.expression(arguments[0]).ty.clone();
                let (a, b, n, i) = (
                    self.fresh(list_type.clone()),
                    self.fresh(list_type),
                    self.fresh(ValueType::Int),
                    self.fresh(ValueType::Int),
                );
                let left = self.expression(arguments[0]);
                let right = self.expression(arguments[1]);
                let (a_value, b_value) = (self.name(a), self.name(b));
                let (a_length, b_length) = (self.list_length(a_value), self.list_length(b_value));
                let shorter = self.less(a_length, b_length);
                let least = self.if_then_else(shorter, a_length, b_length);
                let n_value = self.name(n);
                let i_value = self.name(i);
                let zero = self.zero();
                let domain = self.range(zero, n_value);
                let at_end = self.equal(i_value, n_value);
                let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let position = self.add(i_value, one);
                let a_item = self.index(a_value, position);
                let b_item = self.index(b_value, position);
                let differs = self.not_equal(a_item, b_item);
                let predicate = self.node(tla::Kind::Or(vec![at_end, differs]));
                let first = self.fresh(ValueType::Int);
                let chosen = self.node(tla::Kind::Choose {
                    binder: i,
                    domain,
                    predicate,
                });
                let first_value = self.name(first);
                let ended = self.equal(first_value, n_value);
                let by_length = self.less_equal(a_length, b_length);
                let next = self.add(first_value, one);
                let a_first = self.index(a_value, next);
                let b_first = self.index(b_value, next);
                let by_item = self.less(a_first, b_first);
                let order = self.if_then_else(ended, by_length, by_item);
                let order = self.node(tla::Kind::Let {
                    bindings: vec![(a, left), (b, right), (n, least), (first, chosen)],
                    value: order,
                });
                self.note_lowering("lex-leq", None, order);
                order
            }
            E::Builtin(B::ListLexLeq, arguments) => {
                let left = self.expression(arguments[0]);
                let right = self.expression(arguments[1]);
                let accumulator_type = ValueType::tuple(vec![ValueType::Int, ValueType::Int]);
                let accumulator = self.fresh(accumulator_type.clone());
                let element = self.fresh(ValueType::Int);
                let accumulator_value = self.name(accumulator);
                let element_value = self.name(element);
                let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let two = self.node(tla::Kind::Literal(tla::Literal::Int("2".into())));
                let index = self.index(accumulator_value, one);
                let order = self.index(accumulator_value, two);
                let zero = self.zero();
                let undecided = self.equal(order, zero);
                let right_length = self.list_length(right);
                let in_right = self.less(index, right_length);
                let right_index = self.add(index, one);
                let right_value = self.index(right, right_index);
                let less = self.less(element_value, right_value);
                let greater = self.greater(element_value, right_value);
                let minus_one = self.node(tla::Kind::Literal(tla::Literal::Int("-1".into())));
                let one_order = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let greater_or_equal = self.if_then_else(greater, one_order, zero);
                let compared = self.if_then_else(less, minus_one, greater_or_equal);
                let compared = self.if_then_else(in_right, compared, one_order);
                let next_order = self.if_then_else(undecided, compared, order);
                let next_index = self.add(index, one);
                let next = self.node(tla::Kind::Tuple(vec![next_index, next_order]));
                let op = self.node(tla::Kind::Lambda {
                    parameters: vec![accumulator, element],
                    body: next,
                });
                let zero_index = self.zero();
                let zero_order = self.zero();
                let base = self.node(tla::Kind::Tuple(vec![zero_index, zero_order]));
                let folded = self.generated_list_fold(left, op, base, accumulator_type);
                let order = self.index(folded, two);
                let zero = self.zero();
                self.less_equal(order, zero)
            }
            _ => return None,
        };
        Some(result)
    }
}
