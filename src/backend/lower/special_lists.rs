use super::*;

impl Lowering<'_> {
    pub(super) fn special_lists(
        &mut self,
        id: CoreExprId,
        kind: source::ExprKind,
    ) -> Option<TlaId> {
        use source::{Builtin as B, ExprKind as E};
        let result = match kind {
            E::Builtin(B::ListEmpty | B::ListOf, arguments) => {
                if arguments.is_empty() {
                    let ty = self.source.expression(id).ty.clone();
                    return Some(self.empty_collection(&ty));
                }
                if self.apalache {
                    let ty = self.source.expression(id).ty.clone();
                    let mut sequence = self.empty_collection(&ty);
                    for argument in arguments {
                        let value = self.expression(argument);
                        let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                        sequence = self.node(tla::Kind::Call(append, vec![sequence, value]));
                    }
                    return Some(sequence);
                }
                let values = arguments
                    .into_iter()
                    .map(|argument| self.expression(argument))
                    .collect();
                self.node(tla::Kind::Tuple(values))
            }
            E::Builtin(B::ListAppend, arguments) => {
                let function = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                let values = arguments
                    .into_iter()
                    .map(|argument| self.expression(argument))
                    .collect();
                self.node(tla::Kind::Call(function, values))
            }
            E::Builtin(B::ListConcat, arguments) => {
                let left = self.expression(arguments[0]);
                let right = self.expression(arguments[1]);
                self.node(tla::Kind::Binary(tla::Binary::Concat, left, right))
            }
            E::Builtin(builtin @ (B::ListFirst | B::ListRest), arguments) => {
                let sequence = self.expression(arguments[0]);
                let proven =
                    !self.apalache && self.proofs_on() && self.key_proofs.nonempty_list(id);
                let restore = proven && self.removed("nonempty-list", tla::FactClass::Local);
                if proven && !restore {
                    let builtin = if builtin == B::ListFirst {
                        tla::Builtin::Head
                    } else {
                        tla::Builtin::Tail
                    };
                    let function = self.node(tla::Kind::Builtin(builtin));
                    return Some(self.node(tla::Kind::Call(function, vec![sequence])));
                }
                let ty = self.source.expression(arguments[0]).ty.clone();
                let empty = self.empty_collection(&ty);
                let condition = self.not_equal(sequence, empty);
                let message = self.message(if builtin == B::ListFirst {
                    "list.first requires a non-empty list"
                } else {
                    "list.rest requires a non-empty list"
                });
                let message = self.fact_text(restore, "nonempty-list", message);
                let assertion = self.assertion(condition, message);
                let builtin = if builtin == B::ListFirst {
                    tla::Builtin::Head
                } else {
                    tla::Builtin::Tail
                };
                let function = self.node(tla::Kind::Builtin(builtin));
                let value = self.node(tla::Kind::Call(function, vec![sequence]));
                self.node(tla::Kind::If {
                    condition: assertion,
                    yes: value,
                    no: value,
                })
            }
            E::Builtin(B::ListLength, arguments) => {
                let function = self.node(tla::Kind::Builtin(tla::Builtin::Len));
                let sequence = self.expression(arguments[0]);
                self.node(tla::Kind::Call(function, vec![sequence]))
            }
            E::Builtin(B::ListIsEmpty, arguments) => {
                let sequence = self.expression(arguments[0]);
                let ty = self.source.expression(arguments[0]).ty.clone();
                let empty = self.empty_collection(&ty);
                self.equal(sequence, empty)
            }
            E::Builtin(B::ListContains, arguments) => {
                let sequence = self.expression(arguments[0]);
                let wanted = self.expression(arguments[1]);
                let binder = self.fresh(ValueType::Int);
                let domain = if self.apalache {
                    self.domain(sequence)
                } else {
                    let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                    let length = self.node(tla::Kind::Builtin(tla::Builtin::Len));
                    let length = self.node(tla::Kind::Call(length, vec![sequence]));
                    self.node(tla::Kind::Binary(tla::Binary::Range, one, length))
                };
                let index = self.name(binder);
                let value = self.node(tla::Kind::Index(sequence, index));
                let predicate = self.equal(value, wanted);
                self.node(tla::Kind::Quant {
                    universal: false,
                    binder,
                    domain,
                    value: predicate,
                })
            }
            E::Builtin(B::ListIndex, arguments) => {
                let first = self.key_proofs.nonempty_list(id)
                    && matches!(&self.source.expression(arguments[1]).kind,
                        E::Literal(source::Literal::Int(value)) if value == "0");
                let rule = if first { "nonempty-list" } else { "list-index" };
                let proven = !self.apalache
                    && self.proofs_on()
                    && (first
                        || self
                            .key_proofs
                            .list_index(self.source, id, arguments[0], arguments[1]));
                let restore = proven && self.removed(rule, tla::FactClass::Local);
                if proven && !restore {
                    let sequence = self.expression(arguments[0]);
                    let index = self.expression(arguments[1]);
                    let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                    let index = self.add(index, one);
                    return Some(self.index(sequence, index));
                }
                let sequence = self.expression(arguments[0]);
                let index = self.expression(arguments[1]);
                let zero = self.zero();
                let nonnegative = self.less_equal(zero, index);
                let length = self.node(tla::Kind::Builtin(tla::Builtin::Len));
                let length = self.node(tla::Kind::Call(length, vec![sequence]));
                let below = self.less(index, length);
                let inside = self.and(nonnegative, below);
                let message = self.message("list index is out of range");
                let message = self.fact_text(restore, rule, message);
                let assertion = self.assertion(inside, message);
                let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let tla_index = self.add(index, one);
                let value = self.index(sequence, tla_index);
                let ValueType::List(element) = self.source.expression(arguments[0]).ty.clone()
                else {
                    unreachable!("checked list index")
                };
                let fallback = if matches!(*element, ValueType::Variable(_)) {
                    value
                } else {
                    self.default_value(&element)
                };
                self.if_then_else(assertion, value, fallback)
            }
            E::Builtin(B::ListSlice, arguments) => {
                let sequence = self.expression(arguments[0]);
                let length_function = self.node(tla::Kind::Builtin(tla::Builtin::Len));
                let length = self.node(tla::Kind::Call(length_function, vec![sequence]));
                let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let low = if self.int_literal(arguments[1]) == Some(0) {
                    one
                } else {
                    let low = self.slice_bound(arguments[1], length);
                    self.add(low, one)
                };
                let high = match self.nonnegative_clamp(arguments[2]) {
                    Some(value) if !self.apalache => {
                        let value = self.expression(value);
                        let above_length = self.greater(value, length);
                        self.if_then_else(above_length, length, value)
                    }
                    _ => self.slice_bound(arguments[2], length),
                };
                let function = self.node(tla::Kind::Builtin(tla::Builtin::SubSeq));
                self.node(tla::Kind::Call(function, vec![sequence, low, high]))
            }
            _ => return None,
        };
        Some(result)
    }

    fn slice_bound(&mut self, bound: CoreExprId, length: TlaId) -> TlaId {
        let literal = self.int_literal(bound);
        let nonnegative =
            literal.is_some_and(|value| value >= 0) || self.nonnegative_clamp(bound).is_some();
        let negative_only = literal.is_some_and(|value| value < 0);
        let bound = self.expression(bound);
        let zero = self.zero();
        let negative_value = (!nonnegative).then(|| {
            let from_end = self.add(length, bound);
            let below_zero = self.less(from_end, zero);
            self.if_then_else(below_zero, zero, from_end)
        });
        let positive_value = (!negative_only).then(|| {
            let above_length = self.greater(bound, length);
            self.if_then_else(above_length, length, bound)
        });
        match (negative_value, positive_value) {
            (Some(negative_value), Some(positive_value)) => {
                let negative = self.less(bound, zero);
                self.if_then_else(negative, negative_value, positive_value)
            }
            (Some(value), None) | (None, Some(value)) => value,
            (None, None) => unreachable!("a bound is negative or it is not"),
        }
    }

    fn int_literal(&self, id: CoreExprId) -> Option<i128> {
        use source::{ExprKind as E, Literal as L};
        match &self.source.expression(id).kind {
            E::Literal(L::Int(value)) => value.parse().ok(),
            _ => None,
        }
    }

    fn nonnegative_clamp(&self, id: CoreExprId) -> Option<CoreExprId> {
        use source::{Builtin as B, ExprKind as E};
        let E::Builtin(B::Max, arguments) = &self.source.expression(id).kind else {
            return None;
        };
        match (
            self.int_literal(arguments[0]),
            self.int_literal(arguments[1]),
        ) {
            (Some(0), _) => Some(arguments[1]),
            (_, Some(0)) => Some(arguments[0]),
            _ => None,
        }
    }
}
