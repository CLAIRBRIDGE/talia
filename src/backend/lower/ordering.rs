use super::*;
use std::sync::Arc;

impl Lowering<'_> {
    pub(super) fn list_length(&mut self, value: TlaId) -> TlaId {
        let length = self.node(tla::Kind::Builtin(tla::Builtin::Len));
        self.call_node(length, vec![value])
    }

    pub(super) fn subsequence(&mut self, value: TlaId, from: TlaId, to: TlaId) -> TlaId {
        let subsequence = self.node(tla::Kind::Builtin(tla::Builtin::SubSeq));
        self.call_node(subsequence, vec![value, from, to])
    }

    pub(super) fn rotate_list(&mut self, value: TlaId, offset: TlaId, ty: &ValueType) -> TlaId {
        let length = self.list_length(value);
        let zero = self.zero();
        let empty = self.equal(length, zero);
        let normalized = self.modulo(offset, length);
        let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
        let after = self.add(normalized, one);
        let suffix = self.subsequence(value, after, length);
        let prefix = self.subsequence(value, one, normalized);
        let rotated = self.node(tla::Kind::Binary(tla::Binary::Concat, suffix, prefix));
        let empty_list = self.empty_collection(ty);
        self.if_then_else(empty, empty_list, rotated)
    }

    pub(super) fn ordered_less(&mut self, ty: &ValueType, left: TlaId, right: TlaId) -> TlaId {
        match ty {
            ValueType::Int => self.less(left, right),
            ValueType::Bool => {
                let left_false = self.not(left);
                self.and(left_false, right)
            }
            ValueType::Enum(owner) => {
                let variants = self
                    .source
                    .definitions
                    .iter()
                    .find_map(|definition| {
                        (definition.symbol == *owner)
                            .then_some(&definition.kind)
                            .and_then(|kind| match kind {
                                source::DefinitionKind::Enum(variants) => Some(variants.clone()),
                                _ => None,
                            })
                    })
                    .expect("enum definition");
                let mut left_rank = self.zero();
                let mut right_rank = self.zero();
                for (rank, variant) in variants.into_iter().enumerate().rev() {
                    let text = self.text(variant);
                    let value = self.enum_value(*owner, text);
                    let rank = self.node(tla::Kind::Literal(tla::Literal::Int(rank.to_string())));
                    let is_left = self.equal(left, value);
                    let is_right = self.equal(right, value);
                    left_rank = self.if_then_else(is_left, rank, left_rank);
                    right_rank = self.if_then_else(is_right, rank, right_rank);
                }
                self.less(left_rank, right_rank)
            }
            ValueType::Record(owner) => {
                let record = self.source.records[owner].clone();
                debug_assert!(!record.is_message());
                let fields = record
                    .fields
                    .into_iter()
                    .map(|(name, field_type)| {
                        let left_field = self.node(tla::Kind::Field(left, name.clone()));
                        let right_field = self.node(tla::Kind::Field(right, name));
                        (field_type, left_field, right_field)
                    })
                    .collect::<Vec<_>>();
                self.lexicographic_less(fields)
            }
            ValueType::Tuple(types) => {
                let fields = types
                    .iter()
                    .enumerate()
                    .map(|(position, field_type)| {
                        let position = self.node(tla::Kind::Literal(tla::Literal::Int(
                            (position + 1).to_string(),
                        )));
                        let left_field = self.index(left, position);
                        let right_field = self.index(right, position);
                        (field_type.clone(), left_field, right_field)
                    })
                    .collect::<Vec<_>>();
                self.lexicographic_less(fields)
            }
            _ => unreachable!("checker admits only ordered values"),
        }
    }

    pub(super) fn lexicographic_less(&mut self, fields: Vec<(ValueType, TlaId, TlaId)>) -> TlaId {
        let mut suffix = self.falsehood();
        for (field_type, left, right) in fields.into_iter().rev() {
            let less = self.ordered_less(&field_type, left, right);
            let equal = self.equal(left, right);
            let rest = self.and(equal, suffix);
            suffix = self.or(less, rest);
        }
        suffix
    }

    pub(super) fn value_order_operator(&mut self, ty: &ValueType) -> SymbolId {
        if let Some((_, symbol)) = self
            .value_order_operators
            .iter()
            .find(|(existing, _)| existing == ty)
        {
            return *symbol;
        }
        let symbol = self.special(
            &format!("TaliaValueLess_{}", self.value_order_operators.len()),
            None,
        );
        let left = self.fresh(ty.clone());
        let right = self.fresh(ty.clone());
        self.module.symbols[symbol.0].signature = Some(source::Signature {
            parameters: vec![left, right],
            result: ValueType::Bool,
            effect: source::Effect::at(source::Level::Constant),
            type_parameters: vec![],
        });
        let left_value = self.name(left);
        let right_value = self.name(right);
        let body = self.ordered_less(ty, left_value, right_value);
        self.define(symbol, vec![left, right], body, false, false);
        self.value_order_operators.push((ty.clone(), symbol));
        symbol
    }

    pub(super) fn insert_ordered_value(
        &mut self,
        list: TlaId,
        value: TlaId,
        element_type: &ValueType,
        less: TlaId,
    ) -> TlaId {
        let list_type = ValueType::List(Arc::new(element_type.clone()));
        let accumulator_type = ValueType::tuple(vec![ValueType::Bool, list_type.clone()]);
        let accumulator = self.fresh(accumulator_type.clone());
        let existing = self.fresh(element_type.clone());
        let accumulator_value = self.name(accumulator);
        let existing_value = self.name(existing);
        let first = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
        let second = self.node(tla::Kind::Literal(tla::Literal::Int("2".into())));
        let inserted = self.index(accumulator_value, first);
        let output = self.index(accumulator_value, second);
        let not_inserted = self.not(inserted);
        let value_is_less = self.call_node(less, vec![value, existing_value]);
        let insert_here = self.and(not_inserted, value_is_less);
        let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
        let with_value = self.call_node(append, vec![output, value]);
        let before_existing = self.if_then_else(insert_here, with_value, output);
        let with_existing = self.call_node(append, vec![before_existing, existing_value]);
        let now_inserted = self.or(inserted, insert_here);
        let next = self.node(tla::Kind::Tuple(vec![now_inserted, with_existing]));
        let op = self.node(tla::Kind::Lambda {
            parameters: vec![accumulator, existing],
            body: next,
        });
        let no = self.falsehood();
        let empty = self.empty_collection(&list_type);
        let base = self.node(tla::Kind::Tuple(vec![no, empty]));
        let folded = self.generated_list_fold(list, op, base, accumulator_type);
        let inserted = self.index(folded, first);
        let output = self.index(folded, second);
        let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
        let appended = self.call_node(append, vec![output, value]);
        self.if_then_else(inserted, output, appended)
    }

    fn list_of_range(&mut self, low: TlaId, high: TlaId) -> TlaId {
        let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
        let index = self.fresh(ValueType::Int);
        let index_value = self.name(index);
        let (length, value) = if matches!(
            &self.module.expressions[low.0].kind,
            tla::Kind::Literal(tla::Literal::Int(value)) if value == "0"
        ) {
            let length = self.node(tla::Kind::Binary(tla::Binary::Add, high, one));
            let value = self.node(tla::Kind::Binary(tla::Binary::Sub, index_value, one));
            (length, value)
        } else {
            let span = self.node(tla::Kind::Binary(tla::Binary::Sub, high, low));
            let length = self.node(tla::Kind::Binary(tla::Binary::Add, span, one));
            let shifted = self.node(tla::Kind::Binary(tla::Binary::Add, index_value, low));
            let value = self.node(tla::Kind::Binary(tla::Binary::Sub, shifted, one));
            (length, value)
        };
        let domain = self.node(tla::Kind::Binary(tla::Binary::Range, one, length));
        self.node(tla::Kind::Map {
            binders: vec![(index, domain)],
            value,
        })
    }

    pub(super) fn range_list_parts(&self, list: TlaId) -> Option<(SymbolId, TlaId, TlaId)> {
        let kind = |id: TlaId| &self.module.expressions[id.0].kind;
        let is_one =
            |id| matches!(kind(id), tla::Kind::Literal(tla::Literal::Int(value)) if value == "1");
        let tla::Kind::Map { binders, value } = kind(list) else {
            return None;
        };
        let [(binder, domain)] = binders.as_slice() else {
            return None;
        };
        let is_binder = |id| matches!(kind(id), tla::Kind::Name(name) if name == binder);
        let tla::Kind::Binary(tla::Binary::Range, low, _) = kind(*domain) else {
            return None;
        };
        let tla::Kind::Binary(tla::Binary::Sub, left, right) = kind(*value) else {
            return None;
        };
        let from_binder = is_binder(*left)
            || matches!(kind(*left), tla::Kind::Binary(tla::Binary::Add, first, _) if is_binder(*first));
        (is_one(*low) && is_one(*right) && from_binder).then_some((*binder, *domain, *value))
    }

    pub(super) fn ordered_collection_builtin(
        &mut self,
        builtin: source::Builtin,
        argument: CoreExprId,
    ) -> TlaId {
        use source::Builtin as B;
        let collection = self.expression(argument);
        if builtin == B::SetToList
            && !self.apalache
            && let tla::Kind::Binary(tla::Binary::Range, low, high) =
                self.module.expressions[collection.0].kind
        {
            return self.list_of_range(low, high);
        }
        let (element_type, set) = match self.source.expression(argument).ty.clone() {
            ValueType::Set(element) => ((*element).clone(), true),
            ValueType::List(element) => ((*element).clone(), false),
            _ => unreachable!("typed ordered collection"),
        };
        let less_symbol = self.value_order_operator(&element_type);
        let less = self.name(less_symbol);
        if builtin == B::SetToList {
            let list_type = ValueType::List(Arc::new(element_type.clone()));
            let accumulator = self.fresh(list_type.clone());
            let value = self.fresh(element_type.clone());
            let accumulator_value = self.name(accumulator);
            let value_value = self.name(value);
            let inserted = if self.apalache {
                self.insert_ordered_value(accumulator_value, value_value, &element_type, less)
            } else {
                let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
                self.call_node(append, vec![accumulator_value, value_value])
            };
            let op = self.node(tla::Kind::Lambda {
                parameters: vec![accumulator, value],
                body: inserted,
            });
            let base = self.empty_collection(&list_type);
            let sequence = self.generated_set_fold(collection, op, base, element_type, list_type);
            if self.apalache {
                return sequence;
            }
            let sort = self.node(tla::Kind::Builtin(tla::Builtin::SortSeq));
            return self.call_node(sort, vec![sequence, less]);
        }

        if !self.apalache && set {
            return self.tlc_set_extremum(collection, element_type, less, builtin == B::SetMax);
        }
        let accumulator_type = ValueType::tuple(vec![ValueType::Bool, element_type.clone()]);
        let accumulator = self.fresh(accumulator_type.clone());
        let value = self.fresh(element_type.clone());
        let accumulator_value = self.name(accumulator);
        let value_value = self.name(value);
        let first = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
        let second = self.node(tla::Kind::Literal(tla::Literal::Int("2".into())));
        let seen = self.index(accumulator_value, first);
        let current = self.index(accumulator_value, second);
        let replace = if matches!(builtin, B::SetMax | B::ListMax) {
            self.call_node(less, vec![current, value_value])
        } else {
            self.call_node(less, vec![value_value, current])
        };
        let selected = self.if_then_else(replace, value_value, current);
        let selected = self.if_then_else(seen, selected, value_value);
        let yes = self.truth();
        let next = self.node(tla::Kind::Tuple(vec![yes, selected]));
        let op = self.node(tla::Kind::Lambda {
            parameters: vec![accumulator, value],
            body: next,
        });
        let no = self.falsehood();
        let default = self.default_value(&element_type);
        let base = self.node(tla::Kind::Tuple(vec![no, default]));
        let folded = if set {
            self.generated_set_fold(collection, op, base, element_type.clone(), accumulator_type)
        } else {
            self.generated_list_fold(collection, op, base, accumulator_type)
        };
        let seen = self.index(folded, first);
        let value = self.index(folded, second);
        let message = self.message(match builtin {
            B::SetMax => "set.max requires a non-empty set",
            B::SetMin => "set.min requires a non-empty set",
            B::ListMax => "list.max requires a non-empty list",
            B::ListMin => "list.min requires a non-empty list",
            _ => unreachable!(),
        });
        let assertion = self.assertion(seen, message);
        let fallback = self.default_value(&element_type);
        self.if_then_else(assertion, value, fallback)
    }
}
