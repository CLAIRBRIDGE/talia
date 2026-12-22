use super::*;
use std::sync::Arc;

#[derive(Clone)]
pub(super) struct MapRead {
    pub(super) map: TlaId,
    pub(super) checked: Option<ValueType>,
}

impl Lowering<'_> {
    pub(super) fn recursive_set_fold(
        &mut self,
        values: TlaId,
        op: TlaId,
        base: TlaId,
        element_type: ValueType,
        map: Option<MapRead>,
        accumulator_type: ValueType,
    ) -> TlaId {
        if matches!(self.module.expressions[op.0].kind, tla::Kind::Lambda { .. }) {
            return self.lambda_free_operator(
                op,
                accumulator_type.clone(),
                |lowering, operator| {
                    lowering.recursive_set_fold(
                        values,
                        operator,
                        base,
                        element_type,
                        map,
                        accumulator_type,
                    )
                },
            );
        }
        let empty = self.node(tla::Kind::Set(vec![]));
        let subset = self.fresh(ValueType::Set(Arc::new(element_type.clone())));
        let accumulator = self.fresh(accumulator_type.clone());
        let subset_name = self.name(subset);
        let accumulator_name = self.name(accumulator);
        let condition = self.equal(subset_name, empty);
        let value = self.fresh(element_type.clone());
        let choice = self.fresh(element_type);
        let truth = self.truth();
        let selected = self.node(tla::Kind::Choose {
            binder: choice,
            domain: subset_name,
            predicate: truth,
        });
        let selected_name = self.name(value);
        let singleton = self.node(tla::Kind::Set(vec![selected_name]));
        let remaining = self.difference(subset_name, singleton);
        let folded_value = match &map {
            None => selected_name,
            Some(MapRead {
                map,
                checked: Some(value),
            }) if !self.strict_tla => self.checked_read(*map, selected_name, value),
            Some(read) => self.index(read.map, selected_name),
        };
        let function = self.special(&format!("TaliaSetFold_{}", self.module.symbols.len()), None);
        let parameters = vec![subset, accumulator];
        self.annotate_local_operator(function, &parameters, accumulator_type);
        self.module.recursive.insert(function);
        let function_name = self.name(function);
        let next_base = self.call_node(op, vec![accumulator_name, folded_value]);
        let mut recurse = self.call_node(function_name, vec![remaining, next_base]);
        if let Some(MapRead {
            map,
            checked: Some(_),
        }) = map
            && self.strict_tla
        {
            let keys = self.domain(map);
            let present = self.contains(selected_name, keys);
            let message = self.lookup_message();
            let guard = self.assertion(present, message);
            recurse = self.if_then_else(guard, recurse, accumulator_name);
        }
        let otherwise = self.node(tla::Kind::Let {
            bindings: vec![(value, selected)],
            value: recurse,
        });
        let body = self.if_then_else(condition, accumulator_name, otherwise);
        let result = self.call_node(function_name, vec![values, base]);
        self.node(tla::Kind::LetOperator {
            name: function,
            parameters,
            body,
            value: result,
        })
    }

    fn checked_read(&mut self, map: TlaId, key: TlaId, value: &ValueType) -> TlaId {
        let keys = self.domain(map);
        let present = self.contains(key, keys);
        let message = self.lookup_message();
        let guard = self.assertion(present, message);
        let read = self.index(map, key);
        let otherwise = if value.complete() {
            self.default_value(value)
        } else {
            self.index(map, key)
        };
        self.if_then_else(guard, read, otherwise)
    }

    fn fold_operator_reads_value(&self, op: CoreExprId) -> bool {
        match &self.source.expression(op).kind {
            source::ExprKind::Lambda { parameters, body } => parameters
                .get(1)
                .is_some_and(|value| Self::expression_reads(self.source, *body, *value)),
            source::ExprKind::Operator(function) => self
                .source
                .symbol(*function)
                .signature
                .as_ref()
                .and_then(|signature| signature.parameters.get(1))
                .is_some_and(|value| Self::function_reads(self.source, *function, *value)),
            _ => false,
        }
    }

    pub(super) fn recursive_list_fold(
        &mut self,
        values: TlaId,
        op: TlaId,
        base: TlaId,
        accumulator_type: ValueType,
    ) -> TlaId {
        if matches!(self.module.expressions[op.0].kind, tla::Kind::Lambda { .. }) {
            return self.lambda_free_operator(
                op,
                accumulator_type.clone(),
                |lowering, operator| {
                    lowering.recursive_list_fold(values, operator, base, accumulator_type)
                },
            );
        }
        let length_function = self.node(tla::Kind::Builtin(tla::Builtin::Len));
        let length = self.call_node(length_function, vec![values]);
        let position = self.fresh(ValueType::Int);
        let position_name = self.name(position);
        let zero = self.zero();
        let condition = self.equal(position_name, zero);
        let function = self.special(
            &format!("TaliaListFold_{}", self.module.symbols.len()),
            Some(ValueType::Map(
                Arc::new(ValueType::Int),
                Arc::new(accumulator_type),
            )),
        );
        let one = self.positive_integer(1);
        let previous_position = self.sub(position_name, one);
        let function_name = self.name(function);
        let previous = self.index(function_name, previous_position);
        let element = self.index(values, position_name);
        let next = self.call_node(op, vec![previous, element]);
        let body = self.if_then_else(condition, base, next);
        let zero = self.zero();
        let domain = self.range(zero, length);
        let domain_symbol = self.fresh(ValueType::Set(Arc::new(ValueType::Int)));
        let domain_name = self.name(domain_symbol);
        let function_name = self.name(function);
        let result = self.index(function_name, length);
        let fold = self.node(tla::Kind::LetFunction {
            name: function,
            binder: position,
            domain: domain_name,
            body,
            value: result,
        });
        self.node(tla::Kind::Let {
            bindings: vec![(domain_symbol, domain)],
            value: fold,
        })
    }

    pub(super) fn synthetic_list_fold(
        &mut self,
        values: TlaId,
        op: TlaId,
        base: TlaId,
        ty: ValueType,
        op_type: ValueType,
        base_type: ValueType,
    ) -> TlaId {
        let existing = self
            .module
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == "TaliaListComprehensionFold")
            .map(SymbolId);
        let function = if let Some(function) = existing {
            function
        } else {
            let function = self.special("TaliaListComprehensionFold", None);
            let values_parameter = self.fresh(ty.clone());
            let op_parameter = self.fresh(op_type);
            let base_parameter = self.fresh(base_type.clone());
            let parameters = vec![values_parameter, op_parameter, base_parameter];
            self.module.symbols[function.0].signature = Some(source::Signature {
                parameters: parameters.clone(),
                result: base_type.clone(),
                effect: source::Effect::at(source::Level::Constant),
                type_parameters: vec![],
            });
            let values_name = self.name(values_parameter);
            let op_name = self.name(op_parameter);
            let base_name = self.name(base_parameter);
            let body = self.recursive_list_fold(values_name, op_name, base_name, base_type);
            self.define(function, parameters, body, false, false);
            function
        };
        let function = self.name(function);
        self.lambda_free_operator(op, ValueType::Bool, |lowering, operator| {
            lowering.call_node(function, vec![values, operator, base])
        })
    }

    pub(super) fn generated_list_fold(
        &mut self,
        values: TlaId,
        op: TlaId,
        base: TlaId,
        base_type: ValueType,
    ) -> TlaId {
        if self.apalache {
            return self.apalache_fold(tla::Builtin::ApaFoldSeqLeft, op, base, values, base_type);
        }
        self.recursive_list_fold(values, op, base, base_type)
    }

    pub(super) fn generated_set_fold(
        &mut self,
        values: TlaId,
        op: TlaId,
        base: TlaId,
        element_type: ValueType,
        base_type: ValueType,
    ) -> TlaId {
        if self.apalache {
            return self.apalache_fold(tla::Builtin::ApaFoldSet, op, base, values, base_type);
        }
        self.recursive_set_fold(values, op, base, element_type, None, base_type)
    }

    pub(super) fn fold_builtin(
        &mut self,
        id: CoreExprId,
        builtin: source::Builtin,
        arguments: Vec<CoreExprId>,
    ) -> TlaId {
        use source::Builtin as B;
        let definition_body = self.is_fold_definition_body(id, builtin);
        if !self.apalache && !definition_body && builtin != B::FoldFunctionOn {
            let synthetic_list_fold =
                builtin == B::FoldList && self.optional_fold_symbol(builtin).is_none();
            let synthetic_types = synthetic_list_fold.then(|| {
                (
                    self.source.expression(arguments[0]).ty.clone(),
                    self.source.expression(arguments[1]).ty.clone(),
                    self.source.expression(arguments[2]).ty.clone(),
                )
            });
            let arguments = arguments
                .into_iter()
                .map(|argument| self.expression(argument))
                .collect::<Vec<_>>();
            if let Some((list_type, op_type, base_type)) = synthetic_types {
                return self.synthetic_list_fold(
                    arguments[0],
                    arguments[1],
                    arguments[2],
                    list_type,
                    op_type,
                    base_type,
                );
            }
            let function = self.name(self.fold_symbol(builtin));
            let operator_index = match builtin {
                B::FoldFunctionOn => 2,
                B::FoldSet | B::FoldFunction | B::SumBy | B::FoldList => 1,
                _ => unreachable!("non-fold builtin"),
            };
            let operator = arguments[operator_index];
            return self.lambda_free_operator(operator, ValueType::Bool, |lowering, operator| {
                let mut arguments = arguments;
                arguments[operator_index] = operator;
                lowering.call_node(function, arguments)
            });
        }
        let accumulator_type = self.source.expression(id).ty.clone();
        match builtin {
            B::FoldSet => {
                let values = self.expression(arguments[0]);
                let op = self.expression(arguments[1]);
                let base = self.expression(arguments[2]);
                if self.apalache {
                    self.apalache_fold(tla::Builtin::ApaFoldSet, op, base, values, accumulator_type)
                } else {
                    let ValueType::Set(element) = self.source.expression(arguments[0]).ty.clone()
                    else {
                        unreachable!("typed set fold")
                    };
                    self.recursive_set_fold(
                        values,
                        op,
                        base,
                        element.as_ref().clone(),
                        None,
                        accumulator_type,
                    )
                }
            }
            B::FoldFunctionOn => {
                let map = self.expression(arguments[0]);
                let keys = self.expression(arguments[1]);
                let op = self.expression(arguments[2]);
                let base = self.expression(arguments[3]);
                let map_type = self.source.expression(arguments[0]).ty.clone();
                let ValueType::Map(key, value) = &map_type else {
                    unreachable!("typed map fold")
                };
                let key = key.as_ref().clone();
                let checked = !definition_body;
                if checked
                    && !self.apalache
                    && !self.strict_tla
                    && !self.fold_operator_reads_value(arguments[2])
                {
                    let origin = self.source.expression(id).origin.clone();
                    let kind = crate::artifact::Unforced::UnreadArgument;
                    self.module.ledger.unforced.push((kind, origin));
                }
                if self.apalache {
                    let map_op = self.map_fold_operator(map, op, key, accumulator_type.clone());
                    let fold = self.apalache_fold(
                        tla::Builtin::ApaFoldSet,
                        map_op,
                        base,
                        keys,
                        accumulator_type,
                    );
                    if !checked {
                        return fold;
                    }
                    let domain = self.domain(map);
                    let present = self.subset_eq(keys, domain);
                    let message = self.lookup_message();
                    let guard = self.assertion(present, message);
                    self.if_then_else(guard, fold, base)
                } else {
                    let bound =
                        (!matches!(self.module.expressions[map.0].kind, tla::Kind::Name(_)))
                            .then(|| (self.fresh(map_type.clone()), map));
                    let map = bound.map_or(map, |(symbol, _)| self.name(symbol));
                    let fold = self.recursive_set_fold(
                        keys,
                        op,
                        base,
                        key,
                        Some(MapRead {
                            map,
                            checked: checked.then(|| value.as_ref().clone()),
                        }),
                        accumulator_type,
                    );
                    match bound {
                        Some(binding) => self.node(tla::Kind::Let {
                            bindings: vec![binding],
                            value: fold,
                        }),
                        None => fold,
                    }
                }
            }
            B::FoldFunction => {
                let map = self.expression(arguments[0]);
                let op = self.expression(arguments[1]);
                let base = self.expression(arguments[2]);
                let ValueType::Map(key, _) = self.source.expression(arguments[0]).ty.clone() else {
                    unreachable!("typed map fold")
                };
                let keys = self.domain(map);
                if self.apalache {
                    let map_op = self.map_fold_operator(
                        map,
                        op,
                        (key.as_ref().clone()).clone(),
                        accumulator_type.clone(),
                    );
                    self.apalache_fold(
                        tla::Builtin::ApaFoldSet,
                        map_op,
                        base,
                        keys,
                        accumulator_type,
                    )
                } else {
                    self.recursive_set_fold(
                        keys,
                        op,
                        base,
                        key.as_ref().clone(),
                        Some(MapRead { map, checked: None }),
                        accumulator_type,
                    )
                }
            }
            B::SumBy => {
                let values = self.expression(arguments[0]);
                let project = self.expression(arguments[1]);
                let ValueType::Set(value) = self.source.expression(arguments[0]).ty.clone() else {
                    unreachable!("typed sum_by")
                };
                let op = self.sum_by_operator(project, (value.as_ref().clone()).clone());
                let base = self.zero();
                if self.apalache {
                    self.apalache_fold(tla::Builtin::ApaFoldSet, op, base, values, accumulator_type)
                } else {
                    self.recursive_set_fold(
                        values,
                        op,
                        base,
                        value.as_ref().clone(),
                        None,
                        accumulator_type,
                    )
                }
            }
            B::FoldList => {
                let values = self.expression(arguments[0]);
                let op = self.expression(arguments[1]);
                let base = self.expression(arguments[2]);
                if self.apalache {
                    self.apalache_fold(
                        tla::Builtin::ApaFoldSeqLeft,
                        op,
                        base,
                        values,
                        accumulator_type,
                    )
                } else {
                    self.recursive_list_fold(values, op, base, accumulator_type)
                }
            }
            _ => unreachable!("non-fold builtin"),
        }
    }
}
