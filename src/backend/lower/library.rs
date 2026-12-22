use super::*;
use std::sync::Arc;

impl Lowering<'_> {
    pub(super) fn library_builtin(
        &mut self,
        id: CoreExprId,
        builtin: source::Builtin,
        arguments: Vec<CoreExprId>,
    ) -> TlaId {
        use source::Builtin as B;
        match builtin {
            B::MapSumOn => {
                let map = self.expression(arguments[0]);
                let keys = self.expression(arguments[1]);
                if self.apalache {
                    return self.apalache_map_sum(arguments[0], map, keys);
                }
                let plus = self.node(tla::Kind::Builtin(tla::Builtin::Plus));
                let zero = self.zero();
                let fold = self.node(tla::Kind::Builtin(tla::Builtin::FoldFunctionOnSet));
                let sum = self.call_node(fold, vec![plus, zero, map, keys]);
                let domain = self.domain(map);
                let present = self.subset_eq(keys, domain);
                let message = self.lookup_message();
                let guard = self.assertion(present, message);
                let zero = self.zero();
                self.if_then_else(guard, sum, zero)
            }
            B::MapToList => {
                let map = self.expression(arguments[0]);
                let length = self.expression(arguments[1]);
                let ValueType::Map(_, _) = self.source.expression(arguments[0]).ty.clone() else {
                    unreachable!("typed map-to-list")
                };
                let binder = self.fresh(ValueType::Int);
                let one = self.positive_integer(1);
                let domain = self.range(one, length);
                let index = self.name(binder);
                let one = self.positive_integer(1);
                let index = self.sub(index, one);
                let value = self.index(map, index);
                if self.apalache {
                    let project = self.node(tla::Kind::Lambda {
                        parameters: vec![binder],
                        body: value,
                    });
                    let function = self.node(tla::Kind::Builtin(tla::Builtin::MkSeq));
                    return self.call_node(function, vec![length, project]);
                }
                self.map(binder, domain, value)
            }
            B::BitAnd | B::BitXor => {
                let left = self.expression(arguments[0]);
                let right = self.expression(arguments[1]);
                self.bitwise_builtin(left, right, builtin == B::BitXor)
            }
            B::IntDiv => {
                let numerator = self.expression(arguments[0]);
                let denominator = self.expression(arguments[1]);
                self.divide(numerator, denominator)
            }
            B::CommonPowerOfTwo => {
                let left = self.expression(arguments[0]);
                let right = self.expression(arguments[1]);
                self.common_power_of_two(left, right)
            }
            B::IsPowerOfTwo => {
                let value = self.expression(arguments[0]);
                self.is_power_of_two(value)
            }
            B::MapEmpty => {
                let ValueType::Map(key, value) = self.source.expression(id).ty.clone() else {
                    unreachable!("typed empty map")
                };
                self.empty_map(&key, &value)
            }
            B::MapInverse => {
                let map = self.expression(arguments[0]);
                let ValueType::Map(key_type, value_type) =
                    self.source.expression(arguments[0]).ty.clone()
                else {
                    unreachable!("typed map inverse")
                };
                let keys = self.domain(map);
                if self.apalache {
                    let accumulator_type = ValueType::Map(
                        Arc::new((*value_type).clone()),
                        Arc::new((*key_type).clone()),
                    );
                    let accumulator = self.fresh(accumulator_type.clone());
                    let key = self.fresh((*key_type).clone());
                    let accumulator_name = self.name(accumulator);
                    let key_name = self.name(key);
                    let mapped = self.index(map, key_name);
                    let binder = self.fresh((*value_type).clone());
                    let inserted = generated::constructor_insert(
                        self,
                        binder,
                        accumulator_name,
                        mapped,
                        key_name,
                    );
                    let operation = self.node(tla::Kind::Lambda {
                        parameters: vec![accumulator, key],
                        body: inserted,
                    });
                    let base = self.empty_map(&value_type, &key_type);
                    return self.apalache_fold(
                        tla::Builtin::ApaFoldSet,
                        operation,
                        base,
                        keys,
                        accumulator_type,
                    );
                }
                let key = self.fresh((*key_type).clone());
                let key_name = self.name(key);
                let mapped = self.index(map, key_name);
                let values = self.set_map(key, keys, mapped);
                let value = self.fresh((*value_type).clone());
                let candidate = self.fresh((*key_type).clone());
                let candidate_name = self.name(candidate);
                let candidate_value = self.index(map, candidate_name);
                let value_name = self.name(value);
                let predicate = self.equal(candidate_value, value_name);
                let selected = self.node(tla::Kind::Choose {
                    binder: candidate,
                    domain: keys,
                    predicate,
                });
                self.map(value, values, selected)
            }
            B::BagSum => {
                let map = self.expression(arguments[0]);
                let keys = self.domain(map);
                let accumulator = self.fresh(ValueType::Int);
                let key = self.fresh(ValueType::Int);
                let accumulator_name = self.name(accumulator);
                let key_name = self.name(key);
                let count = self.index(map, key_name);
                let weighted = self.mul(key_name, count);
                let body = self.add(accumulator_name, weighted);
                let operation = self.node(tla::Kind::Lambda {
                    parameters: vec![accumulator, key],
                    body,
                });
                let base = self.zero();
                if self.apalache {
                    self.apalache_fold(
                        tla::Builtin::ApaFoldSet,
                        operation,
                        base,
                        keys,
                        ValueType::Int,
                    )
                } else {
                    let function = self.name(self.fold_symbol(B::FoldSet));
                    self.lambda_free_operator(operation, ValueType::Int, |lowering, operator| {
                        lowering.call_node(function, vec![keys, operator, base])
                    })
                }
            }
            _ => unreachable!("non-library builtin at {id:?}"),
        }
    }
}
