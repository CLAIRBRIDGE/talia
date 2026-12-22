use super::*;

impl Lowering<'_> {
    pub(super) fn positive_integer(&mut self, value: i64) -> TlaId {
        debug_assert!(value >= 0);
        self.node(tla::Kind::Literal(tla::Literal::Int(value.to_string())))
    }

    pub(super) fn powers_of_two(&mut self) -> TlaId {
        let powers = (0..31)
            .map(|shift| self.positive_integer(1_i64 << shift))
            .collect();
        self.node(tla::Kind::Set(powers))
    }

    pub(super) fn powers_of_two_list(&mut self) -> TlaId {
        let powers = (0..31)
            .map(|shift| self.positive_integer(1_i64 << shift))
            .collect();
        self.node(tla::Kind::Tuple(powers))
    }

    pub(super) fn bit_at(&mut self, value: TlaId, power: TlaId) -> TlaId {
        let quotient = self.divide(value, power);
        let two = self.positive_integer(2);
        self.modulo(quotient, two)
    }

    pub(super) fn bitwise_builtin(&mut self, left: TlaId, right: TlaId, xor: bool) -> TlaId {
        let powers = self.powers_of_two_list();
        let total = self.fresh(ValueType::Int);
        let power = self.fresh(ValueType::Int);
        let total_name = self.name(total);
        let power_name = self.name(power);
        let left_bit = self.bit_at(left, power_name);
        let right_bit = self.bit_at(right, power_name);
        let bit = if xor {
            let sum = self.add(left_bit, right_bit);
            let two = self.positive_integer(2);
            self.modulo(sum, two)
        } else {
            self.mul(left_bit, right_bit)
        };
        let contribution = self.mul(bit, power_name);
        let body = self.add(total_name, contribution);
        let operation = self.node(tla::Kind::Lambda {
            parameters: vec![total, power],
            body,
        });
        let base = self.zero();
        if self.apalache {
            self.apalache_fold(
                tla::Builtin::ApaFoldSeqLeft,
                operation,
                base,
                powers,
                ValueType::Int,
            )
        } else {
            self.recursive_list_fold(powers, operation, base, ValueType::Int)
        }
    }

    fn recursive_common_power_of_two(&mut self, left: TlaId, right: TlaId) -> TlaId {
        let helper = self.special(
            &format!("TaliaCommonPower_{}", self.module.symbols.len()),
            None,
        );
        let n = self.fresh(ValueType::Int);
        let d = self.fresh(ValueType::Int);
        let steps = self.fresh(ValueType::Int);
        let parameters = vec![n, d, steps];
        self.annotate_local_operator(helper, &parameters, ValueType::Int);
        self.module.recursive.insert(helper);
        let (n_name, d_name, steps_name) = (self.name(n), self.name(d), self.name(steps));
        let two = self.positive_integer(2);
        let zero = self.zero();
        let more = self.greater(steps_name, zero);
        let n_remainder = self.modulo(n_name, two);
        let n_even = self.equal(n_remainder, zero);
        let d_remainder = self.modulo(d_name, two);
        let d_even = self.equal(d_remainder, zero);
        let both_even = self.and(n_even, d_even);
        let condition = self.and(more, both_even);
        let n_half = self.divide(n_name, two);
        let d_half = self.divide(d_name, two);
        let one = self.positive_integer(1);
        let fewer = self.sub(steps_name, one);
        let function = self.name(helper);
        let rest = self.call_node(function, vec![n_half, d_half, fewer]);
        let doubled = self.mul(two, rest);
        let body = self.if_then_else(condition, doubled, one);
        let function = self.name(helper);
        let limit = self.positive_integer(30);
        let value = self.call_node(function, vec![left, right, limit]);
        self.node(tla::Kind::LetOperator {
            name: helper,
            parameters,
            body,
            value,
        })
    }

    pub(super) fn common_power_of_two(&mut self, left: TlaId, right: TlaId) -> TlaId {
        if !self.apalache {
            return self.recursive_common_power_of_two(left, right);
        }
        let n = self.fresh(ValueType::Int);
        let d = self.fresh(ValueType::Int);
        let n_name = self.name(n);
        let d_name = self.name(d);
        let value = self.common_power_tree(n_name, d_name, 0, 30);
        self.node(tla::Kind::Let {
            bindings: vec![(n, left), (d, right)],
            value,
        })
    }

    fn common_power_tree(&mut self, left: TlaId, right: TlaId, low: u32, high: u32) -> TlaId {
        if low == high {
            return self.positive_integer(1_i64 << low);
        }
        let mid = (low + high).div_ceil(2);
        let power = self.positive_integer(1_i64 << mid);
        let left_remainder = self.modulo(left, power);
        let right_remainder = self.modulo(right, power);
        let zero = self.zero();
        let left_divides = self.equal(left_remainder, zero);
        let right_divides = self.equal(right_remainder, zero);
        let divides = self.and(right_divides, left_divides);
        let larger = self.common_power_tree(left, right, mid, high);
        let smaller = self.common_power_tree(left, right, low, mid - 1);
        self.if_then_else(divides, larger, smaller)
    }

    pub(super) fn is_power_of_two(&mut self, value: TlaId) -> TlaId {
        if self.apalache {
            let powers = self.powers_of_two();
            return self.contains(value, powers);
        }
        let symbol = match self.powers_of_two_constant {
            Some(symbol) => symbol,
            None => {
                let symbol = self.special(
                    "TaliaPowersOfTwo",
                    Some(ValueType::Set(std::sync::Arc::new(ValueType::Int))),
                );
                let powers = self.powers_of_two();
                self.define(symbol, vec![], powers, false, false);
                self.powers_of_two_constant = Some(symbol);
                symbol
            }
        };
        let powers = self.name(symbol);
        self.contains(value, powers)
    }
}
