use super::*;

impl Lowering<'_> {
    pub(super) fn expression(&mut self, id: CoreExprId) -> TlaId {
        crate::stack::maybe_grow(|| self.expression_inner(id))
    }

    pub(super) fn expression_inner(&mut self, id: CoreExprId) -> TlaId {
        if let Some(value) = self.expressions[id.0] {
            return value;
        }
        let saved = self.origin.clone();
        self.origin = self.source.expression(id).origin.clone();
        if let source::ExprKind::Name(symbol) = self.source.expression(id).kind
            && let Some(action) = self.step_actions.get(&symbol).copied()
        {
            let result = self.name(action);
            self.expressions[id.0] = Some(result);
            self.origin = saved;
            return result;
        }
        if !self.apalache
            && self.tla_passes.membership
            && self.proofs_on()
            && let Some(result) = self.membership(id)
        {
            self.expressions[id.0] = Some(result);
            self.origin = saved;
            return result;
        }
        if let Some(result) = self.special_expression(id) {
            self.expressions[id.0] = Some(result);
            self.origin = saved;
            return result;
        }
        let source = self.expression_pattern(id);
        let result = generated::constructor_lower_expr(self, &source);
        self.expressions[id.0] = Some(result);
        self.origin = saved;
        result
    }

    pub(super) fn expression_pattern(&mut self, id: CoreExprId) -> generated::Expr {
        use generated::Expr as G;
        use source::{Binary as B, Builtin as F, ExprKind as E, Literal as L, Unary as U};
        match self.source.expression(id).kind.clone() {
            E::Literal(L::Int(value)) => G::Integer {
                value: self.text(value),
            },
            E::Literal(L::Bool(true)) => G::True,
            E::Literal(L::Bool(false)) => G::False,
            E::Literal(L::String(value)) => G::String {
                value: self.text(value),
            },
            E::Literal(L::Enum { owner, variant }) => G::Enumeration {
                owner,
                variant: self.text(variant),
            },
            E::Name(symbol) => G::Name { symbol },
            E::Operator(_) | E::Lambda { .. } | E::Apply(..) => {
                unreachable!("higher-order expressions use special lowering")
            }
            E::Prime(_) | E::After(_) => unreachable!("special primed expression lowering"),
            E::Unreachable(_) => unreachable!("special unreachable lowering"),
            E::Unary(op, value) => match op {
                U::Not => G::Not { value },
                U::Neg => G::Neg { value },
                U::Always => G::Always { value },
                U::Eventually => G::Eventually { value },
            },
            E::Binary(op, left, right) => match op {
                B::Add => G::Add { left, right },
                B::Sub => G::Sub { left, right },
                B::Mul => G::Mul { left, right },
                B::Div => G::Div { left, right },
                B::Mod => G::Mod { left, right },
                B::Pow => G::Pow { left, right },
                B::Less => G::Less { left, right },
                B::Greater => G::Greater { left, right },
                B::LessEqual => G::LessEqual { left, right },
                B::GreaterEqual => G::GreaterEqual { left, right },
                B::Equal => G::Equal { left, right },
                B::NotEqual => G::NotEqual { left, right },
                B::Equivalent => G::Equivalent { left, right },
                B::And => G::And { left, right },
                B::Or => G::Or { left, right },
                B::Implies => G::Implies { left, right },
                B::Range => G::Range { left, right },
            },
            E::Call(symbol, args) => G::Call {
                symbol,
                args: self.args(args),
            },
            E::Index(map, key) => G::Index { map, key },
            E::Field(..)
            | E::Record(..)
            | E::Message { .. }
            | E::RecordUpdate { .. }
            | E::MapLiteral(..)
            | E::MapUpdate { .. } => {
                unreachable!("special expression lowering")
            }
            E::Tuple(..) | E::Position(..) | E::Map { .. } | E::SetFilter { .. } => {
                unreachable!("special expression lowering")
            }
            E::SetMap { .. } => unreachable!("special set image lowering"),
            E::Quant {
                universal,
                binder,
                domain,
                value,
            } => {
                if universal {
                    G::All {
                        binder,
                        domain,
                        value,
                    }
                } else {
                    G::Any {
                        binder,
                        domain,
                        value,
                    }
                }
            }
            E::Case { value, arms } => {
                let id = ArmsId(self.arms.len());
                self.arms.push(arms);
                G::Case { value, arms: id }
            }
            E::Builtin(b, args) => match b {
                F::Min => G::Min {
                    left: args[0],
                    right: args[1],
                },
                F::Max => G::Max {
                    left: args[0],
                    right: args[1],
                },
                F::Abs => G::Abs { value: args[0] },
                F::Div => G::Div {
                    left: args[0],
                    right: args[1],
                },
                F::Mod => G::Mod {
                    left: args[0],
                    right: args[1],
                },
                F::Pow => G::Pow {
                    left: args[0],
                    right: args[1],
                },
                F::Range => G::Range {
                    left: args[0],
                    right: args[1],
                },
                F::SetEmpty | F::SetOf => G::Set {
                    args: self.args(args),
                },
                F::SetInsert => G::SetInsert {
                    set: args[0],
                    value: args[1],
                },
                F::SetContains => G::Contains {
                    set: args[0],
                    value: args[1],
                },
                F::SetIsEmpty => G::IsEmpty { set: args[0] },
                F::SetUnion => G::SetUnion {
                    left: args[0],
                    right: args[1],
                },
                F::SetIntersect => G::SetIntersect {
                    left: args[0],
                    right: args[1],
                },
                F::SetDifference => G::SetDifference {
                    left: args[0],
                    right: args[1],
                },
                F::SetRemove => G::SetRemove {
                    set: args[0],
                    value: args[1],
                },
                F::SetIsSubset => G::SetIsSubset {
                    left: args[0],
                    right: args[1],
                },
                F::SetSize => G::SetSize { set: args[0] },
                F::SetSubsets => G::SetSubsets { set: args[0] },
                F::SetToList | F::SetMax | F::SetMin => {
                    unreachable!("special ordered collection lowering")
                }
                F::SetPick => {
                    let filter = self.source.expression(args[0]).kind.clone();
                    match filter {
                        E::SetFilter { binders, predicate } if binders.len() == 1 => {
                            let (binder, set) = binders[0];
                            G::PickWhere {
                                binder,
                                set,
                                predicate,
                            }
                        }
                        _ => {
                            let ValueType::Set(element) =
                                self.source.expression(args[0]).ty.clone()
                            else {
                                unreachable!("typed pick source")
                            };
                            let binder = self.fresh(element.as_ref().clone());
                            G::PickAny {
                                binder,
                                set: args[0],
                            }
                        }
                    }
                }
                F::ChoiceGuard => unreachable!("special enabled-choice lowering"),
                F::MapKeys => G::Keys { map: args[0] },
                F::MapInsert => {
                    let ValueType::Map(key, _) = self.source.expression(args[0]).ty.clone() else {
                        unreachable!()
                    };
                    let binder = self.fresh(key.as_ref().clone());
                    G::Insert {
                        binder,
                        map: args[0],
                        key: args[1],
                        value: args[2],
                    }
                }
                F::ListEmpty
                | F::ListOf
                | F::ListAppend
                | F::ListConcat
                | F::ListFirst
                | F::ListRest
                | F::ListLength
                | F::ListIsEmpty
                | F::ListContains
                | F::ListFilter
                | F::ListMap
                | F::ListIsPrefix
                | F::ListIsStrictPrefix
                | F::ListRemoveAt
                | F::ListRemoveAll
                | F::ListLongestCommonPrefix
                | F::ListToSet
                | F::ListIndexOf
                | F::ListRotate
                | F::ListRotations
                | F::ListLexLeq
                | F::ListPermutations
                | F::ListBounded
                | F::ListMax
                | F::ListMin
                | F::ListIndex
                | F::ListSlice => unreachable!("special list lowering"),
                F::MapContains | F::MapSize => unreachable!("special map lowering"),
                F::FoldSet | F::FoldFunctionOn | F::FoldFunction | F::SumBy | F::FoldList => {
                    unreachable!("special fold lowering")
                }
                F::MapSumOn
                | F::MapToList
                | F::BitAnd
                | F::BitXor
                | F::IntDiv
                | F::CommonPowerOfTwo
                | F::IsPowerOfTwo
                | F::MapEmpty
                | F::MapInverse
                | F::BagSum => unreachable!("special library lowering"),
            },
        }
    }

    pub(super) fn expanded_power(&mut self, base: CoreExprId, mut exponent: u32) -> TlaId {
        let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
        if exponent == 0 {
            let base = self.expression(base);
            let zero = self.node(tla::Kind::Literal(tla::Literal::Int("0".into())));
            let defined = self.node(tla::Kind::Binary(tla::Binary::NotEqual, base, zero));
            let message = self.message("0 ^ 0 is undefined");
            let assertion = self.assertion(defined, message);
            return self.if_then_else(assertion, one, zero);
        }
        let mut result = one;
        let base = self.expression(base);
        let base_name = self.fresh(ValueType::Int);
        let mut bindings = vec![(base_name, base)];
        let mut factor = self.name(base_name);
        while exponent > 0 {
            if exponent & 1 == 1 {
                result = self.node(tla::Kind::Binary(tla::Binary::Mul, result, factor));
            }
            exponent >>= 1;
            if exponent > 0 {
                let square = self.node(tla::Kind::Binary(tla::Binary::Mul, factor, factor));
                let name = self.fresh(ValueType::Int);
                bindings.push((name, square));
                factor = self.name(name);
            }
        }
        self.node(tla::Kind::Let {
            bindings,
            value: result,
        })
    }

    pub(super) fn apalache_power(
        &mut self,
        base: CoreExprId,
        exponent: CoreExprId,
    ) -> Option<TlaId> {
        let exponent = self.expression(exponent);
        if matches!(self.runtime_int(exponent), Some(value) if value >= 0) {
            return None;
        }
        let base = self.expression(base);
        let zero = self.zero();
        let negative = self.less(exponent, zero);
        let nonnegative = self.not(negative);
        let message = self.message("power requires a non-negative exponent");
        let checked = self.assertion(nonnegative, message);
        let base_zero = self.equal(base, zero);
        let exponent_zero = self.equal(exponent, zero);
        let base_nonzero = self.not(base_zero);
        let exponent_nonzero = self.not(exponent_zero);
        let defined = self.or(base_nonzero, exponent_nonzero);
        let message = self.message("0 ^ 0 is undefined");
        let defined = self.assertion(defined, message);
        let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
        let exponent = self.if_then_else(nonnegative, exponent, one);
        let power = self.node(tla::Kind::Binary(tla::Binary::Pow, base, exponent));
        let value = self.if_then_else(defined, power, zero);
        Some(self.if_then_else(checked, value, zero))
    }

    pub(super) fn apalache_floor_operation(
        &mut self,
        dividend: CoreExprId,
        divisor: CoreExprId,
        modulo: bool,
    ) -> TlaId {
        let dividend = self.expression(dividend);
        let divisor = self.expression(divisor);
        let zero = self.node(tla::Kind::Literal(tla::Literal::Int("0".into())));
        let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
        let positive = self.node(tla::Kind::Binary(tla::Binary::Greater, divisor, zero));
        let message = if modulo {
            self.message("modulo requires a positive divisor")
        } else {
            self.message("division requires a positive divisor")
        };
        let checked = self.assertion(positive, message);
        let divisor = if !matches!(self.runtime_int(divisor), Some(value) if value > 0) {
            self.if_then_else(positive, divisor, one)
        } else {
            divisor
        };

        let nonnegative = self.node(tla::Kind::Binary(tla::Binary::GreaterEqual, dividend, zero));
        let positive_quotient = self.node(tla::Kind::Binary(tla::Binary::Div, dividend, divisor));
        let negated = self.node(tla::Kind::Unary(tla::Unary::Neg, dividend));
        let adjustment = self.node(tla::Kind::Binary(tla::Binary::Sub, divisor, one));
        let numerator = self.node(tla::Kind::Binary(tla::Binary::Add, negated, adjustment));
        let magnitude = self.node(tla::Kind::Binary(tla::Binary::Div, numerator, divisor));
        let negative_quotient = self.node(tla::Kind::Unary(tla::Unary::Neg, magnitude));
        let quotient = self.node(tla::Kind::If {
            condition: nonnegative,
            yes: positive_quotient,
            no: negative_quotient,
        });
        let value = if modulo {
            let product = self.node(tla::Kind::Binary(tla::Binary::Mul, divisor, quotient));
            self.node(tla::Kind::Binary(tla::Binary::Sub, dividend, product))
        } else {
            quotient
        };
        self.node(tla::Kind::If {
            condition: checked,
            yes: value,
            no: zero,
        })
    }
}
