use super::*;

impl Lowering<'_> {
    pub(super) fn runtime_same_expression(&self, left: TlaId, right: TlaId) -> bool {
        fn same(
            lowering: &Lowering<'_>,
            left: TlaId,
            right: TlaId,
            seen: &mut std::collections::BTreeSet<(usize, usize)>,
        ) -> bool {
            if left == right {
                return true;
            }
            if !seen.insert((left.0, right.0)) {
                return true;
            }
            let left = &lowering.module.expressions[left.0].kind;
            let right = &lowering.module.expressions[right.0].kind;
            let pairs = |left: &[TlaId], right: &[TlaId], seen: &mut _| {
                left.len() == right.len()
                    && left
                        .iter()
                        .zip(right)
                        .all(|(left, right)| same(lowering, *left, *right, seen))
            };
            match (left, right) {
                (
                    tla::Kind::Literal(tla::Literal::Int(left)),
                    tla::Kind::Literal(tla::Literal::Int(right)),
                )
                | (
                    tla::Kind::Literal(tla::Literal::String(left)),
                    tla::Kind::Literal(tla::Literal::String(right)),
                ) => left == right,
                (
                    tla::Kind::Literal(tla::Literal::Bool(left)),
                    tla::Kind::Literal(tla::Literal::Bool(right)),
                ) => left == right,
                (tla::Kind::Name(left), tla::Kind::Name(right))
                | (tla::Kind::Prime(left), tla::Kind::Prime(right)) => left == right,
                (tla::Kind::Builtin(left), tla::Kind::Builtin(right)) => left == right,
                (tla::Kind::Unary(left_op, left), tla::Kind::Unary(right_op, right)) => {
                    left_op == right_op && same(lowering, *left, *right, seen)
                }
                (
                    tla::Kind::Binary(left_op, left_a, left_b),
                    tla::Kind::Binary(right_op, right_a, right_b),
                ) => {
                    left_op == right_op
                        && same(lowering, *left_a, *right_a, seen)
                        && same(lowering, *left_b, *right_b, seen)
                }
                (tla::Kind::And(left), tla::Kind::And(right))
                | (tla::Kind::Or(left), tla::Kind::Or(right))
                | (tla::Kind::Tuple(left), tla::Kind::Tuple(right))
                | (tla::Kind::Set(left), tla::Kind::Set(right)) => pairs(left, right, seen),
                (
                    tla::Kind::Call(left_function, left_arguments),
                    tla::Kind::Call(right_function, right_arguments),
                ) => {
                    same(lowering, *left_function, *right_function, seen)
                        && pairs(left_arguments, right_arguments, seen)
                }
                (
                    tla::Kind::Index(left_source, left_index),
                    tla::Kind::Index(right_source, right_index),
                ) => {
                    same(lowering, *left_source, *right_source, seen)
                        && same(lowering, *left_index, *right_index, seen)
                }
                (tla::Kind::Field(left, left_field), tla::Kind::Field(right, right_field)) => {
                    left_field == right_field && same(lowering, *left, *right, seen)
                }
                _ => false,
            }
        }
        same(self, left, right, &mut std::collections::BTreeSet::new())
    }

    pub(super) fn runtime_complements(&self, left: TlaId, right: TlaId) -> bool {
        let left_kind = &self.module.expressions[left.0].kind;
        let right_kind = &self.module.expressions[right.0].kind;
        if let tla::Kind::Unary(tla::Unary::Not, value) = left_kind
            && self.runtime_same_expression(*value, right)
        {
            return true;
        }
        if let tla::Kind::Unary(tla::Unary::Not, value) = right_kind
            && self.runtime_same_expression(left, *value)
        {
            return true;
        }
        let (
            tla::Kind::Binary(left_op, left_a, left_b),
            tla::Kind::Binary(right_op, right_a, right_b),
        ) = (left_kind, right_kind)
        else {
            return false;
        };
        let complementary = matches!(
            (left_op, right_op),
            (tla::Binary::Equal, tla::Binary::NotEqual)
                | (tla::Binary::NotEqual, tla::Binary::Equal)
                | (tla::Binary::In, tla::Binary::NotIn)
                | (tla::Binary::NotIn, tla::Binary::In)
                | (tla::Binary::Less, tla::Binary::GreaterEqual)
                | (tla::Binary::GreaterEqual, tla::Binary::Less)
                | (tla::Binary::LessEqual, tla::Binary::Greater)
                | (tla::Binary::Greater, tla::Binary::LessEqual)
        );
        complementary
            && self.runtime_same_expression(*left_a, *right_a)
            && self.runtime_same_expression(*left_b, *right_b)
    }

    pub(super) fn runtime_bool(&self, value: TlaId) -> Option<bool> {
        match self.module.expressions[value.0].kind {
            tla::Kind::Literal(tla::Literal::Bool(value)) => Some(value),
            tla::Kind::Binary(operator, left, right) => {
                let left = self.runtime_int(left)?;
                let right = self.runtime_int(right)?;
                match operator {
                    tla::Binary::Equal => Some(left == right),
                    tla::Binary::NotEqual => Some(left != right),
                    tla::Binary::Less => Some(left < right),
                    tla::Binary::Greater => Some(left > right),
                    tla::Binary::LessEqual => Some(left <= right),
                    tla::Binary::GreaterEqual => Some(left >= right),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn runtime_int(&self, value: TlaId) -> Option<i128> {
        match &self.module.expressions[value.0].kind {
            tla::Kind::Literal(tla::Literal::Int(value)) => value.parse().ok(),
            tla::Kind::Unary(tla::Unary::Neg, value) => self.runtime_int(*value)?.checked_neg(),
            tla::Kind::Binary(operator, left, right) => {
                let left = self.runtime_int(*left)?;
                let right = self.runtime_int(*right)?;
                match operator {
                    tla::Binary::Add => left.checked_add(right),
                    tla::Binary::Sub => left.checked_sub(right),
                    tla::Binary::Mul => left.checked_mul(right),
                    tla::Binary::Div if right != 0 => left.checked_div(right),
                    tla::Binary::Mod if right != 0 => left.checked_rem(right),
                    tla::Binary::Pow if (0..=u32::MAX as i128).contains(&right) => {
                        left.checked_pow(right as u32)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn runtime_not(&mut self, value: TlaId) -> TlaId {
        if let Some(value) = self.runtime_bool(value) {
            return if value {
                self.falsehood()
            } else {
                self.truth()
            };
        }
        match self.module.expressions[value.0].kind.clone() {
            tla::Kind::Unary(tla::Unary::Not, value) => value,
            tla::Kind::Binary(operator, left, right) => {
                let opposite = match operator {
                    tla::Binary::Equal => Some(tla::Binary::NotEqual),
                    tla::Binary::NotEqual => Some(tla::Binary::Equal),
                    tla::Binary::In => Some(tla::Binary::NotIn),
                    tla::Binary::NotIn => Some(tla::Binary::In),
                    tla::Binary::Less => Some(tla::Binary::GreaterEqual),
                    tla::Binary::GreaterEqual => Some(tla::Binary::Less),
                    tla::Binary::LessEqual => Some(tla::Binary::Greater),
                    tla::Binary::Greater => Some(tla::Binary::LessEqual),
                    _ => None,
                };
                if let Some(opposite) = opposite {
                    return self.node(tla::Kind::Binary(opposite, left, right));
                }
                self.not(value)
            }
            _ => self.not(value),
        }
    }

    pub(super) fn runtime_and(&mut self, left: TlaId, right: TlaId) -> TlaId {
        match (self.runtime_bool(left), self.runtime_bool(right)) {
            (Some(false), _) | (_, Some(false)) => return self.falsehood(),
            (Some(true), _) => return right,
            (_, Some(true)) => return left,
            _ => {}
        }
        if self.runtime_same_expression(left, right) {
            return left;
        }
        if self.runtime_complements(left, right) {
            return self.falsehood();
        }
        self.and(left, right)
    }
}
