use super::*;

impl Lowering<'_> {
    pub(super) fn special_numbers(&mut self, kind: source::ExprKind) -> Option<TlaId> {
        use source::{Binary, Builtin as B, ExprKind as E};
        let result = match kind {
            E::Binary(operation @ (Binary::And | Binary::Or | Binary::Implies), left, right)
                if self.apalache
                    && self.source.expression(left).effect.base <= source::Level::State
                    && self.source.expression(right).effect.base <= source::Level::State =>
            {
                let left = self.expression(left);
                let right = self.expression(right);
                let (value, condition) = match operation {
                    Binary::And => (self.node(tla::Kind::And(vec![left, right])), left),
                    Binary::Or => {
                        let value = self.node(tla::Kind::Or(vec![left, right]));
                        let condition = self.runtime_not(left);
                        (value, condition)
                    }
                    Binary::Implies => (
                        self.node(tla::Kind::Binary(tla::Binary::Implies, left, right)),
                        left,
                    ),
                    _ => unreachable!(),
                };
                self.runtime_guards.insert(value.0, (condition, right));
                value
            }
            E::Binary(operation @ (Binary::Div | Binary::Mod), left, right) if self.apalache => {
                self.apalache_floor_operation(left, right, operation == Binary::Mod)
            }
            E::Builtin(operation @ (B::Div | B::Mod), arguments) if self.apalache => {
                self.apalache_floor_operation(arguments[0], arguments[1], operation == B::Mod)
            }
            E::Binary(Binary::Pow, base, exponent) if self.apalache => {
                self.apalache_power_of(base, exponent)?
            }
            E::Builtin(B::Pow, arguments) if self.apalache => {
                self.apalache_power_of(arguments[0], arguments[1])?
            }
            _ => return None,
        };
        Some(result)
    }

    fn apalache_power_of(&mut self, base: CoreExprId, exponent: CoreExprId) -> Option<TlaId> {
        use source::{ExprKind as E, Literal};
        if let E::Literal(Literal::Int(value)) = &self.source.expression(exponent).kind
            && let Ok(value) = value.parse::<u32>()
        {
            return Some(self.expanded_power(base, value));
        }
        self.apalache_power(base, exponent)
    }
}
