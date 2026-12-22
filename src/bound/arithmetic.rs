use super::*;
use crate::ast::{DeclKind, Expr, ExprKind as Ast};
#[derive(Clone)]
pub(super) struct Integer {
    negative: bool,
    magnitude: Nat,
}
impl Integer {
    fn parse(text: &str) -> Option<Self> {
        let (negative, digits) = text.strip_prefix('-').map_or((false, text), |s| (true, s));
        Some(
            Self {
                negative,
                magnitude: Nat::parse(digits)?,
            }
            .normalized(),
        )
    }
    fn normalized(mut self) -> Self {
        if self.magnitude.is_zero() {
            self.negative = false;
        }
        self
    }
    fn neg(mut self) -> Self {
        self.negative = !self.negative;
        self.normalized()
    }
    fn add(self, other: Self) -> Self {
        let (negative, magnitude) = if self.negative == other.negative {
            (self.negative, self.magnitude.add(&other.magnitude))
        } else if self.magnitude.cmp(&other.magnitude) == std::cmp::Ordering::Less {
            (other.negative, other.magnitude.sub(&self.magnitude))
        } else {
            (self.negative, self.magnitude.sub(&other.magnitude))
        };
        Self {
            negative,
            magnitude,
        }
        .normalized()
    }
    fn binary(self, op: Binary, rhs: Self) -> Option<Self> {
        Some(match op {
            Binary::Add => self.add(rhs),
            Binary::Sub => self.add(rhs.neg()),
            Binary::Mul => Self {
                negative: self.negative != rhs.negative,
                magnitude: self.magnitude.mul(&rhs.magnitude),
            }
            .normalized(),
            Binary::Pow if !rhs.negative => {
                let odd = rhs.magnitude.div_rem(&Nat::from(2))?.1 == Nat::from(1);
                Self {
                    negative: self.negative && odd,
                    magnitude: self.magnitude.pow(&rhs.magnitude),
                }
                .normalized()
            }
            Binary::Div | Binary::Mod => {
                let (mut quotient, mut rem) = self.magnitude.div_rem(&rhs.magnitude)?;
                if self.negative && !rem.is_zero() {
                    quotient = quotient.add(&Nat::from(1));
                    rem = rhs.magnitude.sub(&rem);
                }
                if op == Binary::Div {
                    Self {
                        negative: self.negative != rhs.negative,
                        magnitude: quotient,
                    }
                    .normalized()
                } else {
                    Self {
                        negative: false,
                        magnitude: rem,
                    }
                }
            }
            _ => return None,
        })
    }
    pub fn inclusive_size(self, high: Self) -> Nat {
        let width = high.add(self.neg()).add(Self::parse("1").unwrap());
        if width.negative {
            Nat::from(0)
        } else {
            width.magnitude
        }
    }
}
pub(super) fn endpoint(
    context: &sizes::Context<'_, '_>,
    id: ExprId,
    depth: usize,
) -> Option<Integer> {
    if depth > 256 {
        return None;
    }
    let recurse = |id| endpoint(context, id, depth + 1);
    match &context.model.expression(id).kind {
        ExprKind::Literal(Literal::Int(n)) => Integer::parse(n),
        ExprKind::Unary(Unary::Neg, value) => Some(recurse(*value)?.neg()),
        ExprKind::Binary(op, a, b) => recurse(*a)?.binary(*op, recurse(*b)?),
        ExprKind::Name(symbol) => {
            if let Some(DefinitionKind::Value(expr)) = context
                .model
                .definitions
                .iter()
                .find(|d| d.symbol == *symbol)
                .map(|d| &d.kind)
            {
                return recurse(*expr);
            }
            context.checked.declarations.iter().find_map(|d| {
                if d.name != context.scenario {
                    return None;
                }
                let DeclKind::Scenario { values, .. } = &d.kind else {
                    return None;
                };
                values
                    .iter()
                    .find(|(name, _)| name == &context.model.symbol(*symbol).source_name)
                    .and_then(|(_, e)| ast_integer(e))
            })
        }
        _ => match context.explorer.bound_constant(context.scenario, id).ok()? {
            crate::explore::Value::Int(n) => Integer::parse(&n.to_string()),
            _ => None,
        },
    }
}
fn ast_integer(expr: &Expr) -> Option<Integer> {
    match &expr.kind {
        Ast::Int(n) => Integer::parse(n),
        Ast::Unary(op, value) if op == "-" => Some(ast_integer(value)?.neg()),
        _ => None,
    }
}
