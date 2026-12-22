use super::*;

#[derive(Clone, Copy, Default)]
pub(super) struct Bounds {
    pub min: Option<i128>,
    pub max: Option<i128>,
}

impl Bounds {
    pub(super) fn exact(self) -> Option<i128> {
        self.min.filter(|value| Some(*value) == self.max)
    }
    fn literal(value: i128) -> Self {
        Self {
            min: Some(value),
            max: Some(value),
        }
    }
}

impl KeyProofs {
    pub(super) fn integer(&self, model: &source::Model, id: CoreExprId, fuel: usize) -> Bounds {
        use source::{Binary as B, ExprKind as E, Literal as L, Unary as U};
        if fuel == 0 {
            return Bounds::default();
        }
        let fuel = fuel - 1;
        let unknown = Bounds::default();
        match &model.expression(id).kind {
            E::Literal(L::Int(value)) => {
                value.parse().ok().map(Bounds::literal).unwrap_or_default()
            }
            E::Name(symbol) => {
                if let Some(value) = self.value(model, *symbol) {
                    self.integer(model, value, fuel)
                } else {
                    self.bounds.get(symbol).copied().unwrap_or_default()
                }
            }
            E::Unary(U::Neg, value) => {
                let value = self.integer(model, *value, fuel);
                Bounds {
                    min: value.max.and_then(i128::checked_neg),
                    max: value.min.and_then(i128::checked_neg),
                }
            }
            E::Binary(op @ (B::Add | B::Sub), left, right) => {
                let left = self.integer(model, *left, fuel);
                let right = self.integer(model, *right, fuel);
                let combine = |a: Option<i128>, b: Option<i128>| {
                    a.zip(b).and_then(|(a, b)| {
                        if *op == B::Add {
                            a.checked_add(b)
                        } else {
                            a.checked_sub(b)
                        }
                    })
                };
                if *op == B::Add {
                    Bounds {
                        min: combine(left.min, right.min),
                        max: combine(left.max, right.max),
                    }
                } else {
                    Bounds {
                        min: combine(left.min, right.max),
                        max: combine(left.max, right.min),
                    }
                }
            }
            _ => unknown,
        }
    }

    pub(super) fn assumption(&mut self, model: &source::Model, id: CoreExprId) {
        use source::{Binary as B, ExprKind as E, Literal as L};
        let E::Binary(op, left, right) = &model.expression(id).kind else {
            return;
        };
        if *op == B::And {
            self.assumption(model, *left);
            self.assumption(model, *right);
            return;
        }
        let (symbol, value, op) = match (
            &model.expression(*left).kind,
            &model.expression(*right).kind,
        ) {
            (E::Name(symbol), E::Literal(L::Int(value))) => (*symbol, value, *op),
            (E::Literal(L::Int(value)), E::Name(symbol)) => {
                let reversed = match op {
                    B::Less => B::Greater,
                    B::LessEqual => B::GreaterEqual,
                    B::Greater => B::Less,
                    B::GreaterEqual => B::LessEqual,
                    B::Equal => B::Equal,
                    _ => return,
                };
                (*symbol, value, reversed)
            }
            _ => return,
        };
        if model.symbol(symbol).kind != source::SymbolKind::Parameter {
            return;
        }
        let Ok(value) = value.parse::<i128>() else {
            return;
        };
        let bounds = self.bounds.entry(symbol).or_default();
        let lower = match op {
            B::GreaterEqual | B::Equal => Some(value),
            B::Greater => value.checked_add(1),
            _ => None,
        };
        let upper = match op {
            B::LessEqual | B::Equal => Some(value),
            B::Less => value.checked_sub(1),
            _ => None,
        };
        if let Some(lower) = lower {
            bounds.min = Some(bounds.min.map_or(lower, |old| old.max(lower)));
        }
        if let Some(upper) = upper {
            bounds.max = Some(bounds.max.map_or(upper, |old| old.min(upper)));
        }
    }
}
