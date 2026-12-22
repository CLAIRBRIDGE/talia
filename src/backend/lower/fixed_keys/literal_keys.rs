use super::*;

#[derive(PartialEq)]
enum Closed {
    Int(i128),
    Bool(bool),
    String(String),
    Enum(SymbolId, String),
    Tuple(Vec<Closed>),
    Record(Vec<(String, Closed)>),
    Message(String, Vec<(String, Closed)>),
    Set(Vec<Closed>),
    List(Vec<Closed>),
}

impl KeyProofs {
    pub(in crate::backend::lower) fn closed_keys_differ(
        &self,
        model: &source::Model,
        a: CoreExprId,
        b: CoreExprId,
    ) -> bool {
        match (self.closed(model, a, 16), self.closed(model, b, 16)) {
            (Some(a), Some(b)) => differ(&a, &b),
            _ => false,
        }
    }

    fn closed(&self, model: &source::Model, id: CoreExprId, fuel: usize) -> Option<Closed> {
        use source::{Builtin as B, ExprKind as E, Literal as L, Unary as U};
        let fuel = fuel.checked_sub(1)?;
        let items = |values: &[CoreExprId]| {
            values
                .iter()
                .map(|value| self.closed(model, *value, fuel))
                .collect::<Option<Vec<_>>>()
        };
        let fields = |fields: &[(String, CoreExprId)]| {
            fields
                .iter()
                .map(|(name, value)| Some((name.clone(), self.closed(model, *value, fuel)?)))
                .collect::<Option<Vec<_>>>()
        };
        Some(match &model.expression(id).kind {
            E::Literal(L::Int(value)) => Closed::Int(value.parse().ok()?),
            E::Literal(L::Bool(value)) => Closed::Bool(*value),
            E::Literal(L::String(value)) => Closed::String(value.clone()),
            E::Literal(L::Enum { owner, variant }) => Closed::Enum(*owner, variant.clone()),
            E::Unary(U::Neg, value) => match self.closed(model, *value, fuel)? {
                Closed::Int(value) => Closed::Int(-value),
                _ => return None,
            },
            E::Tuple(values) => Closed::Tuple(items(values)?),
            E::Builtin(B::SetEmpty | B::SetOf, values) => Closed::Set(items(values)?),
            E::Builtin(B::ListEmpty | B::ListOf, values) => Closed::List(items(values)?),
            E::Record(values) => Closed::Record(fields(values)?),
            E::Message {
                constructor,
                fields: values,
            } => Closed::Message(constructor.clone(), fields(values)?),
            E::Name(symbol) => return self.closed(model, self.value(model, *symbol)?, fuel),
            _ => return None,
        })
    }
}

fn differ(a: &Closed, b: &Closed) -> bool {
    match (a, b) {
        (Closed::Int(_), Closed::Int(_))
        | (Closed::Bool(_), Closed::Bool(_))
        | (Closed::String(_), Closed::String(_))
        | (Closed::Enum(..), Closed::Enum(..)) => a != b,
        (Closed::Tuple(a), Closed::Tuple(b)) => {
            a.len() == b.len() && a.iter().zip(b).any(|(a, b)| differ(a, b))
        }
        (Closed::List(a), Closed::List(b)) => {
            a.len() != b.len() || a.iter().zip(b).any(|(a, b)| differ(a, b))
        }
        (Closed::Set(a), Closed::Set(b)) => {
            let outside =
                |a: &[Closed], b: &[Closed]| a.iter().any(|x| b.iter().all(|y| differ(x, y)));
            outside(a, b) || outside(b, a)
        }
        (Closed::Record(a), Closed::Record(b)) => fields_differ(a, b),
        (Closed::Message(x, a), Closed::Message(y, b)) => x != y || fields_differ(a, b),
        _ => false,
    }
}

fn fields_differ(a: &[(String, Closed)], b: &[(String, Closed)]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|(x, y)| x.0 == y.0)
        && a.iter().zip(b).any(|(x, y)| differ(&x.1, &y.1))
}
