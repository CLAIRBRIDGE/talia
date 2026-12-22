use crate::{Action, Model, binary, conjoin, current, disjoin};
use tla_syntax::{Expr, token::Op};

pub fn lower(model: &Model, action: &Action) -> Expr {
    match action {
        Action::Next(writes) => conjoin(model.states.iter().zip(writes).map(|(name, value)| {
            let variable = current(name);
            match value {
                Some(value) => binary(Op::Eq, Expr::Prime(Box::new(variable)), value.clone()),
                None => Expr::Unary(Op::Unchanged, Box::new(variable)),
            }
        })),
        Action::Guard(condition, body) => Expr::If {
            cond: Box::new(condition.clone()),
            then: Box::new(lower(model, body)),
            otherwise: Box::new(Expr::Bool(false)),
        },
        Action::Choice(alternatives) => {
            disjoin(alternatives.iter().map(|branch| lower(model, branch)))
        }
    }
}
