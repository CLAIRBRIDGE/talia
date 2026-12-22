extern crate alloc;
pub mod certification;
pub mod document;
pub mod frontend;
pub mod ir;
pub mod isle;
pub mod rust_ast;
pub mod scalar_backend;
pub mod scalar_isle;
pub mod scalar_render;
pub mod template;

use tla_syntax::{Def, Expr, Module, Unit, token::Op};

#[derive(Clone, Debug)]
pub enum Action {
    Next(Vec<Option<Expr>>),
    Guard(Expr, Box<Action>),
    Choice(Vec<Action>),
}

pub struct Model {
    pub states: Vec<String>,
    pub initial: Vec<Expr>,
    pub action: Action,
}

pub fn current(name: &str) -> Expr {
    Expr::Ident(name.into())
}
pub fn binary(operator: Op, left: Expr, right: Expr) -> Expr {
    Expr::Binary(operator, Box::new(left), Box::new(right))
}
pub fn conjoin(values: impl IntoIterator<Item = Expr>) -> Expr {
    values
        .into_iter()
        .reduce(|a, b| binary(Op::And, a, b))
        .unwrap_or(Expr::Bool(true))
}
pub fn disjoin(values: impl IntoIterator<Item = Expr>) -> Expr {
    values
        .into_iter()
        .reduce(|a, b| binary(Op::Or, a, b))
        .unwrap_or(Expr::Bool(false))
}

pub fn module(model: &Model, next: Expr) -> Module {
    let vars = Expr::Tuple(model.states.iter().map(|name| current(name)).collect());
    let init = conjoin(
        model
            .states
            .iter()
            .zip(&model.initial)
            .map(|(name, value)| binary(Op::Eq, current(name), value.clone())),
    );
    let spec = binary(
        Op::And,
        current("Init"),
        Expr::Unary(
            Op::Always,
            Box::new(Expr::ActionBox {
                action: Box::new(current("Next")),
                subscript: Box::new(vars),
            }),
        ),
    );
    Module {
        name: "Model".into(),
        extends: vec!["Integers".into()],
        units: vec![
            Unit::Variables(model.states.clone()),
            definition("Init", init),
            definition("Next", next),
            definition("Spec", spec),
        ],
    }
}
fn definition(name: &str, body: Expr) -> Unit {
    Unit::Def(Def {
        name: name.into(),
        params: vec![],
        body,
        local: false,
    })
}
