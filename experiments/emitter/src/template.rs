use crate::{Action, Model};
use askama::Template;

#[derive(Template)]
#[template(path = "next.txt", escape = "none")]
struct Next<'a> {
    writes: Vec<Write<'a>>,
}
struct Write<'a> {
    name: &'a str,
    value: Option<String>,
}

#[derive(Template)]
#[template(path = "guard.txt", escape = "none")]
struct Guard {
    condition: String,
    body: String,
}

#[derive(Template)]
#[template(path = "choice.txt", escape = "none")]
struct Choice {
    alternatives: Vec<String>,
}

pub fn lower(model: &Model, action: &Action) -> String {
    match action {
        Action::Next(values) => Next {
            writes: model
                .states
                .iter()
                .zip(values)
                .map(|(name, value)| Write {
                    name,
                    value: value.as_ref().map(ToString::to_string),
                })
                .collect(),
        }
        .render()
        .unwrap(),
        Action::Guard(condition, body) => Guard {
            condition: condition.to_string(),
            body: lower(model, body),
        }
        .render()
        .unwrap(),
        Action::Choice(branches) => Choice {
            alternatives: branches.iter().map(|branch| lower(model, branch)).collect(),
        }
        .render()
        .unwrap(),
    }
}

#[derive(Template)]
#[template(path = "module.txt", escape = "none")]
struct ModuleText<'a> {
    states: &'a [String],
    initial: String,
    next: String,
}

pub fn module(model: &Model) -> String {
    let wrapper = crate::module(model, tla_syntax::Expr::Bool(false));
    ModuleText {
        states: &model.states,
        initial: wrapper.definition("Init").unwrap().body.to_string(),
        next: lower(model, &model.action),
    }
    .render()
    .unwrap()
}
