use crate::{Action, Model, binary, conjoin, current, disjoin};
use tla_syntax::{Expr, token::Op};

#[derive(Clone, Copy, Debug)]
pub struct ValueId(usize);
#[derive(Clone, Copy, Debug)]
pub struct WritesId(usize);
#[derive(Clone, Copy, Debug)]
pub struct ActionsId(usize);
#[derive(Clone, Copy, Debug)]
pub struct ActionId(usize);
#[derive(Clone, Copy, Debug)]
pub struct ValuesId(usize);

#[allow(dead_code, unreachable_patterns, unused_imports)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/rules.rs"));
}

struct Context<'a> {
    model: &'a Model,
    values: Vec<Expr>,
    writes: Vec<Vec<generated::Slot>>,
    alternatives: Vec<Vec<ActionId>>,
    actions: Vec<generated::Action>,
    lists: Vec<Vec<Expr>>,
}
impl Context<'_> {
    fn store(&mut self, expr: Expr) -> ValueId {
        let id = ValueId(self.values.len());
        self.values.push(expr);
        id
    }
    fn source(&mut self, action: &Action) -> ActionId {
        let action = match action {
            Action::Next(values) => {
                let slots = values
                    .iter()
                    .enumerate()
                    .map(|(name, value)| match value {
                        Some(value) => generated::Slot::Assign {
                            name,
                            value: self.store(value.clone()),
                        },
                        None => generated::Slot::Keep { name },
                    })
                    .collect();
                let id = WritesId(self.writes.len());
                self.writes.push(slots);
                generated::Action::Next { writes: id }
            }
            Action::Guard(condition, body) => generated::Action::Guard {
                condition: self.store(condition.clone()),
                body: self.source(body),
            },
            Action::Choice(branches) => {
                let alternatives = branches.iter().map(|branch| self.source(branch)).collect();
                let id = ActionsId(self.alternatives.len());
                self.alternatives.push(alternatives);
                generated::Action::Choice { alternatives: id }
            }
        };
        let id = ActionId(self.actions.len());
        self.actions.push(action);
        id
    }
}

impl generated::Context for Context<'_> {
    fn current(&mut self, name: usize) -> ValueId {
        self.store(current(&self.model.states[name]))
    }
    fn prime(&mut self, value: ValueId) -> ValueId {
        self.store(Expr::Prime(Box::new(self.values[value.0].clone())))
    }
    fn unchanged(&mut self, value: ValueId) -> ValueId {
        self.store(Expr::Unary(
            Op::Unchanged,
            Box::new(self.values[value.0].clone()),
        ))
    }
    fn equal(&mut self, left: ValueId, right: ValueId) -> ValueId {
        self.store(binary(
            Op::Eq,
            self.values[left.0].clone(),
            self.values[right.0].clone(),
        ))
    }
    fn if_then_else(&mut self, condition: ValueId, then: ValueId, otherwise: ValueId) -> ValueId {
        self.store(Expr::If {
            cond: Box::new(self.values[condition.0].clone()),
            then: Box::new(self.values[then.0].clone()),
            otherwise: Box::new(self.values[otherwise.0].clone()),
        })
    }
    fn false_value(&mut self) -> ValueId {
        self.store(Expr::Bool(false))
    }
    fn resolve(&mut self, action: ActionId) -> generated::Action {
        self.actions[action.0].clone()
    }
    fn lower_slots(&mut self, writes: WritesId) -> ValuesId {
        let slots = self.writes[writes.0].clone();
        let values = slots
            .iter()
            .map(|slot| {
                let value = generated::constructor_lower_slot(self, slot);
                self.values[value.0].clone()
            })
            .collect();
        let id = ValuesId(self.lists.len());
        self.lists.push(values);
        id
    }
    fn lower_alternatives(&mut self, alternatives: ActionsId) -> ValuesId {
        let actions = self.alternatives[alternatives.0].clone();
        let values = actions
            .iter()
            .map(|id| {
                let action = self.actions[id.0].clone();
                let value = generated::constructor_lower(self, &action);
                self.values[value.0].clone()
            })
            .collect();
        let id = ValuesId(self.lists.len());
        self.lists.push(values);
        id
    }
    fn conjoin(&mut self, values: ValuesId) -> ValueId {
        self.store(conjoin(self.lists[values.0].clone()))
    }
    fn disjoin(&mut self, values: ValuesId) -> ValueId {
        self.store(disjoin(self.lists[values.0].clone()))
    }
}

pub fn lower(model: &Model, action: &Action) -> Expr {
    let mut context = Context {
        model,
        values: vec![],
        writes: vec![],
        alternatives: vec![],
        actions: vec![],
        lists: vec![],
    };
    let root = context.source(action);
    let action = context.actions[root.0].clone();
    let value = generated::constructor_lower(&mut context, &action);
    context.values[value.0].clone()
}
