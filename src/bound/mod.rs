mod arithmetic;
mod capacities;
mod integer;
mod sizes;
use crate::{artifact::Job, backend::core::*, check::Checked, explore::Explorer};
use integer::Nat;
use serde::Serialize;
use std::collections::BTreeSet;

#[derive(Clone, Debug, Serialize)]
pub struct Bound {
    pub format: &'static str,
    pub scenario: Option<String>,
    pub at_most: Option<String>,
    pub unbounded_by: Vec<Unbounded>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Unbounded {
    pub state: String,
    #[serde(rename = "type")]
    pub type_name: String,
    pub source: Location,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Location {
    pub line: usize,
    pub column: usize,
}
impl Bound {
    pub fn human(&self) -> String {
        match &self.at_most {
            Some(n) => format!("at most {n} states"),
            None => format!(
                "unbounded ({})",
                self.unbounded_by
                    .iter()
                    .map(|s| format!("{}: {}", s.state, s.type_name))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}
pub fn compute(model: &Model, checked: &Checked, jobs: &[Job], scenario: Option<String>) -> Bound {
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    let scenarios = jobs
        .iter()
        .map(|j| j.scenario.as_str())
        .collect::<BTreeSet<_>>();
    let mut total = Nat::from(0);
    let mut unbounded_by = vec![];
    for selected in scenarios {
        let capacities = capacities::for_scenario(model, &explorer, selected);
        let mut context = sizes::Context {
            model,
            checked,
            explorer: &explorer,
            scenario: selected,
            capacity: None,
        };
        let mut product = Nat::from(1);
        for state in &model.states {
            let symbol = model.symbol(*state);
            let ty = symbol.ty.as_ref().expect("checked state type");
            context.capacity = capacities.get(state).copied();
            let refinement = model.refinements.get(state).unwrap_or(&Refinement::None);
            let size =
                if let Some((_, domain)) = model.fixed_domains.iter().find(|(s, _)| s == state) {
                    match ty {
                        ValueType::Map(_, value) => {
                            let r = match refinement {
                                Refinement::Map(_, value) => value.as_ref(),
                                _ => &Refinement::None,
                            };
                            context.domain(*domain, 0).and_then(|keys| {
                                if keys.is_zero() {
                                    Some(Nat::from(1))
                                } else {
                                    context
                                        .size(value, r, &mut BTreeSet::new())
                                        .map(|n| n.pow(&keys))
                                }
                            })
                        }
                        _ => None,
                    }
                } else {
                    context.size(ty, refinement, &mut BTreeSet::new())
                };
            if let Some(size) = size {
                product = product.mul(&size);
            } else {
                let item = Unbounded {
                    state: model.names.display(&symbol.source_name).into(),
                    type_name: model.show_type(ty),
                    source: Location {
                        line: symbol.origin.line,
                        column: symbol.origin.column,
                    },
                };
                if !unbounded_by.contains(&item) {
                    unbounded_by.push(item);
                }
            }
        }
        total = total.add(&product);
    }
    Bound {
        format: "talia-bound-v1",
        scenario,
        at_most: unbounded_by.is_empty().then(|| total.to_string()),
        unbounded_by,
    }
}
