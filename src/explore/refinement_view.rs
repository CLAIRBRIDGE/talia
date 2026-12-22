use super::*;
use crate::budget::Graph as KeptGraph;
use serde::Serialize;

#[path = "refinement_clauses.rs"]
mod clauses;
#[path = "refinement_rows.rs"]
mod rows;
pub use clauses::{Clause, refinement_clauses, refinement_indexed};
use rows::SourceNames;
pub use rows::graph_rows;

pub const FULL_LIMIT_BYTES: usize = 200_000;
pub const COUNTS_LIMIT_BYTES: usize = 1_000_000;

pub type MappedKey = BTreeMap<String, trace::Value>;
type Edge = (usize, usize, String);

#[derive(Debug, Serialize)]
pub struct RefinementView {
    pub form: &'static str,
    pub full_limit_bytes: usize,
    pub full_bytes: usize,
    pub state_count: usize,
    pub groups: Vec<Group>,
    pub internal: Vec<Internal>,
    pub crossing: Vec<Crossing>,
    pub no_value: Vec<NoValue>,
    pub errors: Vec<CheckError>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub violation: Option<Violation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub states: Option<Vec<StateEntry>>,
}

#[derive(Debug, Serialize)]
pub struct Group {
    pub key: MappedKey,
    pub count: usize,
    pub initial: usize,
    pub initial_failed: usize,
    pub initial_errors: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub states: Option<Vec<usize>>,
}

#[derive(Debug, Serialize)]
pub struct Internal {
    pub group: usize,
    pub count: usize,
    pub actions: BTreeMap<String, usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub edges: Option<Vec<Edge>>,
}

#[derive(Debug, Serialize)]
pub struct Crossing {
    pub from: usize,
    pub to: usize,
    pub reference_step: Option<bool>,
    pub count: usize,
    pub actions: BTreeMap<String, usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub edges: Option<Vec<Edge>>,
}

#[derive(Debug, Serialize)]
pub struct CheckError {
    pub check: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub state: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub from: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub to: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub action: Option<String>,
    pub error: String,
}

#[derive(Debug, Serialize)]
pub struct NoValue {
    pub state: usize,
    pub error: String,
}

#[derive(Debug, Serialize)]
pub struct Violation {
    pub job: String,
    pub action: String,
    pub before: MappedKey,
    pub after: MappedKey,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub crossing: Option<usize>,
}

#[derive(Debug, Serialize)]
pub struct StateEntry {
    pub id: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub group: Option<usize>,
    pub initial: bool,
    pub values: MappedKey,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reference_init: Option<Option<bool>>,
}

pub(super) fn definition_value(explorer: &Explorer<'_>, name: &str) -> Option<ExprId> {
    let index = explorer
        .model
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == name)?;
    match explorer.definitions[index]? {
        DefinitionKind::Value(expression) => Some(*expression),
        _ => None,
    }
}

pub(super) fn job_label(job: &Job) -> String {
    job.names.display(&job.property).to_owned()
}

pub fn refinement_view(
    model: &core::Model,
    checked: &Checked,
    job: &Job,
    graph: &KeptGraph,
    trace: Option<&trace::Trace>,
) -> Result<RefinementView, String> {
    let refinement = job
        .refinement
        .as_ref()
        .ok_or_else(|| format!("{} is not a refinement job", job.property))?;
    let arena = ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    let names = &checked.names;
    let (_, instance) = names
        .mapped_instances()
        .find(|(name, _)| *name == refinement.instance)
        .ok_or_else(|| format!("no mapped instance {}", refinement.instance))?;
    let maps = instance
        .states
        .iter()
        .map(|(authored, _, generated)| {
            let symbol = explorer.generated_symbols[generated.as_str()];
            let Some(DefinitionKind::Value(expression)) = explorer.definitions[symbol.0] else {
                unreachable!("mapped state is a derived value")
            };
            (authored.clone(), *expression)
        })
        .collect::<Vec<_>>();
    let init = definition_value(&explorer, &refinement.init)
        .ok_or_else(|| format!("no init relation {}", refinement.init))?;
    let step = definition_value(&explorer, &refinement.step)
        .ok_or_else(|| format!("no step relation {}", refinement.step))?;
    let mut environment = explorer
        .scenario_environment(&job.scenario)
        .map_err(|error| error.message)?;
    let sources = SourceNames::new(&explorer);
    let rows = graph_rows(graph);
    let initial = graph.initial.iter().copied().collect::<HashSet<_>>();

    let mut states = Vec::with_capacity(rows.len());
    let mut keys = Vec::with_capacity(rows.len());
    let mut no_value = Vec::new();
    for (id, values) in rows.iter().enumerate() {
        let Some(state) = sources.state(&explorer, values) else {
            no_value.push(NoValue {
                state: id,
                error: "the state cannot be rebuilt from its values".into(),
            });
            states.push(None);
            keys.push(None);
            continue;
        };
        let mut key = MappedKey::new();
        let mut failed = None;
        for (name, expression) in &maps {
            match explorer.eval(*expression, Some(&state), &mut environment) {
                Ok(value) => {
                    let mut value = trace_value(&explorer, &value);
                    trace::translate_value_names(&mut value, names);
                    key.insert(name.clone(), value);
                }
                Err(error) => {
                    failed = Some(error.message);
                    break;
                }
            }
        }
        if let Some(error) = failed {
            no_value.push(NoValue { state: id, error });
            keys.push(None);
        } else {
            keys.push(Some(key));
        }
        states.push(Some(state));
    }

    let mut group_of = BTreeMap::<&MappedKey, usize>::new();
    let mut groups = Vec::<Group>::new();
    let mut member = vec![None; rows.len()];
    let mut reference_init = vec![None; rows.len()];
    let mut errors = Vec::new();
    for (id, key) in keys.iter().enumerate() {
        let Some(key) = key else { continue };
        let group = *group_of.entry(key).or_insert_with(|| {
            groups.push(Group {
                key: key.clone(),
                count: 0,
                initial: 0,
                initial_failed: 0,
                initial_errors: 0,
                states: Some(Vec::new()),
            });
            groups.len() - 1
        });
        member[id] = Some(group);
        let entry = &mut groups[group];
        entry.count += 1;
        entry.states.as_mut().unwrap().push(id);
        if initial.contains(&id) {
            let state = states[id].as_ref().unwrap();
            let holds = match explorer.eval_bool(init, Some(state), &mut environment) {
                Ok(holds) => Some(holds),
                Err(error) => {
                    errors.push(CheckError {
                        check: "init",
                        state: Some(id),
                        from: None,
                        to: None,
                        action: None,
                        error: error.message,
                    });
                    None
                }
            };
            reference_init[id] = Some(holds);
            entry.initial += 1;
            entry.initial_failed += usize::from(holds == Some(false));
            entry.initial_errors += usize::from(holds.is_none());
        }
    }

    let mut internal = BTreeMap::<usize, Internal>::new();
    let mut crossing = BTreeMap::<(usize, usize, Option<bool>), Crossing>::new();
    for [from, to, action] in &graph.edges {
        let (Some(a), Some(b)) = (member[*from], member[*to]) else {
            continue;
        };
        let name = graph.actions[*action].action.clone();
        let edge = (*from, *to, name.clone());
        let (count, actions, edges) = if a == b {
            let entry = internal.entry(a).or_insert_with(|| Internal {
                group: a,
                count: 0,
                actions: BTreeMap::new(),
                edges: Some(Vec::new()),
            });
            (&mut entry.count, &mut entry.actions, &mut entry.edges)
        } else {
            let before = states[*from].as_ref().unwrap();
            let after = states[*to].as_ref().unwrap();
            let holds = match explorer.eval_step_bool(step, before, after, &mut environment) {
                Ok(holds) => Some(holds),
                Err(error) => {
                    errors.push(CheckError {
                        check: "step",
                        state: None,
                        from: Some(*from),
                        to: Some(*to),
                        action: Some(name.clone()),
                        error: error.message,
                    });
                    None
                }
            };
            let entry = crossing.entry((a, b, holds)).or_insert_with(|| Crossing {
                from: a,
                to: b,
                reference_step: holds,
                count: 0,
                actions: BTreeMap::new(),
                edges: Some(Vec::new()),
            });
            (&mut entry.count, &mut entry.actions, &mut entry.edges)
        };
        *count += 1;
        *actions.entry(name).or_default() += 1;
        edges.as_mut().unwrap().push(edge);
    }
    let crossing = crossing.into_values().collect::<Vec<_>>();

    let violation = trace.and_then(|trace| {
        let [.., before, after] = trace.steps.as_slice() else {
            return None;
        };
        let mapped = |step: &trace::Step| {
            let mut key = step.mapped.as_ref()?.get(&refinement.instance)?.clone();
            for value in key.values_mut() {
                trace::translate_value_names(value, names);
            }
            Some(key)
        };
        let (before_key, after_key) = (mapped(before)?, mapped(after)?);
        let found = crossing.iter().position(|entry| {
            entry.reference_step == Some(false)
                && groups[entry.from].key == before_key
                && groups[entry.to].key == after_key
        });
        let traced = &after.action.name;
        let action = found
            .and_then(|index| {
                crossing[index]
                    .actions
                    .keys()
                    .find(|name| *name == traced || name.ends_with(&format!(".{traced}")))
            })
            .unwrap_or(traced)
            .clone();
        Some(Violation {
            job: job_label(job),
            action,
            before: before_key,
            after: after_key,
            crossing: found,
        })
    });

    let full_states = rows
        .into_iter()
        .enumerate()
        .map(|(id, values)| StateEntry {
            id,
            group: member[id],
            initial: initial.contains(&id),
            values,
            reference_init: reference_init[id],
        })
        .collect::<Vec<_>>();
    let mut view = RefinementView {
        form: "full",
        full_limit_bytes: FULL_LIMIT_BYTES,
        full_bytes: 0,
        state_count: graph.states.len(),
        groups,
        internal: internal.into_values().collect(),
        crossing,
        no_value,
        errors,
        violation,
        states: Some(full_states),
    };
    loop {
        let measured = crate::budget::json_len(&view);
        if measured == view.full_bytes {
            break;
        }
        view.full_bytes = measured;
    }
    if view.full_bytes > FULL_LIMIT_BYTES {
        view.form = "counts";
        view.states = None;
        for group in &mut view.groups {
            group.states = None;
        }
        for entry in &mut view.internal {
            entry.edges = None;
        }
        for entry in &mut view.crossing {
            entry.edges = None;
        }
    }
    Ok(view)
}

#[cfg(test)]
#[path = "refinement_view_tests.rs"]
mod tests;
