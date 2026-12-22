use super::*;
use crate::budget::Step as PathStep;

pub fn graph_rows(graph: &KeptGraph) -> Vec<MappedKey> {
    graph
        .states
        .iter()
        .map(|row| {
            let mut cells = BTreeMap::<usize, Vec<(&[PathStep], &trace::Value)>>::new();
            for (path, cell) in row.iter().enumerate() {
                if let Some(index) = cell {
                    let path_info = &graph.paths[path];
                    cells
                        .entry(path_info.variable)
                        .or_default()
                        .push((&path_info.steps, &graph.values[path][*index as usize]));
                }
            }
            cells
                .into_iter()
                .map(|(variable, cells)| (graph.variables[variable].clone(), build_value(&cells)))
                .collect()
        })
        .collect()
}

fn build_value(cells: &[(&[PathStep], &trace::Value)]) -> trace::Value {
    if let [(steps, value)] = cells
        && steps.is_empty()
    {
        return (*value).clone();
    }
    let mut parts: Vec<(&PathStep, Vec<(&[PathStep], &trace::Value)>)> = Vec::new();
    for (steps, value) in cells {
        let Some((first, rest)) = steps.split_first() else {
            continue;
        };
        match parts.last_mut() {
            Some((step, inner)) if *step == first => inner.push((rest, value)),
            _ => parts.push((first, vec![(rest, value)])),
        }
    }
    match parts.first() {
        Some((PathStep::Field { record, .. }, _)) => trace::Value::Record(
            record.clone(),
            parts
                .iter()
                .map(|(step, inner)| {
                    let PathStep::Field { field, .. } = step else {
                        unreachable!("one value has steps of one kind")
                    };
                    (field.clone(), build_value(inner))
                })
                .collect(),
        ),
        _ => trace::Value::Map(
            parts
                .iter()
                .map(|(step, inner)| {
                    let PathStep::Key { key } = step else {
                        unreachable!("one value has steps of one kind")
                    };
                    (key.clone(), build_value(inner))
                })
                .collect(),
        ),
    }
}

pub(super) struct SourceNames {
    states: HashMap<String, String>,
    values: HashMap<String, String>,
}

impl SourceNames {
    pub(super) fn new(explorer: &Explorer<'_>) -> Self {
        let names = &explorer.checked.names;
        let states = explorer
            .model
            .states
            .iter()
            .map(|symbol| {
                let source = &explorer.model.symbol(*symbol).source_name;
                (names.display(source).to_owned(), source.clone())
            })
            .collect();
        let mut values = HashMap::default();
        for definition in explorer.definitions.iter().flatten() {
            if let DefinitionKind::Enum(variants) = definition {
                for variant in variants {
                    values.insert(names.display(variant).to_owned(), variant.clone());
                }
            }
        }
        for record in explorer.model.records.values() {
            for constructor in record.constructors.keys().chain([&record.constructor]) {
                values.insert(names.display(constructor).to_owned(), constructor.clone());
            }
        }
        Self { states, values }
    }

    fn source_value(&self, value: &mut trace::Value) {
        match value {
            trace::Value::Atom(name) | trace::Value::Record(name, _)
                if self.values.contains_key(name) =>
            {
                *name = self.values[name.as_str()].clone();
            }
            _ => {}
        }
        match value {
            trace::Value::Map(entries) => {
                for (key, value) in entries {
                    self.source_value(key);
                    self.source_value(value);
                }
            }
            trace::Value::Record(_, fields) => {
                for (_, value) in fields {
                    self.source_value(value);
                }
            }
            trace::Value::Set(values)
            | trace::Value::List(values)
            | trace::Value::Tuple(values)
            | trace::Value::Sequence(values) => {
                for value in values {
                    self.source_value(value);
                }
            }
            _ => {}
        }
    }

    pub(super) fn state<'a>(
        &self,
        explorer: &Explorer<'a>,
        values: &MappedKey,
    ) -> Option<State<'a>> {
        let values = values
            .iter()
            .map(|(name, value)| {
                let mut value = value.clone();
                self.source_value(&mut value);
                (
                    self.states
                        .get(name)
                        .cloned()
                        .unwrap_or_else(|| name.clone()),
                    value,
                )
            })
            .collect();
        explorer.state_from_trace_values(&values)
    }
}
