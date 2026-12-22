use super::*;

#[cfg(test)]
pub(super) fn graph_trace<'a>(explorer: &Explorer<'a>, graph: &Graph<'a>, state: usize) -> Trace {
    read_graph_trace(explorer, graph, state).expect("stored native state can be reconstructed")
}

#[derive(Debug)]
pub(super) enum TraceError {
    Read { state: usize, cause: String },
    Other(String),
}

impl From<String> for TraceError {
    fn from(error: String) -> Self {
        Self::Other(error)
    }
}

impl std::fmt::Display for TraceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Read { state, cause } => {
                write!(formatter, "cannot read the trace to state {state}: {cause}")
            }
            Self::Other(error) => formatter.write_str(error),
        }
    }
}

pub(super) fn read_graph_trace<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    state: usize,
) -> Result<Trace, TraceError> {
    let unreadable = |cause: String| TraceError::Read { state, cause };
    let mut chain = Vec::new();
    let mut current = state;
    loop {
        let Some(row) = graph.parents.get(current).map_err(unreadable)? else {
            let cause = graph.error.as_ref().map_or_else(
                || "the state table ends before it".to_string(),
                |error| format!("the state table stopped at an error: {error}"),
            );
            return Err(unreadable(format!(
                "state {current} has no stored row; {cause}"
            )));
        };
        let Some(parent) = row else { break };
        let parent_state = parent.state();
        chain.push((parent_state, current, parent.label));
        current = parent_state;
    }
    chain.reverse();
    let stored = graph.capture.is_some().then(|| {
        std::iter::once(Some(current))
            .chain(chain.iter().map(|(_, successor, _)| Some(*successor)))
            .collect()
    });
    let init_symbol = explorer
        .model
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == "init")
        .map(SymbolId);
    let initial_state =
        graph_state(explorer, graph, current).map_err(|error| unreadable(error.to_string()))?;
    let mut steps = vec![Step {
        fits: None,
        index: 0,
        initial: true,
        action: trace::Action {
            name: "init".into(),
            arguments: vec![],
            source: init_symbol.map(|symbol| explorer.model.symbol(symbol).origin.clone()),
        },
        branch: None,
        changes: state_changes(explorer, None, &initial_state),
        mapped: mapped_state_values(explorer, &graph.scenario, &initial_state)
            .ok()
            .flatten(),
    }];
    let mut before = initial_state;
    for (parent_state, successor, label) in chain {
        let transition = &graph.labels[label as usize];
        let after = if graph.fingerprint_only {
            graph_read::replay_successor(
                explorer,
                graph,
                &before,
                successor,
                Parent::new(parent_state, label),
            )
        } else {
            graph_state(explorer, graph, successor)
        }
        .map_err(|error| unreadable(error.to_string()))?;
        let mut changes = state_changes(explorer, Some(&before), &after);
        let branch = annotate_changes(explorer.checked, &transition.edge, &mut changes);
        steps.push(Step {
            fits: None,
            index: steps.len(),
            initial: false,
            action: trace::Action {
                name: transition.action_name(explorer).into(),
                arguments: transition
                    .named_arguments(explorer)
                    .map(|(name, value)| Argument {
                        name: name.into(),
                        value: trace_value(explorer, value),
                    })
                    .collect(),
                source: Some((*transition.source).clone()),
            },
            branch,
            changes,
            mapped: mapped_state_values(explorer, &graph.scenario, &after)
                .ok()
                .flatten(),
        });
        before = after;
    }
    Ok(Trace {
        steps,
        end: None,
        stored: trace::StoredStates(stored),
    })
}

pub(super) fn graph_step_trace<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    witness: &StepWitness<'a>,
) -> Result<Trace, TraceError> {
    let mut trace = read_graph_trace(explorer, graph, witness.source)?;
    if let (Some(stored), Some(capture)) = (trace.stored.0.as_mut(), graph.capture.as_ref()) {
        let targets = capture.successors(witness.source, witness.label);
        stored.push(match targets.as_slice() {
            [target] => Some(*target),
            _ if graph.fingerprint_only => None,
            _ => targets.into_iter().find(|target| {
                graph_state(explorer, graph, *target).is_ok_and(|state| state == witness.successor)
            }),
        });
    }
    let before =
        graph_state(explorer, graph, witness.source).map_err(|error| TraceError::Read {
            state: witness.source,
            cause: error.to_string(),
        })?;
    let transition = &graph.labels[witness.label as usize];
    let mut changes = state_changes(explorer, Some(&before), &witness.successor);
    let branch = annotate_changes(explorer.checked, &transition.edge, &mut changes);
    trace.steps.push(Step {
        fits: None,
        index: trace.steps.len(),
        initial: false,
        action: trace::Action {
            name: transition.action_name(explorer).into(),
            arguments: transition
                .named_arguments(explorer)
                .map(|(name, value)| Argument {
                    name: name.into(),
                    value: trace_value(explorer, value),
                })
                .collect(),
            source: Some((*transition.source).clone()),
        },
        branch,
        changes,
        mapped: mapped_state_values(explorer, &graph.scenario, &witness.successor)
            .ok()
            .flatten(),
    });
    Ok(trace)
}

pub(super) fn with_trace(
    mut report: JobReport,
    trace: Result<Option<Trace>, TraceError>,
) -> JobReport {
    match trace {
        Ok(trace) => report.trace = trace,
        Err(_) if trace::stopped_by_memory() => reporting::mark_interrupted(&mut report),
        Err(error) => {
            let error = match error {
                TraceError::Read { state, cause } if report.actual != Actual::ToolError => {
                    format!(
                        "a {} of {} was found at state {state}, and its trace cannot be read: {cause}",
                        report.actual.name(),
                        report.property
                    )
                }
                other => other.to_string(),
            };
            report.actual = Actual::ToolError;
            report.matched = false;
            report.trace = None;
            report.error = Some(error);
            report.reason = None;
        }
    }
    report
}

pub fn state_changes<'a>(
    explorer: &Explorer<'a>,
    before: Option<&State<'a>>,
    after: &State<'a>,
) -> Vec<Change> {
    let mut changes = Vec::new();
    for (index, symbol) in explorer.model.states.iter().enumerate() {
        let name = &explorer.model.symbol(*symbol).source_name;
        match before {
            Some(before) => diff_value(
                explorer,
                name,
                &before.0[index],
                &after.0[index],
                &mut changes,
            ),
            None => changes.push(Change {
                path: name.clone(),
                before: None,
                after: trace_value(explorer, &after.0[index]),
                via: None,
            }),
        }
    }
    changes
}

pub(crate) fn annotate_changes(
    checked: &Checked,
    edge: &Span,
    changes: &mut [Change],
) -> Option<String> {
    let metadata = crate::structure::edge_at(&checked.authored_declarations, edge)?;
    for change in changes {
        change.via = crate::structure::change_via(&metadata, &change.path);
    }
    metadata.condition
}

pub(super) fn diff_value<'a>(
    explorer: &Explorer<'a>,
    path: &str,
    before: &Value<'a>,
    after: &Value<'a>,
    changes: &mut Vec<Change>,
) {
    if before == after {
        return;
    }
    if let (Value::Map(left), Value::Map(right)) = (before, after)
        && left.keys().all(|key| right.contains_key(key))
    {
        for (key, value) in right.iter() {
            let nested = format!("{}[{}]", path, trace_value(explorer, key).human());
            if let Some(old) = left.get(key) {
                diff_value(explorer, &nested, old, value, changes);
            } else {
                changes.push(Change {
                    path: nested,
                    before: None,
                    after: trace_value(explorer, value),
                    via: None,
                });
            }
        }
        return;
    }
    changes.push(Change {
        path: path.into(),
        before: Some(trace_value(explorer, before)),
        after: trace_value(explorer, after),
        via: None,
    });
}

pub fn trace_value<'a>(explorer: &Explorer<'a>, value: &Value<'a>) -> trace::Value {
    match value {
        Value::Int(value) => trace::Value::Int(value.to_string()),
        Value::Bool(value) => trace::Value::Bool(*value),
        Value::String(value) => trace::Value::String(value.to_string()),
        Value::Enum(owner, variant) => {
            let DefinitionKind::Enum(variants) = explorer.definitions[owner.0].unwrap() else {
                unreachable!()
            };
            trace::Value::Atom(variants[*variant].clone())
        }
        Value::Record(owner, fields) => {
            let record = &explorer.model.records[owner];
            trace::Value::Record(
                record.constructor.clone(),
                record
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(source, (name, _))| {
                        let index = explorer.stored_field(*owner, source);
                        (name.clone(), trace_value(explorer, &fields[index]))
                    })
                    .collect(),
            )
        }
        Value::Message(owner, constructor, fields) => {
            let declared = explorer.model.records[owner]
                .constructor_fields(constructor)
                .expect("runtime message constructor");
            trace::Value::Record(
                constructor.to_string(),
                declared
                    .iter()
                    .zip(fields.iter())
                    .map(|((name, _), value)| (name.clone(), trace_value(explorer, value)))
                    .collect(),
            )
        }
        Value::Set(values) => trace::Value::Set(
            values
                .iter()
                .map(|value| trace_value(explorer, value))
                .collect(),
        ),
        Value::List(values) => trace::Value::List(
            values
                .iter()
                .map(|value| trace_value(explorer, value))
                .collect(),
        ),
        Value::Tuple(values) => trace::Value::Tuple(
            values
                .iter()
                .map(|value| trace_value(explorer, value))
                .collect(),
        ),
        Value::Map(values) => trace::Value::Map(
            values
                .iter()
                .map(|(key, value)| (trace_value(explorer, key), trace_value(explorer, value)))
                .collect(),
        ),
        Value::Function(_) => unreachable!("function values cannot appear in traces"),
    }
}

pub(crate) fn mapped_state_values<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    state: &State<'a>,
) -> Result<Option<BTreeMap<String, BTreeMap<String, trace::Value>>>, RuntimeError> {
    let mut output = BTreeMap::<String, BTreeMap<String, trace::Value>>::new();
    for (instance_name, instance) in explorer.checked.names.mapped_instances() {
        let mut environment = explorer.scenario_environment(scenario)?;
        let segments = instance_name.split('.').collect::<Vec<_>>();
        for (authored, _, generated) in &instance.states {
            let symbol = explorer.generated_symbols[generated.as_str()];
            let Some(DefinitionKind::Value(expression)) = explorer.definitions[symbol.0] else {
                unreachable!("mapped state is a derived value")
            };
            let value = explorer.eval(*expression, Some(state), &mut environment)?;
            let mut rows = Vec::new();
            level_values(
                explorer,
                &segments,
                &instance.indexed,
                String::new(),
                &value,
                &mut rows,
            );
            for (label, value) in rows {
                output
                    .entry(label)
                    .or_default()
                    .insert(authored.clone(), value);
            }
        }
    }
    Ok((!output.is_empty()).then_some(output))
}

fn level_values<'a>(
    explorer: &Explorer<'a>,
    segments: &[&str],
    indexed: &[bool],
    label: String,
    value: &Value<'a>,
    output: &mut Vec<(String, trace::Value)>,
) {
    let Some((segment, segments)) = segments.split_first() else {
        output.push((label, trace_value(explorer, value)));
        return;
    };
    let label = if label.is_empty() {
        segment.to_string()
    } else {
        format!("{label}.{segment}")
    };
    let (here, indexed) = indexed.split_first().unwrap_or((&false, &[]));
    if !here {
        return level_values(explorer, segments, indexed, label, value, output);
    }
    let Value::Map(values) = value else {
        unreachable!("indexed mapped state is a map")
    };
    for (index, value) in values.iter() {
        let label = format!("{label}[{}]", trace_value(explorer, index).human());
        level_values(explorer, segments, indexed, label, value, output);
    }
}

#[cfg(test)]
#[path = "trace_values_tests.rs"]
mod missing_row_tests;

#[path = "trace_replay.rs"]
mod replay;
pub(crate) use replay::annotate_reconstructed_trace;
