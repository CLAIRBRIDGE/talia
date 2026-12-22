use super::*;

pub(crate) struct DecodedTrace {
    pub(crate) trace: Trace,
    pub(crate) states: Vec<BTreeMap<String, Value>>,
}

#[cfg(test)]
pub(super) fn parse_trace(output: &str, decoder: &Decoder<'_>) -> Option<Trace> {
    parse_decoded_trace(output, decoder).map(|decoded| decoded.trace)
}

#[cfg(test)]
pub(super) fn parse_decoded_trace(output: &str, decoder: &Decoder<'_>) -> Option<DecodedTrace> {
    parse_decoded_messages(&messages(output), decoder)
}

pub(super) fn parse_decoded_messages(
    messages: &[tlc_output::Message<'_>],
    decoder: &Decoder<'_>,
) -> Option<DecodedTrace> {
    let mut states = vec![];
    let mut end = None;
    for message in messages {
        match message.code {
            2216 | 2217 => {
                if let Some(state) = parse_state(message.body, decoder) {
                    states.push(state)
                }
            }
            2107 if states.is_empty() && message.body.contains("by the initial state") => {
                if let Some(state) = parse_state(message.body, decoder) {
                    states.push(state)
                }
            }
            _ if states.is_empty() && property_initial_state_violation(message.body) => {
                if let Some(state) = parse_state(message.body, decoder) {
                    states.push(state)
                }
            }
            2218 => {
                let step = first_number(message.body)
                    .unwrap_or(states.len() + 1)
                    .saturating_sub(2);
                end = Some(TraceEnd::Stuttering { step });
            }
            2122 => {
                let step = first_number(message.body).unwrap_or(1).saturating_sub(1);
                end = Some(TraceEnd::Loop { step });
            }
            _ => {}
        }
    }
    if states.is_empty() {
        return None;
    }
    let mut previous = BTreeMap::new();
    let mut steps = vec![];
    let values = states
        .iter()
        .map(|state| state.values.clone())
        .collect::<Vec<_>>();
    for (position, state) in states.into_iter().enumerate() {
        let initial = position == 0;
        let changes = state_changes(&previous, &state.values, initial);
        let action = if initial {
            Action {
                name: "init".into(),
                arguments: vec![],
                source: decoder.init.clone(),
            }
        } else {
            decoder.action(&state.label, state.line, &changes)
        };
        steps.push(Step {
            index: position,
            initial,
            action,
            branch: None,
            changes,
            mapped: None,
            fits: None,
        });
        previous = state.values;
    }
    Some(DecodedTrace {
        trace: Trace {
            steps,
            end,
            stored: Default::default(),
        },
        states: values,
    })
}

struct State {
    pub(super) label: String,
    pub(super) line: Option<usize>,
    pub(super) values: BTreeMap<String, Value>,
}

fn parse_state(body: &str, decoder: &Decoder<'_>) -> Option<State> {
    let mut lines = body.lines();
    let header = lines.next()?.trim();
    let (_, label) = header.split_once(':')?;
    let line = location_line(label);
    let mut assignments: Vec<String> = vec![];
    for line in lines {
        let trimmed = line.trim();
        if let Some(value) = trimmed.strip_prefix("/\\ ") {
            assignments.push(value.into());
        } else if trimmed
            .split_once(" = ")
            .is_some_and(|(name, _)| decoder.variables.contains_key(name))
        {
            assignments.push(trimmed.into());
        } else if !trimmed.is_empty()
            && let Some(current) = assignments.last_mut()
        {
            current.push(' ');
            current.push_str(trimmed);
        }
    }
    let mut values = BTreeMap::new();
    for assignment in assignments {
        let Some((name, value)) = assignment.split_once(" = ") else {
            continue;
        };
        let Some(variable) = decoder.variables.get(name) else {
            continue;
        };
        values.insert(
            variable.source_name.clone(),
            decoder.state_value(name, value),
        );
    }
    Some(State {
        label: label.trim().into(),
        line,
        values,
    })
}

fn location_line(label: &str) -> Option<usize> {
    let (_, rest) = label.split_once(" line ")?;
    rest.split(|character: char| !character.is_ascii_digit())
        .next()?
        .parse()
        .ok()
}

fn first_number(value: &str) -> Option<usize> {
    value
        .split(|character: char| !character.is_ascii_digit())
        .find(|part| !part.is_empty())?
        .parse()
        .ok()
}

pub(super) fn state_changes(
    before: &BTreeMap<String, Value>,
    after: &BTreeMap<String, Value>,
    initial: bool,
) -> Vec<Change> {
    let mut changes = vec![];
    for (name, value) in after {
        if initial {
            changes.push(Change {
                path: name.clone(),
                before: None,
                after: value.clone(),
                via: None,
            });
        } else if let Some(old) = before.get(name) {
            diff_value(name, old, value, &mut changes);
        } else {
            changes.push(Change {
                path: name.clone(),
                before: None,
                after: value.clone(),
                via: None,
            });
        }
    }
    changes
}

fn diff_value(path: &str, before: &Value, after: &Value, changes: &mut Vec<Change>) {
    if before == after {
        return;
    }
    if let (Value::Map(left), Value::Map(right)) = (before, after) {
        let mut old_values = BTreeMap::new();
        for (key, value) in left {
            old_values.entry(key).or_insert(value);
        }
        let new_keys = right.iter().map(|(key, _)| key).collect::<BTreeSet<_>>();
        if old_values.keys().any(|key| !new_keys.contains(key)) {
            changes.push(Change {
                path: path.into(),
                before: Some(before.clone()),
                after: after.clone(),
                via: None,
            });
            return;
        }
        for (key, value) in right {
            let nested = format!("{}[{}]", path, key.human());
            if let Some(old) = old_values.get(key) {
                diff_value(&nested, old, value, changes);
            } else {
                changes.push(Change {
                    path: nested,
                    before: None,
                    after: value.clone(),
                    via: None,
                });
            }
        }
        return;
    }
    changes.push(Change {
        path: path.into(),
        before: Some(before.clone()),
        after: after.clone(),
        via: None,
    });
}
