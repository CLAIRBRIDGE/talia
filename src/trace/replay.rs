use super::*;

pub fn replay_changes(trace: &Trace) -> Result<Vec<BTreeMap<String, Value>>, String> {
    let mut states = Vec::with_capacity(trace.steps.len());
    replay_changes_with(trace, |_, state, _| {
        states.push(state.clone());
        Ok::<(), String>(())
    })??;
    Ok(states)
}

pub fn replay_changes_with<E>(
    trace: &Trace,
    mut visit: impl FnMut(usize, &BTreeMap<String, Value>, &BTreeSet<&str>) -> Result<(), E>,
) -> Result<Result<(), E>, String> {
    let mut state = BTreeMap::new();
    for (position, step) in trace.steps.iter().enumerate() {
        let mut written = BTreeSet::new();
        for change in &step.changes {
            apply_change(&mut state, change, step.initial)
                .map_err(|error| format!("step {} change {}: {error}", step.index, change.path))?;
            if let Some((root, _)) = key_text::split_path(&change.path) {
                written.insert(root);
            }
        }
        if let Err(error) = visit(position, &state, &written) {
            return Ok(Err(error));
        }
    }
    Ok(Ok(()))
}

fn apply_change(
    state: &mut BTreeMap<String, Value>,
    change: &Change,
    initial: bool,
) -> Result<(), String> {
    let (root, keys) = key_text::split_path(&change.path).ok_or("the path does not split")?;
    let Some((last, parents)) = keys.split_last() else {
        if initial {
            if change.before.is_some() || state.contains_key(root) {
                return Err("an initial change sets a state twice or has a before".into());
            }
            state.insert(root.into(), change.after.clone());
            return Ok(());
        }
        let current = state.get_mut(root).ok_or("unknown state")?;
        if !same_value(change.before.as_ref(), current) {
            return Err(format!(
                "before is not the current value {}",
                current.human()
            ));
        }
        *current = change.after.clone();
        return Ok(());
    };
    if initial {
        return Err("an initial change has a key".into());
    }
    let mut current = state.get_mut(root).ok_or("unknown state")?;
    for key in parents {
        current = entry(current, key)?.ok_or_else(|| format!("no key {key}"))?;
    }
    if entry(current, last)?.is_none() {
        if change.before.is_some() {
            return Err(format!("a new key {last} has a before"));
        }
        let key = key_text::parse_key(last).ok_or_else(|| format!("key {last} does not parse"))?;
        let Value::Map(entries) = current else {
            unreachable!("entry checked the map")
        };
        entries.push((key, change.after.clone()));
        return Ok(());
    }
    let value = entry(current, last)?.expect("the key was found");
    if !same_value(change.before.as_ref(), value) {
        return Err(format!("before is not the current value {}", value.human()));
    }
    *value = change.after.clone();
    Ok(())
}

fn entry<'v>(value: &'v mut Value, key: &str) -> Result<Option<&'v mut Value>, String> {
    let Value::Map(entries) = value else {
        return Err(format!("[{key}] indexes a value that is not a map"));
    };
    let mut found = entries
        .iter_mut()
        .filter(|(candidate, _)| candidate.human() == key)
        .map(|(_, value)| value);
    let first = found.next();
    if found.next().is_some() {
        return Err(format!("two keys have the text {key}"));
    }
    Ok(first)
}

fn same_value(before: Option<&Value>, current: &Value) -> bool {
    before.is_some_and(|before| sorted(before) == sorted(current))
}

pub(crate) fn normalized_value(value: &Value) -> Value {
    sorted(value)
}

fn sorted(value: &Value) -> Value {
    match value {
        Value::Map(entries) => {
            let mut entries = entries
                .iter()
                .map(|(key, value)| (sorted(key), sorted(value)))
                .collect::<Vec<_>>();
            entries.sort();
            Value::Map(entries)
        }
        Value::Set(values) => {
            let mut values = values.iter().map(sorted).collect::<Vec<_>>();
            values.sort();
            Value::Set(values)
        }
        Value::Record(name, fields) => Value::Record(
            name.clone(),
            fields
                .iter()
                .map(|(field, value)| (field.clone(), sorted(value)))
                .collect(),
        ),
        Value::List(values) => Value::List(values.iter().map(sorted).collect()),
        Value::Tuple(values) => Value::Tuple(values.iter().map(sorted).collect()),
        Value::Sequence(values) => Value::Sequence(values.iter().map(sorted).collect()),
        Value::Bool(_) | Value::Int(_) | Value::String(_) | Value::Atom(_) => value.clone(),
    }
}
