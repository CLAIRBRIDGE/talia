use super::*;

pub(crate) fn annotate_reconstructed_trace(
    model: &core::Model,
    checked: &Checked,
    scenario: &str,
    trace: &mut Trace,
    states: &[BTreeMap<String, trace::Value>],
) {
    if states.len() != trace.steps.len() || states.is_empty() {
        return;
    }
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    for (step, values) in trace.steps.iter_mut().zip(states) {
        if let Some(state) = explorer.state_from_trace_values(values) {
            step.mapped = mapped_state_values(&explorer, scenario, &state)
                .ok()
                .flatten();
            if step.initial {
                step.changes = state_changes(&explorer, None, &state);
            }
        }
    }
    for index in 1..states.len() {
        let step = &mut trace.steps[index];
        let Some(before) = explorer.state_from_trace_values(&states[index - 1]) else {
            continue;
        };
        let Some(after) = explorer.state_from_trace_values(&states[index]) else {
            continue;
        };
        step.changes = state_changes(&explorer, Some(&before), &after);
        let expected_arguments = step
            .action
            .arguments
            .iter()
            .map(|argument| (argument.name.as_str(), &argument.value))
            .collect::<Vec<_>>();
        let (mut attributions, mut by_name) = (BTreeSet::new(), BTreeSet::new());
        let mut calls = BTreeSet::new();
        let Ok(successors) = explorer.successors(scenario, &before) else {
            continue;
        };
        for transition in successors {
            if transition.action_name(&explorer) != step.action.name
                || transition.successor != after
            {
                continue;
            }
            let arguments = transition
                .named_arguments(&explorer)
                .map(|(name, value)| (name, trace_value(&explorer, value)))
                .collect::<Vec<_>>();
            let same_arguments = arguments.len() == expected_arguments.len()
                && arguments.iter().zip(&expected_arguments).all(
                    |((name, value), (expected_name, expected_value))| {
                        name == expected_name && value == *expected_value
                    },
                );
            let parameters = explorer
                .model
                .symbol(transition.action)
                .signature
                .as_ref()
                .map_or(0, |signature| signature.parameters.len());
            calls.insert(arguments[..parameters.min(arguments.len())].to_vec());
            let Some(metadata) =
                crate::structure::edge_at(&checked.authored_declarations, &transition.edge)
            else {
                continue;
            };
            let vias = step
                .changes
                .iter()
                .map(|change| crate::structure::change_via(&metadata, &change.path))
                .collect::<Vec<_>>();
            if same_arguments {
                attributions.insert((metadata.condition.clone(), vias.clone()));
            }
            by_name.insert((metadata.condition, vias));
        }
        if calls.len() == 1
            && let Some(call) = calls.pop_first()
            && step.action.arguments.len() < call.len()
        {
            step.action.arguments = call
                .into_iter()
                .map(|(name, value)| Argument {
                    name: name.into(),
                    value,
                })
                .collect();
        }
        if attributions.is_empty() {
            attributions = by_name;
        }
        if attributions.len() == 1 {
            let (branch, vias) = attributions.pop_first().unwrap();
            step.branch = branch;
            for (change, via) in step.changes.iter_mut().zip(vias) {
                change.via = via;
            }
        }
    }
}
