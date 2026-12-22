use super::*;

pub(crate) fn engine_break_warning(
    model: &core::Model,
    checked: &Checked,
    scenario: &str,
    property: &str,
    trace: Trace,
) -> Option<trace::Warning> {
    let watch = checked.names.constraint_watch(property)?.clone();
    let arena = ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    let symbol = explorer.generated_symbols.get(property)?;
    let Some(DefinitionKind::Value(expression)) = explorer.definitions[symbol.0] else {
        return None;
    };
    let expression = *expression;
    let before = explorer.compiled.get(expression.0).cloned().flatten()?;
    let watch = Watch {
        property: property.to_string(),
        watch,
        expression,
        before,
        refines: Vec::new(),
        complete: BTreeMap::new(),
        found: None,
    };
    let states = trace::replay_changes(&trace).unwrap_or_default();
    let state = |back: usize| {
        let index = states.len().checked_sub(back)?;
        explorer.state_from_trace_values(&states[index])
    };
    let rebuilt = if watch.watch.action {
        state(2).zip(state(1).map(Some))
    } else {
        state(1).map(|state| (state, None))
    };
    let found = match rebuilt {
        Some((before, after)) => {
            finding(&explorer, scenario, &watch, trace, &before, after.as_ref())?
        }
        None => {
            let label = watch.watch.label_with(&[]);
            Finding {
                state: instance_values(&trace, &watch.watch, &label, &[], &checked.names),
                trace,
                label,
                error: None,
            }
        }
    };
    Some(break_warning(checked, &watch, found))
}
