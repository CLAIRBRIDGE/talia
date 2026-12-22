use super::*;

pub(crate) type IndexPath = Vec<trace::Value>;

pub(crate) fn index_paths(
    model: &core::Model,
    checked: &Checked,
    carriers: &[(String, String, usize)],
    scenarios: &[String],
) -> Vec<Result<Vec<Vec<IndexPath>>, String>> {
    let arena = ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    carriers
        .iter()
        .map(|(_, carrier, levels)| {
            let symbol = explorer.generated_symbols.get(carrier.as_str()).copied();
            let expression = match symbol.and_then(|symbol| explorer.definitions[symbol.0]) {
                Some(DefinitionKind::Reach(expression)) => *expression,
                _ => return Err(format!("{carrier} is no reach property")),
            };
            scenarios
                .iter()
                .map(|scenario| {
                    let mut environment = explorer
                        .scenario_environment(scenario)
                        .map_err(|error| error.message)?;
                    let mut found = Vec::new();
                    paths(
                        &explorer,
                        expression,
                        *levels,
                        &mut environment,
                        &mut Vec::new(),
                        &mut found,
                    )?;
                    Ok(found)
                })
                .collect()
        })
        .collect()
}

fn paths<'a>(
    explorer: &Explorer<'a>,
    expression: ExprId,
    levels: usize,
    environment: &mut Environment<'a>,
    bound: &mut IndexPath,
    found: &mut Vec<IndexPath>,
) -> Result<(), String> {
    if levels == 0 {
        found.push(bound.clone());
        return Ok(());
    }
    let ExprKind::Quant {
        universal: true,
        binder,
        domain,
        value,
    } = &explorer.model.expression(expression).kind
    else {
        return Err("the index set is not found".into());
    };
    let values = match explorer.eval(*domain, None, environment) {
        Ok(Value::Set(values)) => values,
        Ok(_) => return Err("the index set is not a set".into()),
        Err(error) => return Err(error.message),
    };
    for index in values.iter() {
        let mark = environment.mark();
        environment.bind(binder.0, Some(*index));
        bound.push(trace_value(explorer, index));
        let inner = paths(explorer, *value, levels - 1, environment, bound, found);
        bound.pop();
        environment.truncate(mark);
        inner?;
    }
    Ok(())
}

pub(super) fn join(model: &core::Model, checked: &Checked, report: &mut Report) {
    let witness = |job: &JobReport| {
        job.actual == Actual::Witness && checked.names.job_owner(&job.property) != job.property
    };
    if !report.jobs.iter().any(witness) {
        report.join_indexed_reaches(&|_| None);
        return;
    }
    let arena = ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    report.join_indexed_reaches(&|job| {
        let symbol = explorer.generated_symbols.get(job.property.as_str())?;
        let Some(DefinitionKind::Reach(expression)) = explorer.definitions[symbol.0] else {
            return None;
        };
        let values = trace::replay_changes(job.trace.as_ref()?).ok()?;
        let last = explorer.state_from_trace_values(values.last()?)?;
        let mut environment = explorer.scenario_environment(&job.scenario).ok()?;
        explorer
            .eval_bool(*expression, Some(&last), &mut environment)
            .ok()
    });
}
