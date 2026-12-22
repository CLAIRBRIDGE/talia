use super::*;

fn property_form<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    normalize: bool,
) -> Option<core::StoppedForm> {
    let property = explorer.model.symbols.iter().position(|symbol| {
        symbol.source_name == job.property && symbol.kind == SymbolKind::Property
    })?;
    let Some(DefinitionKind::Value(expression)) = explorer.definitions[property] else {
        return None;
    };
    Some(explorer.model.stopped_form(*expression, normalize))
}

pub(in crate::explore) fn stopped_not_checked<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    normalize: bool,
) -> bool {
    !graph.constraint_stopped.is_empty()
        && property_form(explorer, job, normalize).is_some_and(|form| form.rest)
}

pub(in crate::explore) fn stopped_always<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    job: &Job,
    normalize: bool,
) -> StartDecision {
    let Some(form) = property_form(explorer, job, normalize) else {
        return StartDecision::Open;
    };
    if form.always.is_empty() {
        return StartDecision::Open;
    }
    let store = FormulaStore::new(explorer, &job.scenario);
    for state in 0..graph.states.len() {
        if timed_out(graph) {
            return StartDecision::Cut;
        }
        let values = match graph_state(explorer, graph, state) {
            Ok(values) => values,
            Err(error) => return StartDecision::AlwaysFault(error.to_string()),
        };
        for (body, wanted) in &form.always {
            match store.eval(&ExpressionRef::plain(*body), Some(&values)) {
                Ok(Value::Bool(value)) if value == *wanted => {}
                Ok(_) => {
                    return if state < graph.initial_count {
                        StartDecision::InitialViolation(state)
                    } else {
                        StartDecision::AlwaysViolation(state)
                    };
                }
                Err(error) => return StartDecision::AlwaysFault(error.to_string()),
            }
        }
    }
    StartDecision::Open
}
