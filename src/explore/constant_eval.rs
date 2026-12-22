use super::*;

pub fn evaluate_constant(
    model: &core::Model,
    checked: &Checked,
    scenario: &str,
    name: &str,
) -> Result<EvaluatedConstant, RuntimeError> {
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    let symbol = model
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == name)
        .map(SymbolId)
        .expect("checked eval constant has a resolved symbol");
    let DefinitionKind::Value(expression) =
        explorer.definitions[symbol.0].expect("checked eval constant has a definition")
    else {
        unreachable!("eval declaration is a value")
    };
    let mut environment = explorer.scenario_environment(scenario)?;
    for parameter in &model.expression(*expression).effect.parameters {
        if environment[parameter.0].is_some() {
            continue;
        }
        let parameter_name = &model.symbol(*parameter).source_name;
        let scenarios = checked
            .declarations
            .iter()
            .filter_map(|declaration| {
                let ast::DeclKind::Scenario { values, .. } = &declaration.kind else {
                    return None;
                };
                values
                    .iter()
                    .any(|(name, _)| name == parameter_name)
                    .then(|| checked.names.display(&declaration.name).to_string())
            })
            .collect::<Vec<_>>();
        let scenarios = if scenarios.is_empty() {
            "no scenarios bind it".into()
        } else {
            format!("scenarios that bind it: {}", scenarios.join(", "))
        };
        return Err(RuntimeError {
            stop: None,
            message: format!(
                "parameter {} is unbound; {scenarios}",
                checked.names.display(parameter_name)
            ),
            source: model.expression(*expression).origin.clone(),
        });
    }
    let value = explorer.eval(*expression, None, &mut environment)?;
    let ty = model.symbol(symbol).ty.as_ref().expect("checked eval type");
    let mut value = trace_value(&explorer, &value);
    trace::translate_value_names(&mut value, &checked.names);
    Ok(EvaluatedConstant {
        value,
        type_name: model.show_type(ty),
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum At2253 {
    Holds,
    PartNotChecked,
    Unknown,
}

pub fn at_message_2253(model: &core::Model, checked: &Checked, jobs: &[Job]) -> Vec<At2253> {
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    jobs.iter()
        .map(|job| match job.kind.as_str() {
            "temporal" => match liveness::holds_at_2253(&explorer, job) {
                Some(true) => At2253::Holds,
                Some(false) => At2253::PartNotChecked,
                None => At2253::Unknown,
            },
            "refinement_fairness" => At2253::Holds,
            _ => At2253::Unknown,
        })
        .collect()
}
