use super::*;

pub(super) fn run_eval(args: EvalArgs) -> Result<(), String> {
    let expression = talia::parser::parse_expression("<eval>", &args.expression)
        .map_err(|error| error.to_string())?;
    let provider = modules::DiskProvider::new_fetching(&args.entry)?;
    let (project, eval_name) =
        modules::load_with_expression(&provider, provider.entry(), expression)
            .map_err(|error| error.to_string())?;
    let checked = check::check_with_names(project.declarations, project.names)
        .map_err(|error| error.to_string())?;
    if args.scenario.is_none()
        && !checked
            .declarations
            .iter()
            .any(|declaration| matches!(declaration.kind, talia::ast::DeclKind::Scenario { .. }))
    {
        let source =
            talia::backend::resolve::resolve(&checked).map_err(|error| error.to_string())?;
        talia::explore::evaluate_constant(&source, &checked, "main", &eval_name)
            .map_err(|error| error.to_string())?;
    }
    let compilation =
        talia::backend::compile(&checked, "Model").map_err(|error| error.to_string())?;
    let requested = args.scenario.iter().cloned().collect::<Vec<_>>();
    let selected = plan::select_jobs(
        &checked,
        &compilation.artifacts.jobs,
        &plan::SelectionRequest {
            scenario: requested,
            property: Vec::new(),
        },
    )?;
    let mut scenarios = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for job in &selected.selected {
        if seen.insert(&job.scenario) {
            scenarios.push(job.scenario.clone());
        }
    }
    let mut results = Vec::new();
    for scenario in &scenarios {
        let result =
            talia::explore::evaluate_constant(&compilation.source, &checked, scenario, &eval_name)
                .map_err(|error| error.to_string())?;
        results.push((scenario, result));
    }
    let Some((_first_scenario, first)) = results.first() else {
        return Err("scenario selection matched no evaluation context".into());
    };
    if results.iter().skip(1).any(|(_, result)| result != first) {
        let values = results
            .iter()
            .map(|(scenario, result)| {
                format!(
                    "{}: {}",
                    checked.names.display(scenario),
                    result.value.human()
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        return Err(format!("{values}; pick one with --scenario"));
    }
    if args.json {
        println!(
            "{}",
            serde_json::json!({"value": &first.value, "type": &first.type_name})
        );
    } else {
        println!("{}", first.value.human());
    }
    Ok(())
}
