use super::*;

pub(super) type Case = (String, String, Vec<(String, Expr)>, Span);

impl Planner<'_> {
    pub(super) fn cases(&self) -> Result<Vec<Case>> {
        let specs: Vec<_> = self
            .model
            .declarations
            .iter()
            .filter(|d| matches!(d.kind, DeclKind::Spec { .. }))
            .collect();
        let params: Vec<_> = self
            .model
            .declarations
            .iter()
            .filter(|d| matches!(d.kind, DeclKind::Param(_)))
            .collect();
        let mut cases = vec![];
        for spec in specs {
            let runs = match &spec.kind {
                DeclKind::Spec { runs, .. } => runs
                    .iter()
                    .flat_map(|run| run.scenarios.iter().map(|scenario| scenario.name.as_str()))
                    .collect::<BTreeSet<_>>(),
                _ => unreachable!(),
            };
            let scenarios: Vec<_> = self
                .model
                .declarations
                .iter()
                .filter(|d| match &d.kind {
                    DeclKind::Scenario {
                        spec: Some(owner), ..
                    } => owner == &spec.name,
                    DeclKind::Scenario { spec: None, .. } => {
                        runs.is_empty() || runs.contains(d.name.as_str())
                    }
                    _ => false,
                })
                .collect();
            if scenarios.is_empty() {
                if !params.is_empty() {
                    return Err(spec
                        .span
                        .error("parameterized spec needs a scenario supplying its inputs"));
                }
                cases.push((
                    spec.name.clone(),
                    spec.name.clone(),
                    Vec::new(),
                    spec.span.clone(),
                ));
            } else {
                for scenario in scenarios {
                    if let DeclKind::Scenario { values, .. } = &scenario.kind {
                        cases.push((
                            scenario.name.clone(),
                            spec.name.clone(),
                            values.clone(),
                            scenario.span.clone(),
                        ));
                    }
                }
            }
        }
        Ok(cases)
    }
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub(crate) fn scenario_names(model: &Checked) -> Result<Vec<String>> {
    let mut names = Vec::new();
    for (scenario, ..) in planner::planner(model, true).cases()? {
        if !names.contains(&scenario) {
            names.push(scenario);
        }
    }
    Ok(names)
}
