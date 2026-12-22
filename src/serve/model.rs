use super::*;

pub(super) fn model_json_from_files(cache: &RevisionCache) -> String {
    cache.snapshot().model_json()
}

#[cfg(test)]
pub(super) fn model_json_from_sources(sources: &[(String, String)]) -> String {
    let names = sources
        .iter()
        .map(|(name, _)| name.clone())
        .collect::<Vec<_>>();
    let mut declarations = Vec::new();
    for (name, source) in sources {
        match parser::parse(name, source) {
            Ok(parsed) => declarations.extend(parsed),
            Err(error) => {
                return model_error_json(&names, "parse", &error.message, Some(&error.span));
            }
        }
    }
    let checked = match check::check(declarations.clone()) {
        Ok(checked) => checked,
        Err(error) => {
            return model_error_json(&names, "check", &error.message, Some(&error.span));
        }
    };
    let resolved = backend::resolve::resolve(&checked).ok();
    let texts = sources
        .iter()
        .map(|(name, text)| (name.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    model_json_checked(names, &texts, &declarations, &checked, resolved.as_ref())
}

pub(super) fn model_json_checked(
    names: Vec<String>,
    texts: &[(&str, &str)],
    declarations: &[crate::ast::Decl],
    checked: &check::Checked,
    resolved: Option<&backend::core::Model>,
) -> String {
    let table = &checked.names;
    let mut shorts = std::collections::HashMap::<&str, usize>::new();
    for declaration in &checked.declarations {
        if matches!(
            declaration.kind,
            crate::ast::DeclKind::Spec { .. } | crate::ast::DeclKind::Scenario { .. }
        ) {
            *shorts.entry(table.short(&declaration.name)).or_default() += 1;
        }
    }
    let shown = |name: &str| {
        let short = table.short(name);
        if shorts.get(short) == Some(&1) {
            short.to_owned()
        } else {
            table.qualified(name).to_owned()
        }
    };
    let scenarios = checked
        .declarations
        .iter()
        .filter(|declaration| matches!(declaration.kind, crate::ast::DeclKind::Scenario { .. }))
        .map(|declaration| shown(&declaration.name))
        .collect::<Vec<_>>();
    let run = plan::jobs(checked).ok().map(|jobs| {
        jobs.into_iter()
            .map(|job| job.scenario)
            .collect::<std::collections::BTreeSet<_>>()
    });
    let unrun_scenarios = checked
        .declarations
        .iter()
        .filter(|declaration| matches!(declaration.kind, crate::ast::DeclKind::Scenario { .. }))
        .filter(|declaration| {
            run.as_ref()
                .is_some_and(|run| !run.contains(&declaration.name))
        })
        .map(|declaration| shown(&declaration.name))
        .collect::<Vec<_>>();
    let scenarios = if scenarios.is_empty() {
        checked
            .declarations
            .iter()
            .filter(|declaration| matches!(declaration.kind, crate::ast::DeclKind::Spec { .. }))
            .map(|declaration| shown(&declaration.name))
            .collect::<Vec<_>>()
    } else {
        scenarios
    };
    #[derive(Serialize)]
    struct Model<'a> {
        protocol: &'static str,
        sources: &'a [String],
        scenarios: &'a [String],
        unrun_scenarios: &'a [String],
        model: Box<serde_json::value::RawValue>,
        refines: serde_json::Value,
        diagnostics: [(); 0],
    }
    let model = serde_json::value::RawValue::from_string(view::json(
        &view::analyze_resolved(checked, declarations, None, resolved, texts),
        &names,
    ))
    .expect("model view JSON is valid");
    json(&Model {
        protocol: PROTOCOL,
        sources: &names,
        scenarios: &scenarios,
        unrun_scenarios: &unrun_scenarios,
        model,
        refines: resolved.map_or(serde_json::Value::Array(vec![]), |resolved| {
            super::refinement::refines_json(checked, resolved, texts)
        }),
        diagnostics: [],
    })
}

pub(super) fn model_error_json(
    sources: &[String],
    stage: &str,
    message: &str,
    span: Option<&crate::ast::Span>,
) -> String {
    #[derive(Serialize)]
    struct ModelError<'a> {
        protocol: &'static str,
        sources: &'a [String],
        model: Option<()>,
        diagnostics: [Diagnostic<'a>; 1],
    }
    json(&ModelError {
        protocol: PROTOCOL,
        sources,
        model: None,
        diagnostics: [diagnostic(stage, message, span)],
    })
}
