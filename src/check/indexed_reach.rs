use super::*;

pub(crate) fn refused_in(
    model: &Checked,
    function: &str,
    spec: &str,
    scenario: &str,
) -> Option<String> {
    let symmetry = model
        .symmetries
        .iter()
        .find(|symmetry| symmetry.spec == spec && symmetry.scenario == scenario)?;
    let parts = model.names.indexed_reach_properties(function, scenario)?;
    for part in parts {
        let Some(declaration) = model.declarations.iter().find(|d| &d.name == part) else {
            continue;
        };
        for set in &symmetry.sets {
            let mut named = None;
            symmetry::visit::visit_declaration(declaration, &mut |expression| {
                if named.is_none()
                    && let ExprKind::Name(name) = &expression.kind
                    && set.constructors.contains(name)
                {
                    named = Some(name.clone());
                }
            });
            if let Some(constructor) = named {
                return Some(format!(
                    "{} is named in symmetric, and the reach at one index names {constructor}",
                    set.name
                ));
            }
        }
    }
    None
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub(super) fn expand(
    mut checked: Checked,
    mut declarations: Vec<Decl>,
    names: crate::modules::NameTable,
) -> Checked {
    let carriers = checked.names.indexed_reach_carriers();
    let (added, names, mut causes, built) = added_properties(&checked, &declarations, names);
    if built {
        declarations.extend(added);
        match pipeline::check_with_prelude(declarations, names) {
            Ok(expanded) => checked = expanded,
            Err(error) => {
                for (function, ..) in &carriers {
                    causes.insert(
                        function.clone(),
                        format!(
                            "the model with the reach of each index does not check ({})",
                            error.message
                        ),
                    );
                }
            }
        }
    }
    for (function, cause) in causes {
        if !checked.names.indexed_reach_built(&function) {
            checked.names.set_indexed_reach_cause(&function, cause);
        }
    }
    checked
}

#[cfg(not(any(feature = "native", target_arch = "wasm32")))]
pub(super) fn expand(
    checked: Checked,
    _declarations: Vec<Decl>,
    _names: crate::modules::NameTable,
) -> Checked {
    checked
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
fn added_properties(
    checked: &Checked,
    declarations: &[Decl],
    mut names: crate::modules::NameTable,
) -> (
    Vec<Decl>,
    crate::modules::NameTable,
    BTreeMap<String, String>,
    bool,
) {
    let carriers = checked.names.indexed_reach_carriers();
    let mut causes = BTreeMap::new();
    let each = |cause: String| -> BTreeMap<String, String> {
        carriers
            .iter()
            .map(|(function, ..)| (function.clone(), cause.clone()))
            .collect()
    };
    let scenarios = match crate::plan::scenario_names(checked) {
        Ok(scenarios) => scenarios,
        Err(error) => {
            let cause = format!("the scenarios cannot be read ({})", error.message);
            return (Vec::new(), names, each(cause), false);
        }
    };
    let model = match crate::backend::resolve::resolve(checked) {
        Ok(model) => model,
        Err(error) => {
            let cause = format!("the index sets cannot be read ({})", error.message);
            return (Vec::new(), names, each(cause), false);
        }
    };
    let paths = crate::explore::indexed_jobs::indexed_reach::index_paths(
        &model, checked, &carriers, &scenarios,
    );
    let mut added = Vec::new();
    let mut built = false;
    for ((function, carrier, _), paths) in carriers.iter().zip(paths) {
        let Some(carrier) = declarations.iter().find(|d| &d.name == carrier) else {
            causes.insert(function.clone(), "its index sets have no property".into());
            continue;
        };
        let paths = match paths {
            Ok(paths) => paths,
            Err(error) => {
                let cause = format!("an index set cannot be read without a state ({error})");
                causes.insert(function.clone(), cause);
                continue;
            }
        };
        let mut serials = Vec::<Vec<String>>::new();
        let mut properties = Vec::new();
        let mut jobs = Vec::new();
        for paths in &paths {
            let mut of_scenario = Vec::new();
            for path in paths {
                let texts = path
                    .iter()
                    .map(crate::trace::Value::human)
                    .collect::<Vec<_>>();
                let serial = serials.iter().position(|known| known == &texts);
                let serial = serial.unwrap_or_else(|| {
                    serials.push(texts.clone());
                    properties.push(index_property(checked, carrier, function, path));
                    serials.len() - 1
                });
                let name = crate::modules::NameTable::indexed_reach_name(function, serial);
                of_scenario.push((name, names.indexed_job_label(function, &texts)));
            }
            jobs.push(of_scenario);
        }
        let Some(properties) = properties.into_iter().collect::<Option<Vec<_>>>() else {
            let cause = "an index value is not an integer, a Boolean, a string or an enum value";
            causes.insert(function.clone(), cause.into());
            continue;
        };
        for (serial, mut property) in properties.into_iter().enumerate() {
            property.name = crate::modules::NameTable::indexed_reach_name(function, serial);
            let label = format!("indexed-reach:{serial}");
            if let DeclKind::Property(_, body) = &mut property.kind {
                crate::modules::source_spans::expr(&mut body.value, &mut |span| {
                    let node = match &span.node {
                        Some(node) => format!("{label}/{node}"),
                        None => label.clone(),
                    };
                    span.node = Some(node.into());
                });
            }
            added.push(property);
        }
        for (scenario, of_scenario) in scenarios.iter().zip(jobs) {
            names.set_indexed_reach(function, scenario, of_scenario);
            built = true;
        }
    }
    (added, names, causes, built)
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
fn index_property(
    checked: &Checked,
    carrier: &Decl,
    function: &str,
    path: &[crate::trace::Value],
) -> Option<Decl> {
    let DeclKind::Property(kind, body) = &carrier.kind else {
        return None;
    };
    let mut body = body.clone();
    let literals = path
        .iter()
        .enumerate()
        .map(|(level, value)| {
            let span = carrier
                .span
                .generated(format_args!("fixed-index-value:{level}"));
            index_literal(checked, value, span)
        })
        .collect::<Option<Vec<_>>>()?;
    if !body.bindings.is_empty() {
        return None;
    }
    fix_indexes(&mut body.value, &mut literals.into_iter())?;
    Some(Decl {
        name: function.to_string(),
        kind: DeclKind::Property(kind.clone(), body),
        expectations: vec![],
        allowances: vec![],
        ..carrier.clone()
    })
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
fn fix_indexes(expression: &mut Expr, values: &mut dyn Iterator<Item = Expr>) -> Option<()> {
    let Some(literal) = values.next() else {
        return Some(());
    };
    let span = expression.span.clone();
    let ExprKind::Quant {
        universal,
        binder,
        pattern: None,
        value,
        temporal: false,
        ..
    } = &mut expression.kind
    else {
        return None;
    };
    if !*universal || !value.bindings.is_empty() {
        return None;
    }
    *universal = false;
    fix_indexes(&mut value.value, values)?;
    let binary = |operator: &str, left: Expr, right: Expr, label: &str| Expr {
        kind: ExprKind::Binary(operator.into(), Box::new(left), Box::new(right)),
        span: span.generated(label),
    };
    let index = Expr {
        kind: ExprKind::Name(binder.clone()),
        span: span.generated("fixed-index"),
    };
    let placeholder = Expr {
        kind: ExprKind::Bool(false),
        span: span.clone(),
    };
    let inner = std::mem::replace(&mut value.value, placeholder);
    let fixed = binary("==", index, literal, "fixed-index-is");
    value.value = binary("&&", fixed, inner, "at-fixed-index");
    Some(())
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
fn index_literal(checked: &Checked, value: &crate::trace::Value, span: Span) -> Option<Expr> {
    use crate::trace::Value;
    let kind = match value {
        Value::Bool(value) => ExprKind::Bool(*value),
        Value::Int(value) => match value.strip_prefix('-') {
            Some(positive) => ExprKind::Unary(
                "-".into(),
                Box::new(Expr {
                    kind: ExprKind::Int(positive.to_string()),
                    span: span.generated("value"),
                }),
            ),
            None => ExprKind::Int(value.clone()),
        },
        Value::String(value) => ExprKind::String(value.clone()),
        Value::Atom(name) if checked.constructors.contains_key(name) => {
            ExprKind::Name(name.clone())
        }
        _ => return None,
    };
    Some(Expr { kind, span })
}
