use super::*;

pub(super) fn operator_hover(operator: &str) -> Option<&'static str> {
    match operator {
        "//" => Some(
            "a // b: Int\n\nFloor division. It rounds down: -7 // 2 is -4. The divisor must be positive.",
        ),
        "-" => {
            Some("a - b\n\nNumeric subtraction for Int operands; set difference for Set operands.")
        }
        _ => None,
    }
}

pub(super) fn hover_text(analysis: &Analysis, target: &Target) -> Option<String> {
    if let Target::Constructor(owner, variant) = target {
        return Some(format!(
            "constructor {}: {}",
            analysis.checked.names.display(variant),
            analysis
                .checked
                .names
                .display(&analysis.model.symbol(*owner).source_name)
        ));
    }
    if let Target::Let(name, _, _, ty) = target {
        return Some(format!("let {name}: {}", show_type(&analysis.model, ty)));
    }
    if let Target::Field(owner, field) = target {
        let ty = analysis.model.records[owner]
            .fields
            .iter()
            .find(|(name, _)| name == field)
            .map(|(_, ty)| ty)?;
        return Some(format!("field {field}: {}", show_type(&analysis.model, ty)));
    }
    let Target::Symbol(id) = target else {
        return None;
    };
    let symbol = analysis.model.symbol(*id);
    let ty = |value| show_type(&analysis.model, value);
    if symbol.kind == SymbolKind::Local {
        let label = local_label(analysis, symbol);
        return Some(format!(
            "{label} {}: {}",
            analysis.checked.names.display(&symbol.source_name),
            ty(symbol.ty.as_ref()?)
        ));
    }
    let declaration = source_declaration(analysis, symbol)?;
    match &declaration.kind {
        DeclKind::State { .. } => Some(format!(
            "state {}: {}",
            analysis.checked.names.display(&symbol.source_name),
            ty(symbol.ty.as_ref()?)
        )),
        DeclKind::Param(_) => Some(format!(
            "param {}: {}",
            analysis.checked.names.display(&symbol.source_name),
            ty(symbol.ty.as_ref()?)
        )),
        DeclKind::Const(..) => Some(format!(
            "const {}: {}",
            analysis.checked.names.display(&symbol.source_name),
            ty(symbol.ty.as_ref()?)
        )),
        DeclKind::Derived(expression) => {
            let source = analysis.sources.get(&expression.span.file)?;
            let start = utf16_to_byte(&source.text, expression.span.start);
            let end = utf16_to_byte(&source.text, expression.span.end);
            Some(format!(
                "derived {} = {}",
                analysis.checked.names.display(&symbol.source_name),
                &source.text[start..end]
            ))
        }
        DeclKind::Fn(..) => Some(signature_text(&analysis.model, *id, "fn", true)?),
        DeclKind::Action(..) => Some(action_hover(
            analysis,
            &declaration.name,
            signature_text(&analysis.model, *id, "action", false)?,
        )),
        DeclKind::Branch(..) => Some(action_hover(
            analysis,
            &declaration.name,
            signature_text(&analysis.model, *id, "branch", false)?,
        )),
        DeclKind::Update(parameters, _) => Some(format!(
            "update {}({})",
            analysis.checked.names.display(&declaration.name),
            parameters
                .iter()
                .map(|parameter| parameter.name.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        )),
        DeclKind::Property(kind, _) => {
            let expectations = property_expectations(&analysis.checked, &declaration.name);
            Some(format!(
                "{kind} {}\nexpectation: {}",
                analysis.checked.names.display(&declaration.name),
                if expectations.is_empty() {
                    "unspecified".into()
                } else {
                    expectations.join(", ")
                }
            ))
        }
        DeclKind::Enum(_) => Some(format!(
            "type {}",
            analysis.checked.names.display(&declaration.name)
        )),
        DeclKind::Record { constructor, .. } => {
            let fields = analysis.checked.records.get(&declaration.name)?;
            Some(format!(
                "type {} {{\n  {}({})\n}}",
                analysis.checked.names.display(&declaration.name),
                analysis.checked.names.display(constructor),
                fields
                    .fields
                    .iter()
                    .map(|(name, field)| format!(
                        "{name}: {}",
                        analysis
                            .checked
                            .names
                            .translate_text(&analysis.checked.types.show(*field))
                    ))
                    .collect::<Vec<_>>()
                    .join(", ")
            ))
        }
        DeclKind::Message(constructors) => Some(format!(
            "type {} {{\n{}\n}}",
            analysis.checked.names.display(&declaration.name),
            constructors
                .iter()
                .map(|constructor| {
                    let fields = analysis.checked.records[&declaration.name]
                        .constructor_fields(&constructor.name)
                        .unwrap();
                    if fields.is_empty() {
                        format!("  {}", analysis.checked.names.display(&constructor.name))
                    } else {
                        format!(
                            "  {}({})",
                            analysis.checked.names.display(&constructor.name),
                            fields
                                .iter()
                                .map(|(name, field)| format!(
                                    "{name}: {}",
                                    analysis
                                        .checked
                                        .names
                                        .translate_text(&analysis.checked.types.show(*field))
                                ))
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    }
                })
                .collect::<Vec<_>>()
                .join("\n")
        )),
        DeclKind::Init(_) => Some("init".into()),
        DeclKind::Step(_) => Some(action_hover(analysis, "step", "step".into())),
        DeclKind::Spec { .. } => Some(format!(
            "spec {}",
            analysis.checked.names.display(&declaration.name)
        )),
        DeclKind::Scenario { .. } => Some(format!(
            "scenario {}",
            analysis.checked.names.display(&declaration.name)
        )),
        DeclKind::Assume(_) => Some(format!(
            "assume {}",
            analysis.checked.names.display(&declaration.name)
        )),
    }
}

pub(super) fn local_label(
    analysis: &Analysis,
    symbol: &crate::backend::core::Symbol,
) -> &'static str {
    let Some(source) = analysis.sources.get(&symbol.origin.file) else {
        return "param";
    };
    let text = &source.text;
    let start = utf16_to_byte(text, symbol.origin.start);
    let end = utf16_to_byte(text, symbol.origin.end);
    if text[..start].trim_end().ends_with("let")
        && text[..start].len() > text[..start].trim_end().len()
    {
        "let"
    } else if text[end..].trim_start().starts_with(':') {
        "param"
    } else {
        "binder"
    }
}

pub(super) fn action_hover(analysis: &Analysis, name: &str, signature: String) -> String {
    let edges = crate::structure::action_edges(&analysis.checked.authored_declarations, name);
    let guard = analysis
        .checked
        .declarations
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Fn(function) if declaration.name == format!("$enabled${name}") => {
                Some(analysis.checked.display_expression(&function.body.value))
            }
            _ => None,
        })
        .map(|guard| format!("\n\nenabled guard:\nG({name}) = {guard}"))
        .unwrap_or_default();
    if edges.is_empty() {
        return format!("{signature}{guard}");
    }
    let edges = edges
        .iter()
        .enumerate()
        .map(|(index, edge)| {
            let label = crate::structure::edge_label(edge.condition.as_deref());
            let delta = crate::structure::delta_text(&edge.delta).replace('\n', "\n  ");
            format!("{}. {label}\n  {delta}", index + 1)
        })
        .collect::<Vec<_>>()
        .join("\n");
    format!("{signature}{guard}\n\nedges:\n{edges}")
}

pub(super) fn signature_text(
    model: &Model,
    id: SymbolId,
    kind: &str,
    result: bool,
) -> Option<String> {
    let symbol = model.symbol(id);
    let signature = symbol.signature.as_ref()?;
    let parameters = signature
        .parameters
        .iter()
        .map(|parameter| {
            let parameter = model.symbol(*parameter);
            format!(
                "{}: {}",
                model.names.display(&parameter.source_name),
                show_type(model, parameter.ty.as_ref().unwrap())
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    let suffix = if result {
        format!(" -> {}", show_type(model, &signature.result))
    } else {
        String::new()
    };
    Some(format!(
        "{kind} {}({parameters}){suffix}",
        model.names.display(&symbol.source_name)
    ))
}

pub(super) fn show_type(model: &Model, ty: &ValueType) -> String {
    show_type_memo(model, ty, &mut std::collections::BTreeMap::new())
}

fn show_type_memo(
    model: &Model,
    ty: &ValueType,
    memo: &mut std::collections::BTreeMap<ValueType, String>,
) -> String {
    let key = ty.clone();
    if let Some(value) = memo.get(&key) {
        return value.clone();
    }
    let result = match ty {
        ValueType::Variable(id) => format!("?{id}"),
        ValueType::Int => "Int".into(),
        ValueType::Bool => "Bool".into(),
        ValueType::String => "String".into(),
        ValueType::Enum(symbol) => model
            .names
            .display(&model.symbol(*symbol).source_name)
            .into(),
        ValueType::Record(symbol) => model
            .names
            .display(&model.symbol(*symbol).source_name)
            .into(),
        ValueType::Set(value) => format!("Set({})", show_type_memo(model, value, memo)),
        ValueType::List(value) => format!("List({})", show_type_memo(model, value, memo)),
        ValueType::Map(key, value) => {
            format!(
                "Map({}, {})",
                show_type_memo(model, key, memo),
                show_type_memo(model, value, memo)
            )
        }
        ValueType::Tuple(values) => format!(
            "({})",
            values
                .iter()
                .map(|value| show_type_memo(model, value, memo))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ValueType::Function(arguments, result) => format!(
            "fn({}) -> {}",
            arguments
                .iter()
                .map(|value| show_type_memo(model, value, memo))
                .collect::<Vec<_>>()
                .join(", "),
            show_type_memo(model, result, memo)
        ),
    };
    memo.insert(key, result.clone());
    result
}

pub(super) fn property_expectations(checked: &Checked, property: &str) -> Vec<String> {
    let mut values = BTreeSet::new();
    for declaration in &checked.declarations {
        let is_property =
            declaration.name == property && matches!(declaration.kind, DeclKind::Property(..));
        for expectation in &declaration.expectations {
            if is_property
                || expectation.properties && expectation.targets.iter().any(|name| name == property)
            {
                values.insert(outcome_name(&expectation.outcome).to_string());
            }
        }
    }
    values.into_iter().collect()
}

pub(super) fn outcome_name(outcome: &Outcome) -> &'static str {
    match outcome {
        Outcome::Holds => "Holds",
        Outcome::Counterexample => "Counterexample",
        Outcome::Witness => "Witness",
        Outcome::Unreachable => "Unreachable",
        Outcome::Deadlock => "Deadlock",
    }
}
