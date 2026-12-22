use super::*;

pub fn global_name(d: &Decl) -> String {
    if let Some(target) = d.name.strip_prefix("$enabled$") {
        let target = target
            .chars()
            .map(|character| {
                if character.is_ascii_alphanumeric() || character == '_' {
                    character
                } else {
                    '_'
                }
            })
            .collect::<String>();
        return format!("TaliaEnabled_{target}");
    }
    let prefix = match d.kind {
        DeclKind::State { .. } | DeclKind::Param(_) => "v_",
        DeclKind::Action(..) => "action_",
        DeclKind::Update(..) => "update_",
        DeclKind::Branch(..) => "branch_",
        DeclKind::Spec { .. } => "spec_",
        _ => "def_",
    };
    match d.kind {
        DeclKind::Init(_) => "Init".into(),
        DeclKind::Step(_) => "Next".into(),
        _ => format!("{prefix}{}", d.name),
    }
}

pub fn negative_literal(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Unary(op, value) if op == "-" && matches!(value.kind, ExprKind::Int(_)))
}

pub fn scenario_override(e: &Expr) -> bool {
    negative_literal(e)
        || matches!(&e.kind, ExprKind::Call(callee, values)
            if crate::check::call_name(callee).as_deref() == Some("set.of")
                && values.iter().any(scenario_override))
        || matches!(&e.kind, ExprKind::Call(callee, _)
            if matches!(crate::check::call_name(callee).as_deref(), Some("list.of" | "list.empty")))
        || matches!(&e.kind, ExprKind::Tuple(_))
        || matches!(&e.kind, ExprKind::Record { .. })
        || matches!(&e.kind, ExprKind::MapLiteral { .. })
}

pub fn holds_string(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::String(_) => true,
        ExprKind::Parenthesized(value) | ExprKind::Unary(_, value) => holds_string(value),
        ExprKind::Call(_, values) | ExprKind::Tuple(values) => values.iter().any(holds_string),
        ExprKind::Record { fields, .. } => fields.iter().any(|(_, value, _)| holds_string(value)),
        ExprKind::MapLiteral { entries, .. } => entries
            .iter()
            .any(|(key, value)| holds_string(key) || holds_string(value)),
        _ => false,
    }
}

pub fn apalache_override(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Call(callee, values) => {
            let name = crate::check::call_name(callee);
            (values.is_empty() && matches!(name.as_deref(), Some("set.empty" | "set.of")))
                || values.iter().any(apalache_override)
        }
        ExprKind::Tuple(values) => values.iter().any(apalache_override),
        ExprKind::Record { fields, .. } => {
            fields.iter().any(|(_, value, _)| apalache_override(value))
        }
        ExprKind::MapLiteral { entries, .. } => entries
            .iter()
            .any(|(key, value)| apalache_override(key) || apalache_override(value)),
        _ => false,
    }
}

pub fn input_name(model: &Checked, scenario: &str, parameter: &str) -> String {
    let index = |name| {
        model
            .declarations
            .iter()
            .position(|d| d.name == name)
            .unwrap()
    };
    format!("input_{}_{}", index(scenario), index(parameter))
}

pub fn symmetry_model_value(model: &Checked, enum_name: &str, constructor: &str) -> String {
    let declaration = model
        .declarations
        .iter()
        .find(|declaration| declaration.name == enum_name)
        .expect("checked symmetric enum");
    let generated = global_name(declaration);
    format!(
        "{}_{}",
        generated.strip_prefix("def_").unwrap_or(&generated),
        constructor
    )
}

pub fn tlc_model_values(model: &Checked) -> Vec<String> {
    let mut seen = BTreeSet::new();
    model
        .enums
        .iter()
        .flat_map(|(enum_name, constructors)| {
            constructors
                .iter()
                .map(|constructor| symmetry_model_value(model, enum_name, constructor))
        })
        .filter(|value| seen.insert(value.clone()))
        .collect()
}

pub fn constraint_operator(generated_spec: &str) -> String {
    format!("TaliaConstraint_{generated_spec}")
}

pub fn action_constraint_operator(generated_spec: &str) -> String {
    format!("TaliaActionConstraint_{generated_spec}")
}

pub fn view_operator(generated_spec: &str) -> String {
    format!("TaliaView_{generated_spec}")
}
