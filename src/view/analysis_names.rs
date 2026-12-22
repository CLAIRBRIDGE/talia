use super::*;

pub(super) fn property_names(
    block: &Block,
    states: &BTreeSet<String>,
    functions: &BTreeMap<&str, &Block>,
    visiting: &mut BTreeSet<String>,
    names: &mut BTreeSet<String>,
) {
    let mut calls = Vec::new();
    for expression in block
        .bindings
        .iter()
        .map(|(_, binding)| binding)
        .chain([&block.value])
    {
        flow::walk(expression, &mut |expression| match &expression.kind {
            ExprKind::Name(name) | ExprKind::Prime(name) if states.contains(name) => {
                names.insert(name.clone());
            }
            ExprKind::Call(callee, _) => {
                if let ExprKind::Name(name) = &callee.kind {
                    calls.push(name.clone());
                }
            }
            _ => {}
        });
    }
    for name in calls {
        if let Some(body) = functions.get(name.as_str())
            && visiting.insert(name.clone())
        {
            property_names(body, states, functions, visiting, names);
        }
    }
}

pub(super) fn type_text(syntax: &TypeSyntax) -> String {
    if let Some(range) = &syntax.range {
        return format!(
            "{}..{}",
            structure::expression_text(&range.0),
            structure::expression_text(&range.1)
        );
    }
    let arguments = syntax.args.iter().map(type_text).collect::<Vec<_>>();
    if syntax.name == "$Tuple" {
        return format!("({})", arguments.join(", "));
    }
    if arguments.is_empty() {
        syntax.name.clone()
    } else {
        format!("{}({})", syntax.name, arguments.join(", "))
    }
}
