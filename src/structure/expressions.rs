use super::*;

pub fn binder_text(name: &str, pattern: Option<&crate::ast::Pattern>) -> String {
    if let Some(crate::ast::Pattern::Tuple(elements)) = pattern {
        return format!(
            "({})",
            elements
                .iter()
                .map(|element| binder_text(element.constructor_name(), Some(element)))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    let Some(crate::ast::Pattern::Constructor { name, fields, rest }) = pattern else {
        return name.to_string();
    };
    let mut items = fields
        .iter()
        .map(|field| {
            if field.name == field.binding {
                field.name.clone()
            } else {
                format!("{}: {}", field.name, field.binding)
            }
        })
        .collect::<Vec<_>>();
    if *rest {
        items.push("..".into());
    }
    format!("{name}({})", items.join(", "))
}

pub fn expression_text(expression: &Expr) -> String {
    render::render(expression)
}

mod render;

pub(super) fn is_name(pattern: &crate::ast::Pattern, name: &str) -> bool {
    matches!(pattern, crate::ast::Pattern::Name(pattern) if pattern == name)
}
