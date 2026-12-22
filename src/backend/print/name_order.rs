use super::*;
use crate::plan::name_order::{Class, Item, classify};
use std::collections::BTreeSet;

pub(super) fn written(module: &Module) -> ast::Result<Option<Vec<Item>>> {
    let Some(items) = &module.name_order else {
        return Ok(None);
    };
    let (late_items, ordered): (Vec<&Item>, Vec<&Item>) =
        items.iter().partition(|item| matches!(item, Item::Late(_)));
    let listed = ordered
        .iter()
        .map(|item| item.text())
        .collect::<BTreeSet<_>>();
    let mut late = late_items
        .iter()
        .map(|item| item.text().to_string())
        .collect::<BTreeSet<_>>();
    for name in super::super::name_order::compared_names(module) {
        if listed.contains(name.as_str()) || late.contains(&name) {
            continue;
        }
        if classify(&name, &Default::default()) != Class::Literal {
            return Err(module.expressions[0].origin.error(format!(
                "internal error: the TLA+ text compares the name {}, which is not in Talia's \
                 order of names",
                quote(&name)
            )));
        }
        late.insert(name);
    }
    Ok(Some(
        (ordered.into_iter().cloned())
            .chain(late.into_iter().map(Item::Late))
            .collect(),
    ))
}

pub(super) fn lines(module: &Module) -> ast::Result<Vec<String>> {
    let Some(items) = written(module)? else {
        return Ok(vec![]);
    };
    let written = items
        .iter()
        .map(|item| match item {
            Item::Field(name) => format!("[{name} |-> TRUE]"),
            Item::Numeral(name) => name.clone(),
            Item::Literal(name) | Item::Late(name) => quote(name),
        })
        .collect::<Vec<_>>();
    Ok(vec![
        "TaliaNameOrder ==".into(),
        format!("  <<{}>>", written.join(",\n  ")),
        String::new(),
    ])
}
