use super::Place;
use super::ast::{DefBody, Expr, Kind};
use super::load::Model;

#[derive(Clone, Debug)]
pub struct Tr2 {
    pub def: String,
    pub name: String,
    pub at: Place,
}

pub fn candidates(model: &Model) -> Vec<Tr2> {
    let mut found = Vec::new();
    for name in &model.def_order {
        let Some(def) = model.defs.get(name) else {
            continue;
        };
        let DefBody::Expr(body) = &def.body else {
            continue;
        };
        if !def.params.is_empty() || !matches!(&body.kind, Kind::Binary(op, ..) if op == "\\cup") {
            continue;
        }
        let mut parts = Vec::new();
        union_parts(body, &mut parts);
        if parts.iter().all(|part| part_label(part).is_some()) {
            found.push(Tr2 {
                def: name.clone(),
                name: super::names::pascal(name),
                at: body.at.clone(),
            });
        }
    }
    found
}

pub fn union_parts<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    match &e.kind {
        Kind::Binary(op, a, b) if op == "\\cup" => {
            union_parts(a, out);
            union_parts(b, out);
        }
        _ => out.push(e),
    }
}

pub fn part_label(part: &Expr) -> Option<String> {
    match &part.kind {
        Kind::Name(name, args) if args.is_empty() => Some(super::names::pascal(name)),
        Kind::SetEnum(items)
            if !items.is_empty()
                && items
                    .iter()
                    .all(|item| matches!(item.kind, Kind::Num(_) | Kind::Str(_))) =>
        {
            Some(String::new())
        }
        _ => None,
    }
}
