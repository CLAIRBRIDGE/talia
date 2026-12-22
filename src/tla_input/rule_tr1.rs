use super::ast::{DefBody, Expr, Kind};
use super::cfg::Value;
use super::load::Model;
use super::scope::Global;
use super::{Place, annot::Target};

#[derive(Clone, Debug)]
pub struct Tr1 {
    pub var: String,
    pub none: String,
    pub map: bool,
    pub at: Place,
    pub invariant: String,
}

pub fn candidates(model: &Model) -> Vec<Tr1> {
    let mut found: Vec<Tr1> = Vec::new();
    for name in &model.def_order {
        let Some(def) = model.defs.get(name) else {
            continue;
        };
        if !def.params.is_empty() || !name.to_lowercase().contains("type") {
            continue;
        }
        let DefBody::Expr(body) = &def.body else {
            continue;
        };
        let mut conjuncts = Vec::new();
        flatten(model, body, &mut conjuncts, &mut vec![name.clone()]);
        for conjunct in conjuncts {
            let Some((var, none, map)) = shape(model, conjunct) else {
                continue;
            };
            let annotated = model
                .declared
                .iter()
                .any(|item| item.target == Target::Variable(var.clone()));
            if annotated || found.iter().any(|known| known.var == var) {
                continue;
            }
            found.push(Tr1 {
                var,
                none,
                map,
                at: conjunct.at.clone(),
                invariant: name.clone(),
            });
        }
    }
    found
}

fn flatten<'m>(model: &'m Model, e: &'m Expr, out: &mut Vec<&'m Expr>, seen: &mut Vec<String>) {
    match &e.kind {
        Kind::Junction(true, items) => {
            for item in items {
                flatten(model, item, out, seen);
            }
        }
        Kind::Binary(op, a, b) if op == "/\\" => {
            flatten(model, a, out, seen);
            flatten(model, b, out, seen);
        }
        Kind::Name(name, args) if args.is_empty() && !seen.contains(name) => {
            match model.def_named(name).map(|def| (&def.params, &def.body)) {
                Some((params, DefBody::Expr(body))) if params.is_empty() => {
                    seen.push(name.clone());
                    flatten(model, body, out, seen);
                }
                _ => out.push(e),
            }
        }
        _ => out.push(e),
    }
}

fn shape(model: &Model, e: &Expr) -> Option<(String, String, bool)> {
    let Kind::Binary(op, x, set) = &e.kind else {
        return None;
    };
    if op != "\\in" {
        return None;
    }
    let Kind::Name(var, args) = &x.kind else {
        return None;
    };
    if !args.is_empty() || !model.variables.iter().any(|(known, _)| known == var) {
        return None;
    }
    let (set, map) = match &set.kind {
        Kind::FnSet(_, range) => (&**range, true),
        _ => (&**set, false),
    };
    let none = union_with_constant(model, set, &mut Vec::new())?;
    Some((var.clone(), none, map))
}

fn union_with_constant(model: &Model, set: &Expr, seen: &mut Vec<String>) -> Option<String> {
    match &set.kind {
        Kind::Binary(op, a, b) if op == "\\cup" => [b, a]
            .into_iter()
            .find_map(|side| lone_constant(model, side)),
        Kind::Name(name, args) if args.is_empty() && !seen.contains(name) => {
            let def = model.def_named(name)?;
            let DefBody::Expr(body) = &def.body else {
                return None;
            };
            if !def.params.is_empty() {
                return None;
            }
            seen.push(name.clone());
            union_with_constant(model, body, seen)
        }
        _ => None,
    }
}

fn lone_constant(model: &Model, side: &Expr) -> Option<String> {
    let Kind::SetEnum(items) = &side.kind else {
        return None;
    };
    let [item] = items.as_slice() else {
        return None;
    };
    let Kind::Name(name, args) = &item.kind else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    match model.global(name, &item.at) {
        Ok(Global::Const(_, Value::Model(value))) => {
            let typed = super::cfg::typed_model_value(value);
            (!typed).then(|| name.clone())
        }
        _ => None,
    }
}
