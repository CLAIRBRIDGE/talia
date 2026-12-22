use super::ast::{Binder, Def, DefBody, Expr, Kind, Pattern};
use super::cfg::Constant;
use super::load::Model;

pub(super) fn rewrite(model: &mut Model) {
    let lengths: Vec<(String, usize)> = model
        .defs
        .iter()
        .filter_map(|(name, def)| match &def.body {
            DefBody::Expr(Expr {
                kind: Kind::Tuple(items),
                ..
            }) if def.params.is_empty() && !named_by_cfg(model, name) => {
                Some((name.clone(), items.len()))
            }
            _ => None,
        })
        .collect();
    if lengths.is_empty() {
        return;
    }
    for def in model.defs.values_mut() {
        let mut bound = def_names(def);
        match &mut def.body {
            DefBody::Expr(e) | DefBody::Function(_, e) => walk(e, &lengths, &mut bound),
            DefBody::Instance(_) => {}
        }
    }
    for (_, e) in &mut model.assumes {
        walk(e, &lengths, &mut Vec::new());
    }
}

fn named_by_cfg(model: &Model, name: &str) -> bool {
    model.cfg.constants.iter().any(|entry| match entry {
        Constant::Value(constant, _, _) | Constant::Replace(constant, _, _) => constant == name,
    }) || model
        .cfg
        .scoped
        .iter()
        .any(|(constant, ..)| constant == name)
        || model
            .cfg
            .scoped_values
            .iter()
            .any(|(constant, ..)| constant == name)
}

fn walk(e: &mut Expr, lengths: &[(String, usize)], bound: &mut Vec<String>) {
    if let Kind::Quant(forall, binders, body) = &e.kind
        && let [
            Binder {
                pattern: Pattern::Name(i),
                domain: Some(domain),
                ..
            },
        ] = binders.as_slice()
        && let Kind::Unary(op, of) = &domain.kind
        && op == "DOMAIN"
        && let Kind::Name(t, none) = &of.kind
        && none.is_empty()
        && !bound.contains(t)
        && let Some((_, n)) = lengths.iter().find(|(name, _)| name == t)
    {
        let at = e.at.clone();
        let mut parts = Vec::new();
        for k in 1..=*n {
            let mut part = (**body).clone();
            replace(&mut part, i, k as i64);
            parts.push(part);
        }
        let whole = (**of).clone();
        let forall = *forall;
        e.kind = if parts.is_empty() {
            Kind::Bool(forall)
        } else {
            let same = Expr::new(
                Kind::Binary("=".into(), Box::new(whole.clone()), Box::new(whole)),
                at.clone(),
            );
            Kind::Junction(
                true,
                vec![same, Expr::new(Kind::Junction(forall, parts), at)],
            )
        };
    }
    let mark = bound.len();
    match &e.kind {
        Kind::Quant(_, binders, _) | Kind::SetMap(_, binders) | Kind::FnCons(binders, _) => {
            bound.extend(binders.iter().flat_map(names))
        }
        Kind::SetFilter(binder, _) | Kind::Choose(binder, _) => bound.extend(names(binder)),
        Kind::Lambda(params, _) => bound.extend(params.iter().cloned()),
        Kind::Let(defs, _) => {
            for def in defs {
                bound.push(def.name.clone());
                bound.extend(def_names(def));
            }
        }
        _ => {}
    }
    for child in super::expr_walk::children_mut(e) {
        walk(child, lengths, bound);
    }
    bound.truncate(mark);
}

fn def_names(def: &Def) -> Vec<String> {
    let mut out: Vec<String> = def.params.iter().map(|(name, _)| name.clone()).collect();
    if let DefBody::Function(binders, _) = &def.body {
        out.extend(binders.iter().flat_map(names));
    }
    out
}

fn names(binder: &Binder) -> Vec<String> {
    match &binder.pattern {
        Pattern::Name(name) => vec![name.clone()],
        Pattern::Tuple(names) => names.clone(),
    }
}

fn replace(e: &mut Expr, i: &str, k: i64) {
    if matches!(&e.kind, Kind::Name(name, none) if name == i && none.is_empty()) {
        e.kind = Kind::Num(k);
        return;
    }
    for child in super::expr_walk::children_mut(e) {
        replace(child, i, k);
    }
}
