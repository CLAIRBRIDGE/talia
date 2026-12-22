use super::Refusal;
use super::ast::{DefBody, Expr, Kind};
use super::load::Model;
use std::collections::BTreeSet;

type Paths = Vec<BTreeSet<String>>;

fn target_error(at: &super::Place, name: &str) -> Refusal {
    super::annot::error(
        at,
        format!(
            "a cast cannot convert the assignment target {name}; annotate the VARIABLE declaration"
        ),
    )
}

fn variable(model: &Model, e: &Expr, bound: &[String], depth: usize) -> Option<String> {
    if depth > 64 {
        return None;
    }
    let Kind::Name(name, args) = &e.kind else {
        return None;
    };
    if !args.is_empty() || bound.contains(name) {
        return None;
    }
    if model.variables.iter().any(|(var, _)| var == name) {
        return Some(name.clone());
    }
    let def = model.def_named(name)?;
    if def.params.is_empty()
        && let DefBody::Expr(body) = &def.body
    {
        return variable(model, body, &[], depth + 1);
    }
    None
}

fn target_cast(model: &Model, e: &Expr, depth: usize) -> Option<super::Place> {
    if let Some(cast) = e.casts.first() {
        return Some(cast.at.clone());
    }
    if depth > 64 {
        return None;
    }
    match &e.kind {
        Kind::Prime(value) => target_cast(model, value, depth + 1),
        Kind::Name(name, args) if args.is_empty() => {
            let def = model.def_named(name)?;
            if let DefBody::Expr(body) = &def.body
                && def.params.is_empty()
            {
                return target_cast(model, body, depth + 1);
            }
            None
        }
        _ => None,
    }
}

fn primed(e: &Expr) -> Option<&Expr> {
    match &e.kind {
        Kind::Prime(value) => Some(value),
        _ => None,
    }
}

fn action(
    model: &Model,
    e: &Expr,
    bound: &mut Vec<String>,
    seen: &mut BTreeSet<String>,
) -> Result<(), Refusal> {
    super::expand::visit(&mut e.clone(), bound, &mut |node, bound| {
        let ignored = match &node.kind {
            Kind::Unchanged(value) => Some(&**value),
            Kind::Action(_, _, subscript) | Kind::Fair(_, subscript, _) => Some(&**subscript),
            _ => None,
        };
        let ignored_cast = ignored.and_then(|value| {
            super::cast::first_cast(value).or_else(|| target_cast(model, value, 0))
        });
        if let Some(at) = ignored_cast {
            return Err(super::annot::error(&at, "a cast has no effect here"));
        }
        if let Kind::Binary(op, lhs, _) = &node.kind
            && (op == "=" || op == "\\in")
            && let Some(value) = primed(lhs)
            && let Some(at) = target_cast(model, lhs, 0)
        {
            let name = variable(model, value, bound, 0).unwrap_or_else(|| "in an action".into());
            return Err(target_error(&at, &name));
        }
        if let Kind::Name(name, _) = &node.kind
            && !bound.contains(name)
            && !seen.contains(name)
            && let Some(body) = call_body(model, node, bound)
        {
            seen.insert(name.clone());
            action(model, &body, &mut bound.to_vec(), seen)?;
            seen.remove(name);
        }
        Ok(false)
    })
}

fn call_body(model: &Model, e: &Expr, bound: &[String]) -> Option<Expr> {
    let Kind::Name(name, args) = &e.kind else {
        return None;
    };
    if bound.contains(name) {
        return None;
    }
    let def = model.def_named(name)?;
    let DefBody::Expr(body) = &def.body else {
        return None;
    };
    if args.len() != def.params.len() {
        return None;
    }
    let mut body = body.clone();
    let _ = super::expand::visit(&mut body, &mut Vec::new(), &mut |node, inner| {
        if let Kind::Name(name, none) = &node.kind
            && none.is_empty()
            && !inner.contains(name)
            && let Some(index) = def.params.iter().position(|(param, _)| param == name)
        {
            node.replace_value(args[index].clone());
            return Ok(true);
        }
        Ok(false)
    });
    Some(body)
}

fn init(
    model: &Model,
    e: &Expr,
    bound: &[String],
    mut paths: Paths,
    depth: usize,
) -> Result<Paths, Refusal> {
    if depth > 64 {
        if let Some(at) = super::cast::first_cast(e) {
            return Err(target_error(&at, "in a recursive Init"));
        }
        return Ok(paths);
    }
    if let Some(body) = call_body(model, e, bound) {
        return init(model, &body, bound, paths, depth + 1);
    }
    match &e.kind {
        Kind::Junction(true, items) => {
            for item in items {
                paths = init(model, item, bound, paths, depth + 1)?;
            }
        }
        Kind::Junction(false, items) => {
            let mut alternatives = Vec::new();
            for item in items {
                alternatives.extend(init(model, item, bound, paths.clone(), depth + 1)?);
            }
            return Ok(alternatives);
        }
        Kind::If(_, a, b) => {
            let mut alternatives = init(model, a, bound, paths.clone(), depth + 1)?;
            alternatives.extend(init(model, b, bound, paths, depth + 1)?);
            return Ok(alternatives);
        }
        Kind::Quant(false, binders, body) => {
            let mut inner = bound.to_vec();
            for binder in binders {
                match &binder.pattern {
                    super::ast::Pattern::Name(name) => inner.push(name.clone()),
                    super::ast::Pattern::Tuple(names) => inner.extend(names.iter().cloned()),
                }
            }
            return init(model, body, &inner, paths, depth + 1);
        }
        Kind::Binary(op, lhs, _) if op == "=" || op == "\\in" => {
            if let Some(name) = variable(model, lhs, bound, 0) {
                for written in &mut paths {
                    if written.insert(name.clone())
                        && let Some(at) = target_cast(model, lhs, 0)
                    {
                        return Err(target_error(&at, &name));
                    }
                }
            }
        }
        Kind::Let(_, _) if super::cast::first_cast(e).is_some() => {
            return Err(super::annot::error(
                &super::cast::first_cast(e).expect("a cast in this LET"),
                "a cast in an Init LET requires assignment-target analysis that is not built here",
            ));
        }
        _ => {}
    }
    Ok(paths)
}

pub(super) fn check(model: &Model, roots: [&Expr; 2]) -> Result<(), Refusal> {
    if !model.defs.values().any(super::cast::has_cast_def) {
        return Ok(());
    }
    init(model, roots[0], &[], vec![BTreeSet::new()], 0)?;
    action(model, roots[1], &mut Vec::new(), &mut BTreeSet::new())?;
    for def in model.defs.values() {
        let mut bound = def.params.iter().map(|(name, _)| name.clone()).collect();
        if let DefBody::Expr(body) | DefBody::Function(_, body) = &def.body {
            action(
                model,
                body,
                &mut bound,
                &mut BTreeSet::from([def.name.clone()]),
            )?;
        }
    }
    Ok(())
}
