use super::ast::{Def, DefBody, Expr, Kind};
use super::cfg::Constant;
use super::load::Model;
use super::{Refusal, Warning};
use std::collections::BTreeSet;

pub fn check(model: &mut Model) -> Result<(), Refusal> {
    let mut computed = Vec::new();
    for entry in &model.cfg.constants {
        let Constant::Replace(name, target, at) = entry else {
            continue;
        };
        if model.replacement(target).is_some() {
            return Err(Refusal::unsupported(
                at.clone(),
                &format!(
                    "a cfg substitution {name} <- {target} whose target is itself replaced by the cfg (TLC 1.7.4 stops on such a chain)"
                ),
            ));
        }
        if !model
            .constants
            .iter()
            .any(|(constant, arity, _)| constant == name && *arity == 0)
        {
            continue;
        }
        if let Some(def) = model.defs.get(target)
            && let DefBody::Expr(body) = &def.body
            && !constant_level(model, body, &mut BTreeSet::new())
        {
            return Err(Refusal::unsupported(
                at.clone(),
                &format!(
                    "a cfg substitution of the CONSTANT {name} by {target}, which is not constant-level (TLC 1.7.4 stops: it substitutes a constant only with a constant-level definition)"
                ),
            ));
        }
        if let Some(Def { params, .. }) = model.defs.get(target)
            && params.is_empty()
        {
            let read = || Expr::new(Kind::Name(name.clone(), Vec::new()), at.clone());
            let same = Kind::Binary("=".into(), Box::new(read()), Box::new(read()));
            computed.push((format!("{name} <- {target}"), Expr::new(same, at.clone())));
        }
    }
    model.computed = computed;
    let mut warnings = Vec::new();
    for (name, at) in &model.cfg.postconditions {
        warnings.push(Warning {
            at: at.clone(),
            lines: vec![
                format!("the cfg names the POSTCONDITION {name}."),
                "TLC 1.7.4 does not know POSTCONDITION: it stops with an error on this cfg.".into(),
                "Talia did not check it.".into(),
            ],
        });
    }
    if let Some((name, at)) = &model.cfg.alias {
        warnings.push(Warning {
            at: at.clone(),
            lines: vec![format!(
                "the cfg names the ALIAS {name}, which TLC uses only to print a trace; Talia dropped it."
            )],
        });
    }
    model.warnings.extend(warnings);
    Ok(())
}

fn constant_level(model: &Model, e: &Expr, seen: &mut BTreeSet<String>) -> bool {
    match &e.kind {
        Kind::Prime(_)
        | Kind::Unchanged(_)
        | Kind::Enabled(_)
        | Kind::Action(..)
        | Kind::Fair(..)
        | Kind::Always(_)
        | Kind::Eventually(_) => return false,
        Kind::Name(name, _) => {
            if model.variables.iter().any(|(variable, _)| variable == name) {
                return false;
            }
            if seen.insert(name.clone())
                && let Some(def) = model.def_named(name)
            {
                let body = match &def.body {
                    DefBody::Expr(body) | DefBody::Function(_, body) => Some(body),
                    DefBody::Instance(_) => None,
                };
                if let Some(body) = body
                    && !constant_level(model, body, seen)
                {
                    return false;
                }
            }
        }
        _ => {}
    }
    super::emit::stmt::children(e)
        .into_iter()
        .all(|child| crate::stack::maybe_grow(|| constant_level(model, child, seen)))
}
