use super::ast::{Def, DefBody, Expr, Instance, Kind, Unit};
use super::load::Model;
use super::{Refusal, expand};
use std::path::Path;

pub(super) fn lift(model: &mut Model, def: &mut Def, folder: &Path) -> Result<(), Refusal> {
    let mut hook = |e: &mut Expr, bound: &[String]| -> Result<bool, Refusal> {
        let Kind::Let(defs, _) = &e.kind else {
            return Ok(false);
        };
        if !defs.iter().any(|d| matches!(d.body, DefBody::Instance(_))) {
            return Ok(false);
        }
        match lift_one(model, e, bound, folder) {
            Ok(()) => Ok(false),
            Err(refusal) => {
                *e = Expr::new(Kind::Unsupported(refusal.message), refusal.place);
                Ok(true)
            }
        }
    };
    let mut bound: Vec<String> = def.params.iter().map(|(name, _)| name.clone()).collect();
    match &mut def.body {
        DefBody::Expr(body) => expand::visit(body, &mut bound, &mut hook)?,
        DefBody::Function(binders, body) => {
            for binder in binders.iter_mut() {
                if let Some(domain) = &mut binder.domain {
                    expand::visit(domain, &mut bound, &mut hook)?;
                }
            }
            for binder in binders.iter() {
                match &binder.pattern {
                    super::ast::Pattern::Name(name) => bound.push(name.clone()),
                    super::ast::Pattern::Tuple(names) => bound.extend(names.iter().cloned()),
                }
            }
            expand::visit(body, &mut bound, &mut hook)?;
        }
        DefBody::Instance(_) => {}
    }
    Ok(())
}

fn lift_one(
    model: &mut Model,
    e: &mut Expr,
    bound: &[String],
    folder: &Path,
) -> Result<(), Refusal> {
    let Kind::Let(defs, body) = &mut e.kind else {
        return Ok(());
    };
    let mut local: Vec<String> = bound.to_vec();
    local.extend(defs.iter().map(|d| d.name.clone()));
    for d in defs.iter() {
        let DefBody::Instance(instance) = &d.body else {
            continue;
        };
        if !d.params.is_empty() {
            return Err(Refusal::unsupported(
                d.at.clone(),
                "LET with an INSTANCE that has parameters",
            ));
        }
        check(model, &d.name, instance, &local, folder)?;
        let site = super::instance_enabled::Site::Let;
        super::load::add_instance(model, instance, Some(&d.name), folder, site)?;
    }
    defs.retain(|d| !matches!(d.body, DefBody::Instance(_)));
    if defs.is_empty() {
        let inner = std::mem::replace(&mut **body, Expr::new(Kind::Bool(true), e.at.clone()));
        e.replace_value(inner);
    }
    Ok(())
}

fn check(
    model: &mut Model,
    name: &str,
    instance: &Instance,
    local: &[String],
    folder: &Path,
) -> Result<(), Refusal> {
    let module = super::load::instanced_module(instance, folder, model, 0)?;
    let mut read: Vec<String> = Vec::new();
    for unit in &module.units {
        match unit {
            Unit::Constants(names) => read.extend(names.iter().map(|(n, _, _)| n.clone())),
            Unit::Variables(names) => read.extend(names.iter().map(|(n, _)| n.clone())),
            _ => {}
        }
    }
    read.retain(|parameter| !instance.with.iter().any(|(p, _)| p == parameter));
    for (_, value) in &instance.with {
        free_names(value, &mut read);
    }
    if let Some(clash) = read.iter().find(|n| local.contains(n)) {
        return Err(Refusal::unsupported(
            instance.at.clone(),
            &format!("LET with INSTANCE whose substitution reads the local name {clash}"),
        ));
    }
    let prefix = format!("{name}!");
    if model
        .defs
        .keys()
        .any(|known| known == name || known.starts_with(&prefix))
    {
        return Err(Refusal::unsupported(
            instance.at.clone(),
            &format!("LET with INSTANCE named {name}, a name that the model already uses"),
        ));
    }
    Ok(())
}

fn free_names(e: &Expr, out: &mut Vec<String>) {
    if let Kind::Name(name, _) = &e.kind {
        out.push(name.clone());
    }
    for child in super::emit::stmt::children(e) {
        crate::stack::maybe_grow(|| free_names(child, out));
    }
}
