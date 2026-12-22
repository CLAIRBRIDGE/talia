use super::Refusal;
use super::ast::DefBody;
use super::cfg;
use super::load::Model;
use std::collections::HashMap;

pub(super) fn substitutions(model: &mut Model) -> Result<(), Refusal> {
    values(model)?;
    for (name, module, target, place) in model.cfg.scoped.clone() {
        let not_a_definition = || {
            Refusal::unsupported(
                place.clone(),
                &format!(
                    "a cfg substitution scoped to {module} for {name}, which is not a definition of {module} (TLC 1.7.4 stops on this cfg)"
                ),
            )
        };
        if module == model.module {
            if model
                .constants
                .iter()
                .any(|(constant, _, _)| *constant == name)
            {
                return Err(not_a_definition());
            }
            model
                .cfg
                .constants
                .push(cfg::Constant::Replace(name, target, place));
            continue;
        }
        let instances: Vec<(HashMap<String, String>, Vec<String>)> = model
            .instances
            .iter()
            .filter(|(instanced, _, _)| *instanced == module)
            .map(|(_, renames, defs)| (renames.clone(), defs.clone()))
            .collect();
        if instances.is_empty() {
            return Err(Refusal::unsupported(
                place.clone(),
                &format!("a cfg substitution scoped to {module}, which the spec does not instance"),
            ));
        }
        for (renames, defs) in instances {
            let local = renames.get(&name).cloned().unwrap_or(name.clone());
            if !own_def(model, &module, &defs, &local) {
                return Err(not_a_definition());
            }
            model.cfg.constants.push(cfg::Constant::Replace(
                local.clone(),
                target.clone(),
                place.clone(),
            ));
            let map = HashMap::from([(local, target.clone())]);
            for def_name in defs {
                let Some(def) = model.defs.get_mut(&def_name) else {
                    continue;
                };
                let mut bound: Vec<String> =
                    def.params.iter().map(|(param, _)| param.clone()).collect();
                match &mut def.body {
                    DefBody::Expr(body) => super::instance::rename(body, &map, &mut bound),
                    DefBody::Function(binders, body) => {
                        for binder in binders.iter_mut() {
                            if let Some(domain) = &mut binder.domain {
                                super::instance::rename(domain, &map, &mut bound);
                            }
                        }
                        let mut inner = bound.clone();
                        for binder in binders.iter() {
                            match &binder.pattern {
                                super::ast::Pattern::Name(bound_name) => {
                                    inner.push(bound_name.clone())
                                }
                                super::ast::Pattern::Tuple(names) => {
                                    inner.extend(names.iter().cloned())
                                }
                            }
                        }
                        super::instance::rename(body, &map, &mut inner);
                    }
                    DefBody::Instance(_) => {}
                }
            }
        }
    }
    Ok(())
}

fn values(model: &mut Model) -> Result<(), Refusal> {
    for (name, module, value, place) in model.cfg.scoped_values.clone() {
        if module == model.module {
            model
                .cfg
                .constants
                .push(cfg::Constant::Value(name, value, place));
            continue;
        }
        let mut locals = Vec::new();
        for (instanced, renames, defs) in &model.instances {
            if *instanced != module {
                continue;
            }
            let local = renames.get(&name).cloned().unwrap_or(name.clone());
            if !own_def(model, &module, defs, &local) {
                return Err(Refusal::unsupported(
                    place,
                    &format!(
                        "a cfg value scoped to {module} for {name}, which is not a definition of {module}"
                    ),
                ));
            }
            locals.push(local);
        }
        if locals.is_empty() {
            return Err(Refusal::unsupported(
                place,
                &format!("a cfg value scoped to {module}, which the spec does not instance"),
            ));
        }
        for local in locals {
            model
                .cfg
                .constants
                .push(cfg::Constant::Value(local, value.clone(), place.clone()));
        }
    }
    Ok(())
}

fn own_def(model: &Model, module: &str, defs: &[String], local: &str) -> bool {
    let file = model.sources.get(module).map(|read| read.file.clone());
    defs.iter().any(|known| known == local)
        && model
            .defs
            .get(local)
            .is_some_and(|def| Some(def.at.file.to_string()) == file)
}
