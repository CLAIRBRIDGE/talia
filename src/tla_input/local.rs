use super::Refusal;
use super::ast::{DefBody, Module, Pattern, Unit};
use super::instance::rename;
use super::load::Model;
use std::collections::HashMap;
use std::path::Path;

pub(super) fn localize(
    module: Module,
    folder: &Path,
    model: &mut Model,
    depth: usize,
) -> Result<Module, Refusal> {
    let mut map: HashMap<String, String> = module
        .units
        .iter()
        .filter_map(|unit| match unit {
            Unit::Def(def) if def.local => {
                Some((def.name.clone(), format!("{}!{}", module.name, def.name)))
            }
            _ => None,
        })
        .collect();
    let mut units = Vec::new();
    for unit in module.units {
        match unit {
            Unit::Instance(mut instance)
                if instance.local && !super::load::is_standard(&instance.module) =>
            {
                for (_, value) in &mut instance.with {
                    rename(value, &map, &mut Vec::new());
                }
                if depth > 8 {
                    return Err(Refusal::unsupported(
                        instance.at.clone(),
                        "INSTANCE nested more than 8 deep",
                    ));
                }
                let prefix = format!("{}!{}", module.name, instance.module);
                let outer = std::mem::replace(&mut model.transfer, false);
                let inner = super::load::instanced_module(&instance, folder, model, depth + 1);
                model.transfer = outer;
                let inner = inner?;
                let inner_name = inner.name.clone();
                let added = super::instance::instantiate(
                    inner,
                    &instance,
                    Some(&prefix),
                    super::instance_enabled::Site::Local,
                )?;
                super::load::skipped_assumes(model, &inner_name, &added.skipped);
                for (name, target) in &added.renames {
                    if !instance.with.iter().any(|(parameter, _)| parameter == name) {
                        map.insert(name.clone(), target.clone());
                    }
                }
                units.extend(added.defs.into_iter().map(Unit::Def));
                units.extend(
                    added
                        .assumes
                        .into_iter()
                        .map(|(name, expr)| Unit::Assume(name, expr)),
                );
            }
            Unit::Instance(mut instance) => {
                for (_, value) in &mut instance.with {
                    rename(value, &map, &mut Vec::new());
                }
                units.push(Unit::Instance(instance));
            }
            Unit::Def(mut def) => {
                let mut bound: Vec<String> =
                    def.params.iter().map(|(name, _)| name.clone()).collect();
                match &mut def.body {
                    DefBody::Expr(body) => rename(body, &map, &mut bound),
                    DefBody::Function(binders, body) => {
                        for binder in binders.iter_mut() {
                            if let Some(domain) = &mut binder.domain {
                                rename(domain, &map, &mut bound);
                            }
                            match &binder.pattern {
                                Pattern::Name(name) => bound.push(name.clone()),
                                Pattern::Tuple(names) => bound.extend(names.iter().cloned()),
                            }
                        }
                        rename(body, &map, &mut bound);
                    }
                    DefBody::Instance(instance) => {
                        for (_, value) in &mut instance.with {
                            rename(value, &map, &mut Vec::new());
                        }
                    }
                }
                if def.local {
                    def.name = format!("{}!{}", module.name, def.name);
                    def.local = false;
                }
                units.push(Unit::Def(def));
            }
            Unit::Assume(name, mut expr) => {
                rename(&mut expr, &map, &mut Vec::new());
                units.push(Unit::Assume(name, expr));
            }
            other => units.push(other),
        }
    }
    Ok(Module { units, ..module })
}
