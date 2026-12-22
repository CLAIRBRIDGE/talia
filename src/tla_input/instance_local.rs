use super::Refusal;
use super::ast::{DefBody, Expr, Instance, Kind, Module, Unit};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Sites {
    sites: BTreeMap<String, Site>,
    exports: BTreeMap<String, Exports>,
}

#[derive(Clone)]
struct Site {
    owner: String,
    definitions: Vec<String>,
    instances: Vec<String>,
}

#[derive(Default)]
struct Exports {
    names: BTreeSet<String>,
    modules: Vec<String>,
}

impl Sites {
    fn exports(
        &self,
        module: &str,
        name: &str,
        path: &mut BTreeSet<String>,
    ) -> Result<bool, String> {
        if super::load::is_standard(module) {
            return Ok(false);
        }
        let exports = self
            .exports
            .get(module)
            .ok_or_else(|| format!("module {module} is not loaded"))?;
        if exports.names.contains(name) {
            return Ok(true);
        }
        if !path.insert(module.to_string()) {
            return Err(format!("export cycle through {module}"));
        }
        let mut unknown = None;
        for imported in &exports.modules {
            match self.exports(imported, name, path) {
                Ok(true) => {
                    path.remove(module);
                    return Ok(true);
                }
                Ok(false) => {}
                Err(reason) => unknown = Some(reason),
            }
        }
        path.remove(module);
        match unknown {
            Some(reason) => Err(reason),
            None => Ok(false),
        }
    }
}

pub(super) fn capture(module: &Module, sites: &mut Sites) -> Result<(), Refusal> {
    let mut site = Site {
        owner: module.name.clone(),
        definitions: Vec::new(),
        instances: Vec::new(),
    };
    let mut exports = Exports {
        modules: module
            .extends
            .iter()
            .map(|(name, _)| name.clone())
            .collect(),
        ..Exports::default()
    };
    for unit in &module.units {
        match unit {
            Unit::Instance(instance) => {
                sites.sites.insert(instance.at.to_string(), site.clone());
            }
            Unit::Def(def) => {
                if let DefBody::Instance(instance) = &def.body {
                    sites.sites.insert(instance.at.to_string(), site.clone());
                }
            }
            _ => {}
        }
        match unit {
            Unit::Def(def) if !def.local && !matches!(def.body, DefBody::Instance(_)) => {
                exports.names.insert(def.name.clone());
            }
            Unit::Def(def) if def.local && !matches!(def.body, DefBody::Instance(_)) => {
                site.definitions.push(def.name.clone());
            }
            Unit::Instance(instance) if instance.local => {
                site.instances.push(instance.module.clone());
            }
            Unit::Instance(instance) => {
                exports.modules.push(instance.module.clone());
            }
            _ => {}
        }
        visit_unit(&mut unit.clone(), &mut |node, _| {
            if let Kind::Let(defs, _) = &node.kind {
                for def in defs {
                    if let DefBody::Instance(instance) = &def.body {
                        sites.sites.insert(instance.at.to_string(), site.clone());
                    }
                }
            }
            Ok(false)
        })?;
    }
    sites.exports.insert(module.name.clone(), exports);
    Ok(())
}

pub(super) fn guard(
    module: &mut Module,
    instance: &Instance,
    sites: &Sites,
) -> Result<(), Refusal> {
    let Some(site) = sites.sites.get(&instance.at.to_string()) else {
        return Ok(());
    };
    let mut reason = None;
    for unit in &module.units {
        let names: Vec<&String> = match unit {
            Unit::Constants(names) => names.iter().map(|(name, _, _)| name).collect(),
            Unit::Variables(names) => names.iter().map(|(name, _)| name).collect(),
            _ => continue,
        };
        for name in names {
            if instance.with.iter().any(|(parameter, _)| parameter == name) {
                continue;
            }
            for local in &site.instances {
                reason = match sites.exports(local, name, &mut BTreeSet::new()) {
                    Ok(true) => Some(format!(
                        "the omitted substitution for {name} can mean the name {name} that the LOCAL INSTANCE {local} brings into {}; the importer does not resolve a LOCAL name for an INSTANCE yet",
                        site.owner
                    )),
                    Ok(false) => None,
                    Err(why) => Some(format!(
                        "cannot decide whether the LOCAL INSTANCE {local} exports the name {name} into {} for the omitted substitution: {why}; the importer does not resolve a LOCAL name for an INSTANCE yet",
                        site.owner
                    )),
                };
                if reason.is_some() {
                    break;
                }
            }
            if reason.is_none() && site.definitions.contains(name) {
                reason = Some(format!(
                    "the omitted substitution for {name} means the LOCAL definition {name} of {}; the importer does not resolve a LOCAL name for an INSTANCE yet",
                    site.owner
                ));
            }
            if reason.is_some() {
                break;
            }
        }
        if reason.is_some() {
            break;
        }
    }
    let Some(reason) = reason else {
        return Ok(());
    };
    let refusal = Refusal::unsupported(instance.at.clone(), &reason);
    for unit in &mut module.units {
        visit_unit(unit, &mut |node, _| {
            if node.local_instance.is_none() {
                node.local_instance = Some(refusal.clone());
            }
            Ok(false)
        })?;
    }
    Ok(())
}

fn visit_unit(
    unit: &mut Unit,
    hook: &mut dyn FnMut(&mut Expr, &[String]) -> Result<bool, Refusal>,
) -> Result<(), Refusal> {
    match unit {
        Unit::Def(def) => match &mut def.body {
            DefBody::Expr(body) => super::expand::visit(body, &mut Vec::new(), hook)?,
            DefBody::Function(binders, body) => {
                for domain in binders
                    .iter_mut()
                    .filter_map(|binder| binder.domain.as_mut())
                {
                    super::expand::visit(domain, &mut Vec::new(), hook)?;
                }
                super::expand::visit(body, &mut Vec::new(), hook)?;
            }
            DefBody::Instance(_) => {}
        },
        Unit::Assume(_, body) => super::expand::visit(body, &mut Vec::new(), hook)?,
        _ => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests;
