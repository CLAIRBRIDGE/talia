use super::Refusal;
use super::ast::{DefBody, Expr, Kind, Module, Unit};
use super::load::Model;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(super) type Variables = BTreeMap<String, Vec<(String, String)>>;

#[derive(Clone, Debug)]
pub(super) struct Origin {
    module: String,
    variables: Vec<(String, String)>,
    pub(super) chain: Vec<Step>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Site {
    Named,
    Unnamed,
    Let,
    Nested,
    Local,
}

#[derive(Clone, Debug)]
pub(super) struct Step {
    pub(super) site: Site,
    pub(super) module: String,
    pub(super) name: Option<String>,
    pub(super) at: super::Place,
}

impl Origin {
    pub(super) fn module(&self) -> &str {
        &self.module
    }

    pub(super) fn variables(&self) -> &[(String, String)] {
        &self.variables
    }

    pub(super) fn rename(&mut self, map: &HashMap<String, String>) {
        for (_, reference) in &mut self.variables {
            if let Some(target) = map.get(reference) {
                *reference = target.clone();
            }
        }
    }

    fn reason(&self, substituted: &[&str]) -> String {
        format!(
            "ENABLED inside the instanced module {}, whose variables {} are substituted: TLC lets the primed variables of {} take any value there; this translation does not reproduce it",
            self.module,
            substituted.join(", "),
            self.module,
        )
    }
}

fn mark(body: &mut Expr, origin: &Origin) -> Result<(), Refusal> {
    super::expand::visit(body, &mut Vec::new(), &mut |node, _| {
        if matches!(node.kind, Kind::Enabled(_) | Kind::Fair(..)) && node.enabled_instance.is_none()
        {
            node.enabled_instance = Some(origin.clone());
        }
        if let Kind::Let(defs, _) = &mut node.kind {
            for def in defs {
                if let DefBody::Instance(instance) = &mut def.body {
                    for (_, value) in &mut instance.with {
                        mark(value, origin)?;
                    }
                }
            }
        }
        Ok(false)
    })
}

pub(super) fn mark_module(module: &mut Module) -> Result<(), Refusal> {
    let variables = module
        .units
        .iter()
        .filter_map(|unit| match unit {
            Unit::Variables(names) => Some(names),
            _ => None,
        })
        .flatten()
        .map(|(name, _)| (name.clone(), name.clone()))
        .collect();
    mark_variables(module, variables)
}

pub(super) fn mark_extended(module: &mut Module, known: &mut Variables) -> Result<(), Refusal> {
    let mut variables = Vec::new();
    for (extended, _) in &module.extends {
        if let Some(inherited) = known.get(extended) {
            for variable in inherited {
                if !variables.contains(variable) {
                    variables.push(variable.clone());
                }
            }
        }
    }
    for unit in &module.units {
        if let Unit::Variables(names) = unit {
            for (name, _) in names {
                let variable = (name.clone(), name.clone());
                if !variables.contains(&variable) {
                    variables.push(variable);
                }
            }
        }
    }
    known.insert(module.name.clone(), variables.clone());
    mark_variables(module, variables)
}

fn mark_variables(module: &mut Module, variables: Vec<(String, String)>) -> Result<(), Refusal> {
    let origin = Origin {
        module: module.name.clone(),
        variables,
        chain: Vec::new(),
    };
    for unit in &mut module.units {
        match unit {
            Unit::Def(def) => match &mut def.body {
                DefBody::Expr(body) => mark(body, &origin)?,
                DefBody::Function(binders, body) => {
                    for domain in binders.iter_mut().filter_map(|b| b.domain.as_mut()) {
                        mark(domain, &origin)?;
                    }
                    mark(body, &origin)?;
                }
                DefBody::Instance(instance) => {
                    for (_, value) in &mut instance.with {
                        mark(value, &origin)?;
                    }
                }
            },
            Unit::Assume(_, body) => mark(body, &origin)?,
            Unit::Instance(instance) => {
                for (_, value) in &mut instance.with {
                    mark(value, &origin)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

pub(super) fn push_site(module: &mut Module, step: &Step) -> Result<(), Refusal> {
    let mut hook = |node: &mut Expr, _: &[String]| -> Result<bool, Refusal> {
        if let Some(origin) = &mut node.enabled_instance {
            origin.chain.push(step.clone());
        }
        Ok(false)
    };
    for unit in &mut module.units {
        match unit {
            Unit::Def(def) => match &mut def.body {
                DefBody::Expr(body) => super::expand::visit(body, &mut Vec::new(), &mut hook)?,
                DefBody::Function(binders, body) => {
                    for domain in binders.iter_mut().filter_map(|b| b.domain.as_mut()) {
                        super::expand::visit(domain, &mut Vec::new(), &mut hook)?;
                    }
                    super::expand::visit(body, &mut Vec::new(), &mut hook)?;
                }
                DefBody::Instance(_) => {}
            },
            Unit::Assume(_, body) => super::expand::visit(body, &mut Vec::new(), &mut hook)?,
            _ => {}
        }
    }
    Ok(())
}

fn concrete<'a>(model: &'a Model, mut name: &'a str) -> Option<&'a str> {
    let mut seen = BTreeSet::new();
    loop {
        if model.variables.iter().any(|(variable, _)| variable == name) {
            return Some(name);
        }
        if !seen.insert(name) {
            return None;
        }
        let def = model.def_named(name)?;
        let DefBody::Expr(body) = &def.body else {
            return None;
        };
        let Kind::Name(next, args) = &body.kind else {
            return None;
        };
        if !def.params.is_empty() || !args.is_empty() {
            return None;
        }
        name = next;
    }
}

pub(super) fn check(model: &Model, e: &Expr) -> Result<(), Refusal> {
    if let Some(origin) = &e.enabled_instance {
        let substituted: Vec<&str> = origin
            .variables
            .iter()
            .filter(|(variable, reference)| concrete(model, reference) != Some(variable.as_str()))
            .map(|(variable, _)| variable.as_str())
            .collect();
        if !substituted.is_empty() {
            return Err(Refusal::unsupported(
                e.at.clone(),
                &origin.reason(&substituted),
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod tests_round10;
