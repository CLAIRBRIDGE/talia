use super::ast::Def;
use super::cfg::{Constant, Value};
use super::load::Model;
use super::{Place, Refusal};

pub enum Global<'m> {
    Def(&'m Def),
    Const(usize, &'m Value),
    Var(usize),
    Builtin(&'static str),
}

pub const BUILTINS: &[&str] = &[
    "Nat",
    "Int",
    "BOOLEAN",
    "STRING",
    "Seq",
    "Len",
    "Append",
    "Head",
    "Tail",
    "SubSeq",
    "SelectSeq",
    "Cardinality",
    "IsFiniteSet",
    "Permutations",
    "Print",
    "PrintT",
    "Assert",
    "ToString",
    "JavaTime",
    "TLCGet",
    "TLCSet",
    "RandomElement",
    "Any",
    "TLCEval",
    "SortSeq",
];

impl Model {
    pub fn replacement(&self, name: &str) -> Option<(&str, &Place)> {
        self.cfg.constants.iter().find_map(|entry| match entry {
            Constant::Replace(constant, target, place) if constant == name => {
                Some((target.as_str(), place))
            }
            _ => None,
        })
    }

    pub fn replaced_names(&self) -> impl Iterator<Item = &str> {
        self.cfg.constants.iter().filter_map(|entry| match entry {
            Constant::Replace(constant, ..) => Some(constant.as_str()),
            _ => None,
        })
    }

    pub fn def_named(&self, name: &str) -> Option<&Def> {
        match self.replacement(name) {
            Some((target, _)) => self.defs.get(target),
            None => self.defs.get(name),
        }
    }

    pub fn table_op(&self, name: &str, at: &Place) -> Option<&'static str> {
        super::table_keys::key_operator(name).or_else(|| match self.global(name, at) {
            Ok(Global::Builtin(op)) => Some(op),
            _ => None,
        })
    }

    pub fn global(&self, name: &str, at: &Place) -> Result<Global<'_>, Refusal> {
        if let Some(meaning) = super::table_keys::resolve(self, name, at) {
            return meaning;
        }
        if let Some((target, place)) = self.replacement(name) {
            return self.defs.get(target).map(Global::Def).ok_or_else(|| {
                Refusal::syntax(
                    place.clone(),
                    &format!("the cfg names {target}, which is not defined"),
                )
            });
        }
        if let Some(def) = self.defs.get(name) {
            let overridden = self.cfg.constants.iter().find_map(|entry| match entry {
                Constant::Value(constant, _, place) if constant == name => Some(place),
                _ => None,
            });
            if let Some(place) = overridden {
                return Err(Refusal::unsupported(
                    place.clone(),
                    "a cfg value for a definition (census X:cfg-module-override)",
                ));
            }
            return Ok(Global::Def(def));
        }
        if let Some(index) = self
            .constants
            .iter()
            .position(|(constant, _, _)| constant == name)
        {
            for entry in &self.cfg.constants {
                if let Constant::Value(constant, value, _) = entry
                    && constant == name
                {
                    return Ok(Global::Const(index, value));
                }
            }
            return Err(Refusal::syntax(
                at.clone(),
                &format!("the cfg gives no value for the constant {name}"),
            ));
        }
        if let Some(index) = self
            .variables
            .iter()
            .position(|(variable, _)| variable == name)
        {
            return Ok(Global::Var(index));
        }
        if let Some(builtin) = BUILTINS.iter().find(|builtin| **builtin == name) {
            return Ok(Global::Builtin(builtin));
        }
        if let Some(native) = super::community::native(name) {
            return Ok(Global::Builtin(native));
        }
        if let Some((prefix, operator)) = name.rsplit_once('!')
            && BUILTINS.contains(&operator)
            && let Some(Def {
                body: super::ast::DefBody::Instance(instance),
                ..
            }) = self.defs.get(prefix)
            && super::sources::TABLE_MODULES.contains(&instance.module.as_str())
        {
            return Err(Refusal::unsupported(
                at.clone(),
                &format!(
                    "{name}: an operator of the standard module {} through a named INSTANCE (M!Op; census INST4)",
                    instance.module
                ),
            ));
        }
        Err(Refusal::syntax(at.clone(), &format!("unknown name {name}")))
    }
}
