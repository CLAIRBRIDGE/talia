use crate::tla_input::{Refusal, ast::Module, load};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

#[derive(Default, Debug)]
pub(super) struct Observation {
    pub modules: BTreeSet<String>,
    pub standards: BTreeSet<String>,
    pub files: BTreeMap<String, BTreeSet<String>>,
    pub discovery_complete: bool,
    pub substitutions: BTreeSet<(String, usize, usize)>,
    pub recognized: BTreeMap<(String, usize, usize), (String, usize, usize)>,
    pub lifted: BTreeMap<(String, usize, usize), Vec<String>>,
    pub before_expansion: Option<Snapshot>,
    pub renamed: BTreeSet<(String, String)>,
}

#[derive(Debug, Default)]
pub(super) struct Snapshot {
    pub defs: BTreeMap<String, crate::tla_input::ast::Def>,
    pub constants: Vec<(String, usize, crate::tla_input::Place)>,
    pub variables: Vec<(String, crate::tla_input::Place)>,
    pub assumes: Vec<(Option<String>, crate::tla_input::ast::Expr)>,
}

thread_local! {
    static CURRENT: RefCell<Option<Observation>> = const { RefCell::new(None) };
}

pub(crate) fn module(module: &Module) {
    CURRENT.with_borrow_mut(|current| {
        if let Some(current) = current {
            current.modules.insert(module.name.clone());
            current
                .files
                .entry(module.name.clone())
                .or_default()
                .insert(module.at.file.to_string());
        }
    });
}

pub(crate) fn standard(name: &str, selected: bool) {
    if selected {
        CURRENT.with_borrow_mut(|current| {
            if let Some(current) = current {
                current.standards.insert(name.into());
            }
        });
    }
}

pub(crate) fn substitution(at: &crate::tla_input::Place) {
    CURRENT.with_borrow_mut(|current| {
        if let Some(current) = current {
            current
                .substitutions
                .insert((at.file.to_string(), at.line, at.col));
        }
    });
}

pub(crate) fn recognized(at: &crate::tla_input::Place, definition: &crate::tla_input::Place) {
    CURRENT.with_borrow_mut(|current| {
        if let Some(current) = current {
            current.recognized.insert(
                (at.file.to_string(), at.line, at.col),
                (definition.file.to_string(), definition.line, definition.col),
            );
        }
    });
}

pub(crate) fn lifted(at: &crate::tla_input::Place, captured: &[String]) {
    CURRENT.with_borrow_mut(|current| {
        if let Some(current) = current {
            current
                .lifted
                .insert((at.file.to_string(), at.line, at.col), captured.to_vec());
        }
    });
}

pub(crate) fn before_expansion(model: &load::Model) {
    CURRENT.with_borrow_mut(|current| {
        if let Some(current) = current {
            current.before_expansion = Some(Snapshot {
                defs: model.defs.clone(),
                constants: model.constants.clone(),
                variables: model.variables.clone(),
                assumes: model.assumes.clone(),
            });
        }
    });
}

pub(crate) fn renamed(from: &str, to: &str) {
    CURRENT.with_borrow_mut(|current| {
        if let Some(current) = current {
            current.renamed.insert((from.into(), to.into()));
        }
    });
}

pub(crate) fn complete() {
    CURRENT.with_borrow_mut(|current| {
        if let Some(current) = current {
            current.discovery_complete = true;
        }
    });
}

pub(super) fn capture(tla: &Path, cfg: &Path) -> (Observation, Result<load::Model, Refusal>) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            CURRENT.with_borrow_mut(|current| {
                current.take();
            });
        }
    }
    CURRENT.with_borrow_mut(|current| {
        assert!(current.is_none(), "nested source observations");
        *current = Some(Observation::default());
    });
    let _reset = Reset;
    let result = load::load(tla, cfg);
    let observation = CURRENT.with_borrow_mut(|current| current.take().unwrap());
    (observation, result)
}
