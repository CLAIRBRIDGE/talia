use super::Place;
use super::Warning;
use super::ast::{DefBody, Expr, Kind};
use super::load::Model;
use super::sources::Origin;
use std::collections::{BTreeSet, HashMap};

pub(super) fn called(model: &Model) -> BTreeSet<String> {
    let root = model
        .sources
        .get(&model.module)
        .map(|read| read.file.as_str());
    let mut names = BTreeSet::new();
    let mut stack: Vec<&Expr> = Vec::new();
    for def in model
        .defs
        .values()
        .filter(|def| Some(&*def.at.file) == root)
    {
        match &def.body {
            DefBody::Expr(body) => stack.push(body),
            DefBody::Function(binders, body) => {
                stack.extend(binders.iter().filter_map(|binder| binder.domain.as_ref()));
                stack.push(body);
            }
            DefBody::Instance(_) => {}
        }
    }
    stack.extend(model.assumes.iter().map(|(_, e)| e));
    while let Some(e) = stack.pop() {
        if let Kind::Name(name, _) = &e.kind {
            names.insert(name.clone());
        }
        stack.extend(super::emit::stmt::children(e));
    }
    names
}

pub(super) fn differs(model: &Model, file: &str, module: &str, op: &str) -> Warning {
    let held = model
        .sources
        .iter()
        .find(|(_, read)| read.file == file)
        .map_or(module, |(name, _)| name.as_str());
    Warning {
        at: Place::new(file, 1, 1),
        lines: vec![
            format!(
                "this file holds the module \"{held}\", and its text differs from the module \"{held}\" that Talia ships."
            ),
            format!(
                "Talia has a native form for {op} of \"{module}\", and uses it only with the shipped text."
            ),
            format!(
                "Talia imported {op} from the text, or stopped at a construct of that text that it does not import."
            ),
        ],
    }
}

pub(super) fn paths(
    model: &mut Model,
    targets: &HashMap<String, &'static super::community::Row>,
    called: &BTreeSet<String>,
    warnings: Vec<Warning>,
) {
    let root = model.module.clone();
    for (name, read) in &model.sources {
        if *name == root {
            continue;
        }
        let from = match read.origin {
            Origin::Folder => format!("the file {} of the spec folder", read.file),
            Origin::Embedded => format!("a later module of {}", read.file),
            Origin::Library => format!("the file {} of TALIA_TLA_LIBRARY", read.file),
            Origin::Shipped => "the text that Talia ships".into(),
        };
        model.notes.push(format!("module {name}: read from {from}"));
    }
    let mut native: Vec<String> = targets
        .iter()
        .filter(|(name, _)| called.contains(*name))
        .map(|(name, row)| format!("operator {name}: the native form of the table ({})", row.op))
        .collect();
    native.sort();
    model.notes.extend(native);
    model.warnings.extend(warnings);
}
