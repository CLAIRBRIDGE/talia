use super::ast::{DefBody, Expr, Kind};
use super::cfg::Constant;
use super::load::Model;
use super::sources::SHIPPED_PREFIX;
use super::{Place, Refusal};
use std::collections::{BTreeMap, BTreeSet};

pub const MODULES: &[&str] = &["SVG", "IOUtils", "Randomization", "Json", "CSV"];

pub const OUTPUT_CALLS: &[(&str, &str)] = &[
    ("CSV", "CSVWrite"),
    ("Json", "JsonSerialize"),
    ("Json", "ndJsonSerialize"),
];

pub const OUTPUT_MARK: &str = "\u{0}";

pub fn marked_output(e: &Expr) -> Option<(&str, &[Expr])> {
    let Kind::Name(name, args) = &e.kind else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    let (Kind::Tuple(items), "PrintT") = (&arg.kind, name.as_str()) else {
        return None;
    };
    let Some(Kind::Str(mark)) = items.first().map(|item| &item.kind) else {
        return None;
    };
    let call = mark.strip_prefix(OUTPUT_MARK)?;
    OUTPUT_CALLS
        .iter()
        .find(|(_, name)| *name == call)
        .map(|(_, name)| (*name, &items[1..]))
}

pub fn output_call(def: &super::ast::Def) -> bool {
    OUTPUT_CALLS.iter().any(|(module, name)| {
        def.name == *name && *def.at.file == format!("{SHIPPED_PREFIX}{module}.tla")
    })
}

pub(super) fn names<'e>(e: &'e Expr, out: &mut Vec<(&'e str, &'e Place)>) {
    if let Kind::Name(name, _) = &e.kind {
        out.push((name, &e.at));
    }
    for child in super::emit::stmt::children(e) {
        crate::stack::maybe_grow(|| names(child, out));
    }
}

pub(super) fn body_names(body: &DefBody) -> Vec<(&str, &Place)> {
    let mut out = Vec::new();
    match body {
        DefBody::Expr(e) => names(e, &mut out),
        DefBody::Function(binders, e) => {
            for domain in binders.iter().filter_map(|binder| binder.domain.as_ref()) {
                names(domain, &mut out);
            }
            names(e, &mut out);
        }
        DefBody::Instance(instance) => {
            for (_, e) in &instance.with {
                names(e, &mut out);
            }
        }
    }
    out
}

fn module_of(place: &Place) -> Option<&'static str> {
    MODULES
        .iter()
        .find(|module| *place.file == format!("{SHIPPED_PREFIX}{module}.tla"))
        .copied()
}

pub(super) fn leave_out(model: &mut Model) -> Result<(), Refusal> {
    let java: BTreeMap<String, &str> = model
        .defs
        .iter()
        .filter_map(|(name, def)| module_of(&def.at).map(|module| (name.clone(), module)))
        .collect();
    if java.is_empty() {
        return Ok(());
    }
    let refuse = |name: &str, place: &Place| {
        Refusal::unsupported(
            place.clone(),
            &format!(
                "{name} of the module {}: the module exists only as Java code in TLC (census V3)",
                java[name]
            ),
        )
    };
    let mut roots = roots(model);
    let mut reached = BTreeSet::new();
    while let Some((name, at)) = roots.pop() {
        if java.contains_key(name) && !model.defs.get(name).is_some_and(output_call) {
            return Err(refuse(name, at));
        }
        if let Some(def) = model.defs.get(name)
            && reached.insert(name.to_string())
        {
            roots.extend(body_names(&def.body));
        }
    }
    let mut users: BTreeMap<String, String> = BTreeMap::new();
    loop {
        let before = users.len();
        for (name, def) in &model.defs {
            if java.contains_key(name) || users.contains_key(name) {
                continue;
            }
            let used = body_names(&def.body).into_iter().find_map(|(used, _)| {
                match (java.get(used), users.get(used)) {
                    (Some(module), _) => Some(format!("{used} of the module {module}")),
                    (None, Some(inner)) => Some(format!(
                        "{} (through {used})",
                        inner.split(" (through ").next().unwrap_or(inner)
                    )),
                    (None, None) => None,
                }
            });
            if let Some(used) = used {
                users.insert(name.clone(), used);
            }
        }
        if users.len() == before {
            break;
        }
    }
    let notes: Vec<String> = model
        .def_order
        .iter()
        .filter(|name| !reached.contains(*name))
        .filter_map(|name| {
            let used = users.get(name)?;
            Some(format!(
                "{}: {name} uses {used}, which exists only as Java code in TLC; nothing that the import checks reaches {name}, so the import leaves it out",
                model.defs[name].at
            ))
        })
        .collect();
    model.notes.extend(notes);
    Ok(())
}

pub(super) fn roots(model: &Model) -> Vec<(&str, &Place)> {
    let cfg = &model.cfg;
    let mut roots: Vec<(&str, &Place)> = [
        &cfg.specification,
        &cfg.init,
        &cfg.next,
        &cfg.symmetry,
        &cfg.view,
    ]
    .into_iter()
    .flatten()
    .chain(&cfg.invariants)
    .chain(&cfg.properties)
    .chain(&cfg.constraints)
    .chain(&cfg.action_constraints)
    .map(|(name, at)| (name.as_str(), at))
    .collect();
    for constant in &cfg.constants {
        if let Constant::Replace(_, target, at) = constant {
            roots.push((target, at));
        }
    }
    for (_, _, target, at) in &cfg.scoped {
        roots.push((target, at));
    }
    for (_, assumption) in &model.assumes {
        names(assumption, &mut roots);
    }
    roots
}

pub(super) fn reached(model: &Model) -> BTreeSet<String> {
    let mut roots = roots(model);
    let mut reached = BTreeSet::new();
    while let Some((name, _)) = roots.pop() {
        if let Some(def) = model.defs.get(name)
            && reached.insert(name.to_string())
        {
            roots.extend(body_names(&def.body));
        }
    }
    reached
}
