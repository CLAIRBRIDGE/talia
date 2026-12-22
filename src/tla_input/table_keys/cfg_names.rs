use super::super::ast::{Expr, Kind};
use super::super::cfg::Constant;
use super::super::load::Model;
use super::super::scope::BUILTINS;
use super::super::{Place, Refusal};
use super::{def_exprs, key_operator, owner};
use std::collections::BTreeSet;

fn replacements(model: &Model) -> Vec<(&str, &Place, Option<&str>)> {
    let plain = model.cfg.constants.iter().filter_map(|entry| match entry {
        Constant::Replace(name, _, at) => Some((name.as_str(), at, None)),
        Constant::Value(..) => None,
    });
    let scoped = model.cfg.scoped.iter().map(|(name, module, _, at)| {
        let module = (*module != model.module).then_some(module.as_str());
        (name.as_str(), at, module)
    });
    plain.chain(scoped).collect()
}

pub(super) fn refuse_unknown(
    model: &Model,
    reached: &BTreeSet<&'static str>,
) -> Result<(), Refusal> {
    for (name, at, module) in replacements(model) {
        let known = model.defs.contains_key(name)
            || model.constants.iter().any(|(c, _, _)| c == name)
            || model.variables.iter().any(|(v, _)| v == name)
            || reached.contains(name)
            || (BUILTINS.contains(&name) && owner(name).is_none());
        if module.is_none() && !known {
            return Err(Refusal::unsupported(
                at.clone(),
                &format!(
                    "the cfg replaces {name}, which the root module neither defines, declares nor reaches through a standard module: TLC 1.7.4 stops on this cfg (\"the identifier {name} does not appear in the specification\")"
                ),
            ));
        }
    }
    Ok(())
}

pub(super) fn refuse_standard(
    model: &Model,
    reached: &BTreeSet<&'static str>,
    taken: &BTreeSet<String>,
) -> Result<(), Refusal> {
    let mut keyed = BTreeSet::new();
    for def in model.defs.values() {
        def_exprs(def, &mut |e| keys_in(e, &mut keyed));
    }
    for (_, e) in &model.assumes {
        keys_in(e, &mut keyed);
    }
    let plain = model.cfg.constants.iter().map(|entry| match entry {
        Constant::Replace(name, _, at) => (name.as_str(), at, !taken.contains(name.as_str())),
        Constant::Value(name, _, at) => (name.as_str(), at, false),
    });
    let scoped = model
        .cfg
        .scoped
        .iter()
        .map(|(n, _, _, at)| (n.as_str(), at, false));
    let values = model
        .cfg
        .scoped_values
        .iter()
        .map(|(n, _, _, at)| (n.as_str(), at, false));
    let first = plain
        .chain(scoped)
        .chain(values)
        .filter(|(op, _, accepted)| !accepted && (keyed.contains(*op) || reached.contains(*op)))
        .min_by_key(|(_, at, _)| (at.line, at.col));
    if let Some((op, at, _)) = first {
        let module = owner(op).unwrap_or("TLC");
        return Err(Refusal::unsupported(
            at.clone(),
            &format!(
                "the cfg changes {op}, an operator of the standard module {module}, in a form that Talia does not import; Talia imports only the plain form `{op} <- Name` when no module gives the name {op} another meaning"
            ),
        ));
    }
    Ok(())
}

fn keys_in(e: &Expr, out: &mut BTreeSet<&'static str>) {
    if let Kind::Name(name, _) = &e.kind
        && let Some(op) = key_operator(name)
    {
        out.insert(op);
    }
    for child in super::super::expr_walk::children(e) {
        crate::stack::maybe_grow(|| keys_in(child, out));
    }
}
