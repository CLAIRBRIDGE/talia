use super::ast::{Def, DefBody, Expr, Kind, Module, Pattern, Unit};
use super::load::Model;
use super::scope::{BUILTINS, Global};
use super::sources::{self, TABLE_MODULES};
use super::{Place, Refusal, files, lexer, parser::Parser};
use std::collections::BTreeSet;
use std::path::Path;

const MARK: &str = "!!";

fn owner(op: &str) -> Option<&'static str> {
    Some(match op {
        "Nat" => "Naturals",
        "Int" => "Integers",
        "Seq" | "Len" | "Append" | "Head" | "Tail" | "SubSeq" | "SelectSeq" => "Sequences",
        "Cardinality" | "IsFiniteSet" => "FiniteSets",
        "Print" | "PrintT" | "Assert" | "ToString" | "JavaTime" | "TLCGet" | "TLCSet"
        | "RandomElement" | "Any" | "TLCEval" | "SortSeq" | "Permutations" => "TLC",
        _ => return None,
    })
}

fn brings(module: &str, wide: bool) -> &'static [&'static str] {
    match (module, wide) {
        ("Naturals", _) => &["Naturals"],
        ("Integers", _) => &["Integers", "Naturals"],
        ("Sequences", false) => &["Sequences"],
        ("FiniteSets", false) => &["FiniteSets"],
        ("TLC", false) => &["TLC"],
        ("Sequences", true) => &["Sequences", "Naturals"],
        ("FiniteSets", true) => &["FiniteSets", "Naturals", "Sequences"],
        ("TLC", true) => &["TLC", "Naturals", "Sequences", "FiniteSets"],
        _ => &[],
    }
}

pub(super) fn key_operator(name: &str) -> Option<&'static str> {
    let (module, op) = name.split_once(MARK)?;
    let op = BUILTINS.iter().find(|builtin| **builtin == op)?;
    (owner(op) == Some(module)).then_some(*op)
}

pub(super) fn spells(name: &str, op: &str) -> bool {
    name == op || key_operator(name) == Some(op)
}

pub(super) fn resolve<'m>(
    model: &'m Model,
    name: &str,
    at: &Place,
) -> Option<Result<Global<'m>, Refusal>> {
    let op = key_operator(name)?;
    if model.variables.iter().any(|(variable, _)| variable == op) {
        let module = owner(op).unwrap_or("TLC");
        return Some(Err(Refusal::unsupported(
            at.clone(),
            &format!(
                "{op} here is the operator of the standard module {module}, and the spec declares a VARIABLE {op}: TLC 1.7.4 stops on this (\"In evaluation, the identifier {op} is either undefined or not an operator\")"
            ),
        )));
    }
    Some(Ok(Global::Builtin(op)))
}

fn reach(module: &Module, folder: &Path, wide: bool) -> BTreeSet<&'static str> {
    let mut modules = BTreeSet::new();
    gather(
        module,
        true,
        wide,
        folder,
        &mut modules,
        &mut BTreeSet::new(),
    );
    BUILTINS
        .iter()
        .copied()
        .filter(|op| owner(op).is_some_and(|m| modules.contains(&m)))
        .collect()
}

fn gather(
    module: &Module,
    own: bool,
    wide: bool,
    folder: &Path,
    modules: &mut BTreeSet<&'static str>,
    seen: &mut BTreeSet<String>,
) {
    let instances = module.units.iter().filter_map(|unit| match unit {
        Unit::Instance(instance) if own || !instance.local => {
            Some((&instance.module, &instance.at))
        }
        _ => None,
    });
    for (name, at) in module
        .extends
        .iter()
        .map(|(n, at)| (n, at))
        .chain(instances)
    {
        if TABLE_MODULES.contains(&name.as_str()) {
            modules.extend(brings(name, wide));
        } else if seen.insert(name.clone())
            && let Some(inner) = parse(folder, name, at)
        {
            gather(&inner, false, wide, folder, modules, seen);
        }
    }
}

fn parse(folder: &Path, name: &str, at: &Place) -> Option<Module> {
    let source = sources::find(folder, name, "EXTENDS", at).ok()?;
    let text = files::module_text(&source.text, source.select.as_deref()).unwrap_or(source.text);
    let tokens = lexer::lex(&source.file, &text).ok()?;
    Parser::new(&source.file, tokens).module().ok()
}

pub(super) fn key_module(module: &mut Module, folder: &Path) {
    let own: BTreeSet<&str> = module
        .units
        .iter()
        .flat_map(|unit| match unit {
            Unit::Def(def) => vec![def.name.as_str()],
            Unit::Constants(names) => names.iter().map(|(n, _, _)| n.as_str()).collect(),
            Unit::Variables(names) => names.iter().map(|(n, _)| n.as_str()).collect(),
            _ => Vec::new(),
        })
        .collect();
    let ops: BTreeSet<&str> = reach(module, folder, false)
        .into_iter()
        .filter(|op| !own.contains(op))
        .collect();
    if ops.is_empty() {
        return;
    }
    let mut key = |name: &mut String| {
        if ops.contains(name.as_str())
            && let Some(module) = owner(name.as_str())
        {
            *name = format!("{module}{MARK}{name}");
        }
    };
    for unit in &mut module.units {
        match unit {
            Unit::Def(def) => def_names(def, &mut key),
            Unit::Assume(_, e) => names_mut(e, &mut key),
            Unit::Instance(instance) => instance
                .with
                .iter_mut()
                .for_each(|(_, v)| names_mut(v, &mut key)),
            _ => {}
        }
    }
}

pub(super) fn after_load(model: &mut Model, root: &Path, folder: &Path) -> Result<(), Refusal> {
    refuse_symbols(model)?;
    let reached = sources::root(root)
        .ok()
        .and_then(|source| {
            let text = files::module_text(&source.text, None).unwrap_or(source.text);
            let tokens = lexer::lex(&source.file, &text).ok()?;
            Parser::new(&source.file, tokens).module().ok()
        })
        .map(|module| reach(&module, folder, true))
        .unwrap_or_default();
    cfg_names::refuse_unknown(model, &reached)?;
    let taken = meanings(model);
    cfg_names::refuse_standard(model, &reached, &taken)?;
    settle(model, &taken);
    Ok(())
}

fn meanings(model: &Model) -> BTreeSet<String> {
    let mut taken: BTreeSet<String> = model.defs.keys().cloned().collect();
    taken.extend(model.constants.iter().map(|(name, _, _)| name.clone()));
    taken.extend(model.variables.iter().map(|(name, _)| name.clone()));
    for def in model.defs.values() {
        def_bound(def, &mut taken);
    }
    for (_, e) in &model.assumes {
        bound_in(e, &mut taken);
    }
    taken
}

fn settle(model: &mut Model, taken: &BTreeSet<String>) {
    let mut back = |name: &mut String| {
        if let Some(op) = key_operator(name)
            && !taken.contains(op)
        {
            *name = op.to_string();
        }
    };
    for def in model.defs.values_mut() {
        def_names(def, &mut back);
    }
    for (_, e) in &mut model.assumes {
        names_mut(e, &mut back);
    }
}

pub(super) fn refuse_symbols(model: &Model) -> Result<(), Refusal> {
    let symbol = |name: &str| standard_symbol(name.rsplit('!').next().unwrap_or(name));
    let refuse = |name: &str, at: &Place| -> Result<(), Refusal> {
        let name = name.rsplit('!').next().unwrap_or(name);
        Err(Refusal::unsupported(
            at.clone(),
            &format!(
                "a definition, parameter or CONSTANT named by the standard operator symbol {name}: Talia reads {name} as the operator of the standard modules wherever it is written"
            ),
        ))
    };
    for (name, _, at) in &model.constants {
        if symbol(name) {
            return refuse(name, at);
        }
    }
    let mut lets = Vec::new();
    for def in model.defs.values() {
        lets.push(def);
        let mut found = Vec::new();
        def_exprs(def, &mut |e| lets_in(e, &mut found));
        for (name, at) in found {
            if symbol(&name) {
                return refuse(&name, &at);
            }
        }
    }
    for def in lets {
        if symbol(&def.name) {
            return refuse(&def.name, &def.at);
        }
        if let Some((name, _)) = def.params.iter().find(|(name, _)| symbol(name)) {
            return refuse(name, &def.at);
        }
    }
    Ok(())
}

pub(super) fn standard_symbol(name: &str) -> bool {
    super::ops::standard_infix(name) || name == "-."
}

pub(super) fn captures(def: &Def, f: &str, g: &str) -> bool {
    def_calls(def, f, g, false)
}

fn def_calls(def: &Def, f: &str, g: &str, outer: bool) -> bool {
    let under = outer || def.params.iter().any(|(name, _)| name == g);
    match &def.body {
        DefBody::Expr(body) => calls_under(body, f, g, under),
        DefBody::Function(binders, body) => {
            binders
                .iter()
                .filter_map(|b| b.domain.as_ref())
                .any(|d| calls_under(d, f, g, under))
                || calls_under(
                    body,
                    f,
                    g,
                    under || binders.iter().any(|b| bound_by(&b.pattern, g)),
                )
        }
        DefBody::Instance(_) => false,
    }
}

fn bound_by(p: &Pattern, g: &str) -> bool {
    match p {
        Pattern::Name(name) => name == g,
        Pattern::Tuple(names) => names.iter().any(|name| name == g),
    }
}

fn calls_under(e: &Expr, f: &str, g: &str, under: bool) -> bool {
    let go =
        |inner: &Expr, under: bool| crate::stack::maybe_grow(|| calls_under(inner, f, g, under));
    let scoped = |binders: &[super::ast::Binder], body: &Expr| {
        binders
            .iter()
            .filter_map(|b| b.domain.as_ref())
            .any(|d| go(d, under))
            || go(
                body,
                under || binders.iter().any(|b| bound_by(&b.pattern, g)),
            )
    };
    match &e.kind {
        Kind::Name(name, args) => (under && name == f) || args.iter().any(|a| go(a, under)),
        Kind::Quant(_, binders, body)
        | Kind::FnCons(binders, body)
        | Kind::SetMap(body, binders) => scoped(binders, body),
        Kind::SetFilter(binder, body) | Kind::Choose(binder, body) => {
            scoped(std::slice::from_ref(&**binder), body)
        }
        Kind::Lambda(names, body) => go(body, under || names.iter().any(|n| n == g)),
        Kind::Let(defs, body) => {
            let inner = under || defs.iter().any(|d| d.name == g);
            defs.iter().any(|d| def_calls(d, f, g, inner)) || go(body, inner)
        }
        _ => super::expr_walk::children(e)
            .into_iter()
            .any(|c| go(c, under)),
    }
}

fn def_exprs<'d>(def: &'d Def, f: &mut dyn FnMut(&'d Expr)) {
    match &def.body {
        DefBody::Expr(body) => f(body),
        DefBody::Function(binders, body) => {
            binders
                .iter()
                .filter_map(|b| b.domain.as_ref())
                .for_each(&mut *f);
            f(body);
        }
        DefBody::Instance(instance) => instance.with.iter().for_each(|(_, v)| f(v)),
    }
}

fn def_names(def: &mut Def, f: &mut dyn FnMut(&mut String)) {
    match &mut def.body {
        DefBody::Expr(body) => names_mut(body, f),
        DefBody::Function(binders, body) => {
            for domain in binders.iter_mut().filter_map(|b| b.domain.as_mut()) {
                names_mut(domain, f);
            }
            names_mut(body, f);
        }
        DefBody::Instance(instance) => instance.with.iter_mut().for_each(|(_, v)| names_mut(v, f)),
    }
}

fn names_mut(e: &mut Expr, f: &mut dyn FnMut(&mut String)) {
    if let Kind::Name(name, _) = &mut e.kind {
        f(name);
    }
    for child in super::expr_walk::children_mut(e) {
        crate::stack::maybe_grow(|| names_mut(child, f));
    }
}

fn def_bound(def: &Def, out: &mut BTreeSet<String>) {
    out.extend(def.params.iter().map(|(name, _)| name.clone()));
    if let DefBody::Function(binders, _) = &def.body {
        binders.iter().for_each(|b| pattern(&b.pattern, out));
    }
    def_exprs(def, &mut |e| bound_in(e, out));
}

fn pattern(p: &Pattern, out: &mut BTreeSet<String>) {
    match p {
        Pattern::Name(name) => {
            out.insert(name.clone());
        }
        Pattern::Tuple(names) => out.extend(names.iter().cloned()),
    }
}

fn bound_in(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.kind {
        Kind::Quant(_, binders, _) | Kind::SetMap(_, binders) | Kind::FnCons(binders, _) => {
            binders.iter().for_each(|b| pattern(&b.pattern, out));
        }
        Kind::SetFilter(binder, _) | Kind::Choose(binder, _) => pattern(&binder.pattern, out),
        Kind::Let(defs, _) => {
            for def in defs {
                out.insert(def.name.clone());
                out.extend(def.params.iter().map(|(name, _)| name.clone()));
                if let DefBody::Function(binders, _) = &def.body {
                    binders.iter().for_each(|b| pattern(&b.pattern, out));
                }
            }
        }
        Kind::Lambda(names, _) => out.extend(names.iter().cloned()),
        _ => {}
    }
    for child in super::expr_walk::children(e) {
        crate::stack::maybe_grow(|| bound_in(child, out));
    }
}

fn lets_in(e: &Expr, out: &mut Vec<(String, Place)>) {
    if let Kind::Let(defs, _) = &e.kind {
        for def in defs {
            out.push((def.name.clone(), def.at.clone()));
            out.extend(
                def.params
                    .iter()
                    .map(|(name, _)| (name.clone(), def.at.clone())),
            );
        }
    }
    for child in super::expr_walk::children(e) {
        crate::stack::maybe_grow(|| lets_in(child, out));
    }
}

mod cfg_names;
#[cfg(test)]
mod tests;
