use super::ast::{Binder, Def, DefBody, Expr, Kind, Module, Pattern, Unit};
use super::expr_walk::{children, children_mut, first_temporal_expr, names_in};
use super::load::Model;
use super::{Place, Refusal, lexer, parser::Parser, sources};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Default)]
pub struct Admitted(BTreeMap<String, (Vec<String>, BTreeSet<String>)>);

const SHAPE: &str = "a module instanced with parameters";

pub(super) fn add(model: &mut Model, def: &Def, folder: &Path) -> Result<(), Refusal> {
    let DefBody::Instance(instance) = &def.body else {
        return Ok(());
    };
    if def.params.is_empty()
        || def.params.iter().any(|(_, arity)| *arity > 0)
        || !instance.with.is_empty()
        || instance.local
        || super::load::is_standard(&instance.module)
        || !constant_module(folder, &instance.module, &instance.at, 0)
    {
        return Ok(());
    }
    let site = super::instance_enabled::Site::Named;
    super::load::add_instance(model, instance, Some(&def.name), folder, site)?;
    let names = model
        .instances
        .last()
        .map(|(_, _, names)| names.clone())
        .unwrap_or_default();
    let params: Vec<String> = def.params.iter().map(|(name, _)| name.clone()).collect();
    for name in &names {
        let found = &model.defs[name];
        if let Some(at) = first_temporal(found) {
            return Err(Refusal::unsupported(
                at,
                &format!(
                    "{SHAPE} that writes a prime, ENABLED or a temporal operator (census INST4)"
                ),
            ));
        }
    }
    let mut reading: BTreeSet<String> = BTreeSet::new();
    loop {
        let before = reading.len();
        for name in &names {
            let reads = |n: &str| params.iter().any(|p| p == n) || reading.contains(n);
            if !reading.contains(name) && mentions_def(&model.defs[name], &reads) {
                reading.insert(name.clone());
            }
        }
        if reading.len() == before {
            break;
        }
    }
    for name in &reading {
        let found = &model.defs[name];
        let lets = |e: &Expr| let_function(e, &|n| params.iter().any(|p| p == n));
        let bad = match &found.body {
            DefBody::Expr(body) => cycle(model, &names, name) || lets(body),
            _ => true,
        };
        if bad {
            return Err(Refusal::unsupported(
                found.at.clone(),
                &format!(
                    "a function definition, RECURSIVE definition or LET function of {SHAPE} that reads a parameter (census INST4)"
                ),
            ));
        }
    }
    for name in &names {
        let found = model.defs.get_mut(name).expect("added above");
        if reading.contains(name) {
            let mut new: Vec<(String, usize)> = params.iter().map(|p| (p.clone(), 0)).collect();
            new.append(&mut found.params);
            found.params = new;
        }
        if let DefBody::Expr(body) = &mut found.body {
            pass_params(body, &reading, &params, &found.at);
        }
    }
    model
        .inst_params
        .0
        .insert(def.name.clone(), (params, reading));
    Ok(())
}

pub(super) fn rewrite(model: &mut Model) -> Result<(), Refusal> {
    if model.inst_params.0.is_empty() {
        return Ok(());
    }
    let admitted = std::mem::take(&mut model.inst_params);
    let constant_level = |name: &str| -> bool { reads_no_variable(model, name) };
    let mut out: Vec<(String, DefBody)> = Vec::new();
    for (name, def) in &model.defs {
        let mut body = def.body.clone();
        let mut bound: Vec<(String, bool)> =
            def.params.iter().map(|(p, _)| (p.clone(), false)).collect();
        let changed = match &mut body {
            DefBody::Expr(e) => uses(e, &admitted, model, &constant_level, &mut bound)?,
            DefBody::Function(binders, e) => {
                let mut changed = false;
                for binder in binders.iter_mut() {
                    if let Some(domain) = &mut binder.domain {
                        changed |= uses(domain, &admitted, model, &constant_level, &mut bound)?;
                    }
                }
                let mark = bound.len();
                push_binders(binders, model, &constant_level, &mut bound);
                changed |= uses(e, &admitted, model, &constant_level, &mut bound)?;
                bound.truncate(mark);
                changed
            }
            DefBody::Instance(_) => false,
        };
        if changed {
            out.push((name.clone(), body));
        }
    }
    let mut assumes = model.assumes.clone();
    for (_, e) in &mut assumes {
        uses(e, &admitted, model, &constant_level, &mut Vec::new())?;
    }
    for (name, body) in out {
        model.defs.get_mut(&name).expect("a definition").body = body;
    }
    model.assumes = assumes;
    model.inst_params = admitted;
    Ok(())
}

pub(super) fn mark_segment(path: &mut [String], kept: &mut Vec<Expr>, args: Vec<Expr>) {
    if let (false, Some(name)) = (args.is_empty(), path.last_mut()) {
        name.push_str(&format!("({})", args.len()));
        kept.extend(args);
    }
}

pub(super) fn plain_path(path: &[String]) -> String {
    let names: Vec<&str> = path.iter().filter_map(|s| s.split('(').next()).collect();
    names.join("!")
}

fn constant_module(folder: &Path, name: &str, at: &Place, depth: usize) -> bool {
    let Ok(source) = sources::find(folder, name, "INSTANCE", at) else {
        return false;
    };
    let text = super::files::module_text(&source.text, source.select.as_deref())
        .unwrap_or_else(|| source.text.clone());
    let Ok(tokens) = lexer::lex(&source.file, &text) else {
        return false;
    };
    let Ok(module): Result<Module, _> = Parser::new(&source.file, tokens).module() else {
        return false;
    };
    let units_ok = module.units.iter().all(|unit| match unit {
        Unit::Variables(_) | Unit::Instance(_) | Unit::Unsupported(..) => false,
        Unit::Def(def) => !matches!(def.body, DefBody::Instance(_)),
        _ => true,
    });
    units_ok
        && depth < 8
        && module.extends.iter().all(|(inner, place)| {
            super::load::is_standard(inner) || constant_module(folder, inner, place, depth + 1)
        })
}

fn reads_no_variable(model: &Model, name: &str) -> bool {
    fn go(model: &Model, name: &str, seen: &mut BTreeSet<String>) -> bool {
        if model.variables.iter().any(|(v, _)| v == name) {
            return false;
        }
        if !seen.insert(name.to_string()) {
            return true;
        }
        match model.def_named(name) {
            Some(def) => {
                let mut ok = true;
                let mut check = |n: &str| ok &= go(model, n, seen);
                match &def.body {
                    DefBody::Expr(e) => names_in(e, &mut check),
                    DefBody::Function(binders, e) => {
                        for b in binders {
                            if let Some(d) = &b.domain {
                                names_in(d, &mut check);
                            }
                        }
                        names_in(e, &mut check);
                    }
                    DefBody::Instance(_) => return false,
                }
                ok && first_temporal(def).is_none()
            }
            None => true,
        }
    }
    go(model, name, &mut BTreeSet::new())
}

fn uses(
    e: &mut Expr,
    admitted: &Admitted,
    model: &Model,
    constant_level: &dyn Fn(&str) -> bool,
    bound: &mut Vec<(String, bool)>,
) -> Result<bool, Refusal> {
    if let Kind::Through(path, args) = &e.kind
        && let [instance, op] = path.as_slice()
        && !op.contains('(')
        && let Some((params, reading)) = admitted.0.get(instance)
        && args.len() == params.len()
    {
        let target = format!("{instance}!{op}");
        let arity0 = model.defs.get(&target).is_some_and(|def| {
            def.params.len()
                == if reading.contains(&target) {
                    params.len()
                } else {
                    0
                }
        });
        if arity0 {
            for arg in args {
                let ok = match &arg.kind {
                    Kind::Name(name, none) if none.is_empty() => {
                        match bound.iter().rev().find(|(known, _)| known == name) {
                            Some((_, constant)) => *constant,
                            None => model.constants.iter().any(|(c, _, _)| c == name),
                        }
                    }
                    _ => false,
                };
                if !ok {
                    return Err(Refusal::unsupported(
                        arg.at.clone(),
                        "an argument of an INSTANCE with parameters that is not a CONSTANT or a name bound in a set that reads no VARIABLE (census INST4)",
                    ));
                }
            }
            let args = if reading.contains(&target) {
                args.clone()
            } else {
                Vec::new()
            };
            e.kind = Kind::Name(target, args);
            return Ok(true);
        }
    }
    let mut changed = false;
    match &mut e.kind {
        Kind::SetFilter(binder, body) => {
            changed |= domains(
                std::slice::from_mut(&mut **binder),
                admitted,
                model,
                constant_level,
                bound,
            )?;
            let mark = bound.len();
            push_binders(
                std::slice::from_ref(&**binder),
                model,
                constant_level,
                bound,
            );
            changed |= uses(body, admitted, model, constant_level, bound)?;
            bound.truncate(mark);
        }
        Kind::Choose(binder, body) => {
            changed |= domains(
                std::slice::from_mut(&mut **binder),
                admitted,
                model,
                constant_level,
                bound,
            )?;
            let mark = bound.len();
            push_binders(
                std::slice::from_ref(&**binder),
                model,
                constant_level,
                bound,
            );
            changed |= uses(body, admitted, model, constant_level, bound)?;
            bound.truncate(mark);
        }
        Kind::SetMap(body, binders)
        | Kind::FnCons(binders, body)
        | Kind::Quant(_, binders, body) => {
            changed |= domains(binders, admitted, model, constant_level, bound)?;
            let mark = bound.len();
            push_binders(binders, model, constant_level, bound);
            changed |= uses(body, admitted, model, constant_level, bound)?;
            bound.truncate(mark);
        }
        Kind::Lambda(names, body) => {
            let mark = bound.len();
            bound.extend(names.iter().map(|n| (n.clone(), false)));
            changed |= uses(body, admitted, model, constant_level, bound)?;
            bound.truncate(mark);
        }
        Kind::Let(defs, body) => {
            let mark = bound.len();
            for def in defs.iter_mut() {
                let inner = bound.len();
                bound.extend(def.params.iter().map(|(p, _)| (p.clone(), false)));
                bound.push((def.name.clone(), false));
                match &mut def.body {
                    DefBody::Expr(value) => {
                        changed |= uses(value, admitted, model, constant_level, bound)?
                    }
                    DefBody::Function(binders, value) => {
                        changed |= domains(binders, admitted, model, constant_level, bound)?;
                        push_binders(binders, model, constant_level, bound);
                        changed |= uses(value, admitted, model, constant_level, bound)?;
                    }
                    DefBody::Instance(_) => {}
                }
                bound.truncate(inner);
                bound.push((def.name.clone(), false));
            }
            changed |= uses(body, admitted, model, constant_level, bound)?;
            bound.truncate(mark);
        }
        _ => {
            for child in children_mut(e) {
                changed |= uses(child, admitted, model, constant_level, bound)?;
            }
        }
    }
    Ok(changed)
}

fn domains(
    binders: &mut [Binder],
    admitted: &Admitted,
    model: &Model,
    constant_level: &dyn Fn(&str) -> bool,
    bound: &mut Vec<(String, bool)>,
) -> Result<bool, Refusal> {
    let mut changed = false;
    for binder in binders {
        if let Some(domain) = &mut binder.domain {
            changed |= uses(domain, admitted, model, constant_level, bound)?;
        }
    }
    Ok(changed)
}

fn push_binders(
    binders: &[Binder],
    model: &Model,
    constant_level: &dyn Fn(&str) -> bool,
    bound: &mut Vec<(String, bool)>,
) {
    for binder in binders {
        let constant = binder.domain.as_ref().is_some_and(|domain| {
            let mut ok = first_temporal_expr(domain).is_none();
            names_in(domain, &mut |name| {
                let local = bound.iter().rev().find(|(known, _)| known == name);
                ok &= match local {
                    Some((_, constant)) => *constant,
                    None => {
                        model.constants.iter().any(|(c, _, _)| c == name) || constant_level(name)
                    }
                };
            });
            ok
        });
        match &binder.pattern {
            Pattern::Name(name) => bound.push((name.clone(), constant)),
            Pattern::Tuple(names) => bound.extend(names.iter().map(|n| (n.clone(), constant))),
        }
    }
}

fn pass_params(e: &mut Expr, reading: &BTreeSet<String>, params: &[String], at: &Place) {
    if let Kind::Name(name, args) = &mut e.kind
        && reading.contains(name.as_str())
    {
        let mut new: Vec<Expr> = params
            .iter()
            .map(|p| Expr::new(Kind::Name(p.clone(), Vec::new()), at.clone()))
            .collect();
        new.append(args);
        *args = new;
    }
    for child in children_mut(e) {
        pass_params(child, reading, params, at);
    }
}

fn cycle(model: &Model, names: &[String], name: &str) -> bool {
    let mut todo = vec![name.to_string()];
    let mut seen: BTreeSet<String> = BTreeSet::new();
    while let Some(next) = todo.pop() {
        let Some(def) = model.defs.get(&next) else {
            continue;
        };
        let mut found = false;
        let mut called = Vec::new();
        let mut check = |n: &str| {
            found |= n == name;
            if names.iter().any(|known| known == n) {
                called.push(n.to_string());
            }
        };
        match &def.body {
            DefBody::Expr(e) | DefBody::Function(_, e) => names_in(e, &mut check),
            DefBody::Instance(_) => {}
        }
        if found {
            return true;
        }
        todo.extend(called.into_iter().filter(|n| seen.insert(n.clone())));
    }
    false
}

fn mentions_def(def: &Def, reads: &dyn Fn(&str) -> bool) -> bool {
    let mut found = false;
    let mut check = |n: &str| found |= reads(n);
    match &def.body {
        DefBody::Expr(e) => names_in(e, &mut check),
        DefBody::Function(binders, e) => {
            for b in binders {
                if let Some(d) = &b.domain {
                    names_in(d, &mut check);
                }
            }
            names_in(e, &mut check);
        }
        DefBody::Instance(_) => {}
    }
    found
}

fn let_function(e: &Expr, reads: &dyn Fn(&str) -> bool) -> bool {
    if let Kind::Let(defs, _) = &e.kind
        && defs
            .iter()
            .any(|def| matches!(def.body, DefBody::Function(..)) && mentions_def(def, reads))
    {
        return true;
    }
    children(e)
        .into_iter()
        .any(|child| let_function(child, reads))
}

fn first_temporal(def: &Def) -> Option<Place> {
    match &def.body {
        DefBody::Expr(e) | DefBody::Function(_, e) => first_temporal_expr(e),
        DefBody::Instance(_) => None,
    }
}
