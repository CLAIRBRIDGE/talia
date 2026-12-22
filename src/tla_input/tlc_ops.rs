use super::ast::{DefBody, Expr, Kind};
use super::load::Model;
use super::scope::Global;
use super::{Place, Refusal, Warning};
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct Facts {
    pub pinned: bool,
    pub one_worker: bool,
}

fn refuse<T>(at: &Place, what: &str) -> Result<T, Refusal> {
    Err(Refusal::unsupported(at.clone(), what))
}

fn tlc_call<'e>(model: &Model, e: &'e Expr, op: &str) -> Option<&'e [Expr]> {
    match &e.kind {
        Kind::Name(name, args) if !args.is_empty() && model.table_op(name, &e.at) == Some(op) => {
            Some(args)
        }
        _ => None,
    }
}

fn config_test<'e>(model: &Model, e: &'e Expr) -> Option<(&'e str, &'e Expr)> {
    let Kind::Binary(op, lhs, rhs) = &e.kind else {
        return None;
    };
    let Kind::Field(record, field) = &lhs.kind else {
        return None;
    };
    let args = tlc_call(model, record, "TLCGet")?;
    (op == "=" && matches!(&args[0].kind, Kind::Str(key) if key == "config"))
        .then_some((field.as_str(), &**rhs))
}

pub(super) fn apply(model: &mut Model) -> Result<Facts, Refusal> {
    let mut facts = Facts::default();
    let mut warnings = Vec::new();
    assume_conjuncts(model, &mut facts, &mut warnings)?;
    let reached = super::java_out::reached(model);
    let names: Vec<String> = model
        .def_order
        .iter()
        .filter(|name| reached.contains(*name))
        .cloned()
        .collect();
    let mut sets = Vec::new();
    {
        let mut bodies: Vec<&Expr> = model.assumes.iter().map(|(_, e)| e).collect();
        for name in &names {
            if let Some(def) = model.defs.get(name) {
                bodies.extend(body_exprs(&def.body));
            }
        }
        for body in bodies {
            scan(model, body, &mut sets)?;
        }
        print_alternatives(model, &reached)?;
    }
    let mut seen: Vec<Place> = Vec::new();
    sets.retain(|(_, at)| {
        let first = !seen.contains(at);
        seen.push(at.clone());
        first
    });
    for (register, at) in &sets {
        let readers = unreached_readers(model, &reached, *register);
        let mut lines = vec![
            format!(
                "TLCSet({register}, ...) writes TLC's register {register}, and no part of the spec that Talia checks reads that register."
            ),
            "TLCSet is TRUE in TLC: Talia keeps the value TRUE, evaluates the written value, and drops the write.".into(),
        ];
        if !readers.is_empty() {
            lines.push(format!(
                "TLCGet({register}) is read only in {}, which the cfg does not reach.",
                readers.join(", ")
            ));
        }
        warnings.push(Warning {
            at: at.clone(),
            lines,
        });
    }
    let outputs: BTreeSet<String> = super::java_out::OUTPUT_CALLS
        .iter()
        .filter(|(_, name)| {
            model.replacement(name).is_none()
                && model
                    .defs
                    .get(*name)
                    .is_some_and(super::java_out::output_call)
        })
        .map(|(_, name)| name.to_string())
        .filter(|name| reached.contains(name))
        .collect();
    facts.pinned |= !outputs.is_empty();
    if !outputs.is_empty()
        && !matches!(
            model.global("PrintT", &model.root_place),
            Ok(Global::Builtin(_))
        )
    {
        let mut uses = super::java_out::roots(model);
        for name in &names {
            if let Some(def) = model.defs.get(name) {
                for e in body_exprs(&def.body) {
                    super::java_out::names(e, &mut uses);
                }
            }
        }
        let (name, at) = uses
            .into_iter()
            .find(|(used, _)| outputs.contains(*used))
            .unwrap_or(("CSVWrite", &model.root_place));
        let own = match model.replacement("PrintT") {
            Some((target, _)) => format!("a cfg substitution PrintT <- {target}"),
            None => "its own definition of PrintT".into(),
        };
        return refuse(
            at,
            &format!(
                "{name} in a spec with {own}: Talia writes a dropped call that writes a file with TLC's PrintT; rename the definition or remove the substitution"
            ),
        );
    }
    let places: Vec<Place> = sets.into_iter().map(|(_, at)| at).collect();
    for (_, e) in model.assumes.iter_mut() {
        rewrite(e, &outputs, &places);
    }
    for name in &names {
        let Some(def) = model.defs.get_mut(name) else {
            continue;
        };
        match &mut def.body {
            DefBody::Expr(e) => rewrite(e, &outputs, &places),
            DefBody::Function(_, e) => rewrite(e, &outputs, &places),
            DefBody::Instance(_) => {}
        }
    }
    model.warnings.extend(warnings);
    Ok(facts)
}

fn body_exprs(body: &DefBody) -> Vec<&Expr> {
    match body {
        DefBody::Expr(e) => vec![e],
        DefBody::Function(binders, e) => binders
            .iter()
            .filter_map(|binder| binder.domain.as_ref())
            .chain([e])
            .collect(),
        DefBody::Instance(instance) => instance.with.iter().map(|(_, e)| e).collect(),
    }
}

fn assume_conjuncts(
    model: &mut Model,
    facts: &mut Facts,
    warnings: &mut Vec<Warning>,
) -> Result<(), Refusal> {
    let mut assumes = std::mem::take(&mut model.assumes);
    for (_, assumption) in assumes.iter_mut() {
        let conjuncts = match &assumption.kind {
            Kind::Junction(true, list) => list.clone(),
            _ => vec![assumption.clone()],
        };
        let count = conjuncts.len();
        let mut kept = Vec::new();
        for conjunct in conjuncts {
            let lines: Vec<String> = match config_test(model, &conjunct) {
                Some(("mode", value)) if matches!(&value.kind, Kind::Str(mode) if mode == "bfs") => {
                    vec![
                        "this ASSUME conjunct reads TLCGet(\"config\").mode, the search mode of TLC.".into(),
                        "Talia's search is breadth-first: the value is \"bfs\" and the conjunct holds, so Talia dropped it.".into(),
                        "TLC 1.7.4 stops here: it does not know TLCGet(\"config\"). The pinned TLC 1.8 build gives \"bfs\" for a breadth-first run.".into(),
                    ]
                }
                Some(("worker", value)) if matches!(value.kind, Kind::Num(1)) => {
                    facts.one_worker = true;
                    vec![
                        "this ASSUME conjunct reads TLCGet(\"config\").worker, the number of TLC's workers.".into(),
                        "Talia's result is the same with any number of workers, so Talia dropped the conjunct.".into(),
                        "TLC stops here when it runs with more than one worker. TLC 1.7.4 always stops here: it does not know TLCGet(\"config\").".into(),
                    ]
                }
                _ => {
                    kept.push(conjunct);
                    continue;
                }
            };
            facts.pinned = true;
            warnings.push(Warning {
                at: conjunct.at.clone(),
                lines,
            });
        }
        if kept.len() == count {
            continue;
        }
        let at = assumption.at.clone();
        *assumption = match kept.len() {
            0 => Expr::new(Kind::Bool(true), at),
            _ => Expr::new(Kind::Junction(true, kept), at),
        };
    }
    model.assumes = assumes;
    Ok(())
}

fn scan(model: &Model, e: &Expr, sets: &mut Vec<(i64, Place)>) -> Result<(), Refusal> {
    if let Some(args) = tlc_call(model, e, "TLCGet") {
        return refuse(&e.at, &get_refusal(&args[0]));
    }
    if let Some(args) = tlc_call(model, e, "TLCSet") {
        match &args[0].kind {
            Kind::Num(register) if args.len() == 2 => sets.push((*register, e.at.clone())),
            Kind::Str(key) if key == "exit" => {
                return refuse(
                    &e.at,
                    "TLCSet(\"exit\", ...), a command that stops TLC's search (TLC then reports success): Talia has no such command; check the property directly",
                );
            }
            Kind::Str(key) => {
                return refuse(
                    &e.at,
                    &format!("TLCSet(\"{key}\", ...), a command to TLC: Talia has no such command"),
                );
            }
            _ => {
                return refuse(
                    &e.at,
                    "TLCSet with a register that is not an integer literal: Talia drops a register write only when it can show that nothing reads the register",
                );
            }
        }
    }
    for child in super::emit::stmt::children(e) {
        crate::stack::maybe_grow(|| scan(model, child, sets))?;
    }
    Ok(())
}

fn get_refusal(arg: &Expr) -> String {
    match &arg.kind {
        Kind::Str(key) if key == "level" => "TLCGet(\"level\"), the depth of the state in TLC's search: Talia does not give this value in an imported spec yet; write the depth as a variable of the spec".into(),
        Kind::Str(key) if key == "config" => "TLCGet(\"config\") in this form: Talia admits only the ASSUME conjuncts TLCGet(\"config\").mode = \"bfs\" and TLCGet(\"config\").worker = 1; write the value of this setting of TLC in the spec".into(),
        Kind::Str(key) if key.starts_with("-D") => {
            let property = &key[2..];
            format!(
                "TLCGet(\"{key}\") reads the Java system property {property} of TLC's run (TLC 1.7.4 does not know it): replace the call by the value that you give TLC with -D{property}=..."
            )
        }
        Kind::Str(key) if key == "all" => "TLCGet(\"all\"), every register of TLC, which TLC changes during its search: Talia has no such value; write the registers as variables of the spec".into(),
        Kind::Str(key) => format!(
            "TLCGet(\"{key}\"), a value of TLC's run that depends on the tool or changes during the search: Talia has no such value; write the value in the spec"
        ),
        Kind::Num(register) => format!(
            "TLCGet({register}) reads TLC's register {register}, which TLC changes during its search: Talia has no such value; write the register as a variable of the spec"
        ),
        _ => "TLCGet with an argument that is not a literal: Talia has no value of TLC's run or registers; write the value in the spec".into(),
    }
}

fn unreached_readers(model: &Model, reached: &BTreeSet<String>, register: i64) -> Vec<String> {
    fn reads(model: &Model, e: &Expr, register: i64) -> bool {
        if let Some(args) = tlc_call(model, e, "TLCGet")
            && matches!(args[0].kind, Kind::Num(n) if n == register)
        {
            return true;
        }
        super::emit::stmt::children(e)
            .into_iter()
            .any(|child| reads(model, child, register))
    }
    let readers: Vec<String> = model
        .def_order
        .iter()
        .filter(|name| !reached.contains(*name))
        .filter(|name| {
            model.defs.get(*name).is_some_and(|def| {
                body_exprs(&def.body)
                    .into_iter()
                    .any(|e| reads(model, e, register))
            })
        })
        .cloned()
        .collect();
    readers
        .iter()
        .filter(|name| {
            name.split_once('!')
                .is_none_or(|(head, _)| !readers.iter().any(|other| other == head))
        })
        .cloned()
        .collect()
}

fn rewrite(e: &mut Expr, outputs: &BTreeSet<String>, sets: &[Place]) {
    if let Kind::Name(name, args) = &e.kind
        && super::table_keys::spells(name, "TLCSet")
        && args.len() == 2
        && sets.contains(&e.at)
    {
        let value = args[1].clone();
        e.kind = Kind::Binary("=".into(), Box::new(value.clone()), Box::new(value));
    } else if let Kind::Name(name, args) = &mut e.kind
        && outputs.contains(name.as_str())
        && !args.is_empty()
    {
        let mark = format!("{}{name}", super::java_out::OUTPUT_MARK);
        let mut items = vec![Expr::new(Kind::Str(mark), e.at.clone())];
        items.append(args);
        let tuple = Expr::new(Kind::Tuple(items), e.at.clone());
        e.kind = Kind::Name("PrintT".into(), vec![tuple]);
    }
    for child in super::shadow::children_mut(e) {
        crate::stack::maybe_grow(|| rewrite(child, outputs, sets));
    }
}

fn print_alternatives(model: &Model, reached: &BTreeSet<String>) -> Result<(), Refusal> {
    let cfg = &model.cfg;
    let mut todo: Vec<&str> = cfg
        .invariants
        .iter()
        .chain(&cfg.properties)
        .map(|(name, _)| name.as_str())
        .collect();
    let mut seen = BTreeSet::new();
    while let Some(name) = todo.pop() {
        let Some(def) = model.def_named(name) else {
            continue;
        };
        if !seen.insert(def.name.clone()) || !reached.contains(&def.name) {
            continue;
        }
        for body in body_exprs(&def.body) {
            find_print_alternative(model, body, &mut Vec::new())?;
            let mut names = Vec::new();
            super::java_out::names(body, &mut names);
            todo.extend(names.into_iter().map(|(name, _)| name));
        }
    }
    Ok(())
}

fn is_print<'e>(model: &'e Model, e: &'e Expr, lets: &[(&str, &'e Expr)], depth: usize) -> bool {
    let Kind::Name(name, _) = &e.kind else {
        return false;
    };
    if depth > 32 {
        return false;
    }
    if let Some((_, body)) = lets.iter().rev().find(|(local, _)| *local == name.as_str()) {
        return is_print(model, body, lets, depth + 1);
    }
    match model.global(name, &e.at) {
        Ok(Global::Builtin(builtin)) => builtin == "PrintT",
        Ok(Global::Def(def)) => match &def.body {
            DefBody::Expr(body) => is_print(model, body, &[], depth + 1),
            _ => false,
        },
        _ => false,
    }
}

fn find_print_alternative<'e>(
    model: &'e Model,
    e: &'e Expr,
    lets: &mut Vec<(&'e str, &'e Expr)>,
) -> Result<(), Refusal> {
    if let Kind::Junction(false, alternatives) = &e.kind {
        for alternative in alternatives {
            if is_print(model, alternative, lets, 0) {
                return refuse(
                    &alternative.at,
                    "PrintT as an alternative (\\/) inside an invariant or a property: PrintT is TRUE, so in TLC the print is the only sign of a failure; check the real invariant directly",
                );
            }
        }
    }
    let before = lets.len();
    if let Kind::Let(defs, _) = &e.kind {
        for def in defs {
            if let DefBody::Expr(body) = &def.body {
                lets.push((def.name.as_str(), body));
            }
        }
    }
    for child in super::emit::stmt::children(e) {
        crate::stack::maybe_grow(|| find_print_alternative(model, child, lets))?;
    }
    lets.truncate(before);
    Ok(())
}
