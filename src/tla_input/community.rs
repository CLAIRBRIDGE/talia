use super::Refusal;
use super::ast::{Def, DefBody, Expr, Kind, Pattern};
use super::infer::{IResult, Infer, Pending};
use super::load::Model;
use super::sources::{Origin, Same};
use super::types::Ty;
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicBool, Ordering};

static TABLE_OFF: AtomicBool = AtomicBool::new(false);

pub fn disable_table() {
    TABLE_OFF.store(true, Ordering::Relaxed);
}

pub(super) struct Row {
    module: &'static str,
    pub(super) op: &'static str,
    arity: usize,
    native: &'static str,
    speed_only: bool,
}

const fn row(module: &'static str, op: &'static str, arity: usize, native: &'static str) -> Row {
    Row {
        module,
        op,
        arity,
        native,
        speed_only: false,
    }
}

const fn speed(module: &'static str, op: &'static str, arity: usize, native: &'static str) -> Row {
    Row {
        speed_only: true,
        ..row(module, op, arity, native)
    }
}

const ROWS: &[Row] = &[
    row("SequencesExt", "IsPrefix", 2, "§IsPrefix"),
    row("SequencesExt", "IsStrictPrefix", 2, "§IsStrictPrefix"),
    row("SequencesExt", "RemoveAt", 2, "§RemoveAt"),
    row("SequencesExt", "ToSet", 1, "§ToSet"),
    row("SequencesExt", "SeqOf", 2, "§SeqOf"),
    row("SequencesExt", "BoundedSeq", 2, "§SeqOf"),
    row(
        "SequencesExt",
        "LongestCommonPrefix",
        1,
        "§LongestCommonPrefix",
    ),
    speed("FiniteSetsExt", "Max", 1, "§Max"),
    speed("FiniteSetsExt", "Min", 1, "§Min"),
    row("Functions", "Range", 1, "§Range"),
    row("Functions", "SumFunctionOnSet", 2, "§SumOn"),
    row("Functions", "SumFunction", 1, "§Sum"),
    row("Functions", "FoldFunctionOnSet", 4, "§SumOn"),
    row("Functions", "FoldFunction", 3, "§Sum"),
];

pub fn native(name: &str) -> Option<&'static str> {
    ROWS.iter()
        .find(|row| row.native == name)
        .map(|row| row.native)
}

fn recognized(model: &Model) -> BTreeMap<String, String> {
    model
        .sources
        .iter()
        .filter(|(_, read)| {
            read.origin == Origin::Shipped
                || (read.origin == Origin::Library && read.same == Same::Bytes)
        })
        .map(|(name, read)| (read.file.clone(), name.clone()))
        .collect()
}

fn reaches_shipped_only(model: &Model, def: &Def) -> Result<(), Option<String>> {
    let same: HashMap<&str, Same> = model
        .sources
        .values()
        .map(|read| (read.file.as_str(), read.same))
        .collect();
    let mut seen = vec![def.name.clone()];
    let mut stack = vec![def];
    while let Some(current) = stack.pop() {
        match same.get(&*current.at.file) {
            None => return Err(None),
            Some(Same::Changed) => return Err(Some(current.at.file.to_string())),
            Some(_) => {}
        }
        let mut exprs: Vec<&Expr> = match &current.body {
            DefBody::Expr(body) => vec![body],
            DefBody::Function(binders, body) => binders
                .iter()
                .filter_map(|binder| binder.domain.as_ref())
                .chain(std::iter::once(body))
                .collect(),
            DefBody::Instance(_) => return Err(None),
        };
        while let Some(e) = exprs.pop() {
            if let Kind::Name(name, _) = &e.kind
                && model.replacement(name).is_some()
            {
                return Err(None);
            }
            if let Kind::Name(name, _) = &e.kind
                && let Some(next) = model.defs.get(name)
                && !seen.contains(name)
            {
                seen.push(name.clone());
                stack.push(next);
            }
            exprs.extend(super::emit::stmt::children(e));
        }
    }
    Ok(())
}

fn is_plus(e: &Expr) -> bool {
    matches!(&e.kind, Kind::OpArg(symbol) if symbol == "+")
}

fn native_args(row: &Row, args: &[Expr], at: &super::Place) -> Option<Vec<Expr>> {
    let zero = || Expr::new(Kind::Num(0), at.clone());
    match (row.op, args) {
        ("FoldFunctionOnSet", [op, base, f, keys]) if is_plus(op) => {
            Some(vec![f.clone(), keys.clone(), base.clone()])
        }
        ("FoldFunction", [op, base, f]) if is_plus(op) => Some(vec![f.clone(), base.clone()]),
        ("FoldFunctionOnSet" | "FoldFunction", _) => None,
        ("SumFunctionOnSet", [f, keys]) => Some(vec![f.clone(), keys.clone(), zero()]),
        ("SumFunction", [f]) => Some(vec![f.clone(), zero()]),
        _ => Some(args.to_vec()),
    }
}

pub fn recognize(model: &mut Model) -> Result<(), Refusal> {
    let table_off = TABLE_OFF.load(Ordering::Relaxed);
    let files = recognized(model);
    let modules: HashMap<String, String> = model
        .sources
        .iter()
        .map(|(name, read)| (read.file.clone(), name.clone()))
        .collect();
    let called = super::community_report::called(model);
    let mut targets: HashMap<String, &'static Row> = HashMap::new();
    let mut warnings = Vec::new();
    for def in model.defs.values() {
        let Some(module) = modules.get(&*def.at.file) else {
            continue;
        };
        let op = def.name.rsplit('!').next().unwrap_or(&def.name);
        let Some(row) = ROWS.iter().find(|row| {
            row.module == module
                && row.op == op
                && row.arity == def.params.len()
                && !(table_off && row.speed_only)
        }) else {
            continue;
        };
        if model.replacement(&def.name).is_some() {
            continue;
        }
        let own = if files.contains_key(&*def.at.file) {
            Ok(())
        } else {
            Err(model.sources[module.as_str()].same == Same::Changed)
                .map_err(|changed| changed.then(|| def.at.file.to_string()))
        };
        match own.and_then(|()| reaches_shipped_only(model, def)) {
            Ok(()) => {
                targets.insert(def.name.clone(), row);
            }
            Err(Some(file)) if called.contains(&def.name) => {
                warnings.push(super::community_report::differs(
                    model, &file, row.module, op,
                ));
            }
            Err(_) => {}
        }
    }
    super::community_report::paths(model, &targets, &called, warnings);
    if targets.is_empty() {
        return Ok(());
    }
    #[cfg(test)]
    let places: HashMap<String, super::Place> = targets
        .keys()
        .map(|name| (name.clone(), model.defs[name].at.clone()))
        .collect();
    let mut hook = |e: &mut Expr, bound: &[String]| -> Result<bool, Refusal> {
        let at = e.at.clone();
        if let Kind::Name(name, args) = &mut e.kind
            && !bound.contains(name)
            && let Some(row) = targets.get(name.as_str())
            && args.len() == row.arity
            && let Some(new_args) = native_args(row, args, &at)
        {
            #[cfg(test)]
            super::semantic::observe::recognized(&at, &places[name.as_str()]);
            *name = row.native.to_string();
            *args = new_args;
        }
        Ok(false)
    };
    for def in model.defs.values_mut() {
        let mut bound: Vec<String> = def.params.iter().map(|(name, _)| name.clone()).collect();
        match &mut def.body {
            DefBody::Expr(body) => super::expand::visit(body, &mut bound, &mut hook)?,
            DefBody::Function(binders, body) => {
                for binder in binders.iter_mut() {
                    if let Some(domain) = &mut binder.domain {
                        super::expand::visit(domain, &mut bound, &mut hook)?;
                    }
                    match &binder.pattern {
                        Pattern::Name(name) => bound.push(name.clone()),
                        Pattern::Tuple(names) => bound.extend(names.iter().cloned()),
                    }
                }
                super::expand::visit(body, &mut bound, &mut hook)?;
            }
            DefBody::Instance(_) => {}
        }
    }
    for (_, assume) in &mut model.assumes {
        super::expand::visit(assume, &mut Vec::new(), &mut hook)?;
    }
    Ok(())
}

impl Infer<'_> {
    pub(super) fn community(&mut self, name: &str, tys: &[Ty], at: &super::Place) -> IResult<Ty> {
        let seq = |element: &Ty| Ty::Seq(Box::new(element.clone()));
        let set = |element: &Ty| Ty::Set(Box::new(element.clone()));
        let element = self.u.fresh();
        Ok(match name {
            "§IsPrefix" | "§IsStrictPrefix" => {
                self.unify(&tys[0], &seq(&element), at)?;
                self.unify(&tys[1], &seq(&element), at)?;
                Ty::Bool
            }
            "§RemoveAt" => {
                self.unify(&tys[0], &seq(&element), at)?;
                self.unify(&tys[1], &Ty::Int, at)?;
                tys[0].clone()
            }
            "§ToSet" => {
                self.unify(&tys[0], &seq(&element), at)?;
                set(&element)
            }
            "§SeqOf" => {
                self.unify(&tys[0], &set(&element), at)?;
                self.unify(&tys[1], &Ty::Int, at)?;
                set(&seq(&element))
            }
            "§LongestCommonPrefix" => {
                self.unify(&tys[0], &set(&seq(&element)), at)?;
                seq(&element)
            }
            "§Max" | "§Min" => {
                self.unify(&tys[0], &set(&Ty::Int), at)?;
                Ty::Int
            }
            "§Range" => {
                let key = self.u.fresh();
                self.pending.push(Pending::Apply {
                    f: tys[0].clone(),
                    args: vec![key],
                    literal: None,
                    result: element.clone(),
                    at: at.clone(),
                    key: None,
                });
                set(&element)
            }
            "§SumOn" | "§Sum" => {
                let key = self.u.fresh();
                self.pending.push(Pending::Apply {
                    f: tys[0].clone(),
                    args: vec![key.clone()],
                    literal: None,
                    result: Ty::Int,
                    at: at.clone(),
                    key: None,
                });
                if name == "§SumOn" {
                    self.unify(&tys[1], &set(&key), at)?;
                }
                self.unify(tys.last().expect("a base"), &Ty::Int, at)?;
                Ty::Int
            }
            other => unreachable!("a row of the table: {other}"),
        })
    }
}
