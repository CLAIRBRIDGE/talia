use super::Refusal;
use super::ast::{Def, DefBody, Expr, Kind, PathStep, Pattern};
use super::load::Model;
use std::collections::HashMap;

mod cleanup;

type R<T> = Result<T, Refusal>;

#[derive(Clone)]
struct Op {
    params: Vec<(String, usize)>,
    body: Expr,
}

pub(super) fn visit(
    e: &mut Expr,
    bound: &mut Vec<String>,
    hook: &mut dyn FnMut(&mut Expr, &[String]) -> R<bool>,
) -> R<()> {
    crate::stack::maybe_grow(|| visit_inner(e, bound, hook))
}

fn visit_binders(
    binders: &mut [super::ast::Binder],
    bound: &mut Vec<String>,
    hook: &mut dyn FnMut(&mut Expr, &[String]) -> R<bool>,
) -> R<usize> {
    for binder in binders.iter_mut() {
        if let Some(domain) = &mut binder.domain {
            visit(domain, bound, hook)?;
        }
    }
    let mut pushed = 0;
    for binder in binders.iter() {
        match &binder.pattern {
            Pattern::Name(name) => {
                bound.push(name.clone());
                pushed += 1;
            }
            Pattern::Tuple(names) => {
                bound.extend(names.iter().cloned());
                pushed += names.len();
            }
        }
    }
    Ok(pushed)
}

fn visit_inner(
    e: &mut Expr,
    bound: &mut Vec<String>,
    hook: &mut dyn FnMut(&mut Expr, &[String]) -> R<bool>,
) -> R<()> {
    if hook(e, bound)? {
        return Ok(());
    }
    match &mut e.kind {
        Kind::Name(_, args) | Kind::Through(_, args) => {
            for arg in args {
                visit(arg, bound, hook)?;
            }
        }
        Kind::SetFilter(binder, body) | Kind::Choose(binder, body) => {
            let pushed = visit_binders(std::slice::from_mut(&mut **binder), bound, hook)?;
            visit(body, bound, hook)?;
            bound.truncate(bound.len() - pushed);
        }
        Kind::SetMap(body, binders)
        | Kind::FnCons(binders, body)
        | Kind::Quant(_, binders, body) => {
            let pushed = visit_binders(binders, bound, hook)?;
            visit(body, bound, hook)?;
            bound.truncate(bound.len() - pushed);
        }
        Kind::Let(defs, body) => {
            let before = bound.len();
            for def in defs.iter_mut() {
                let outer = bound.len();
                bound.push(def.name.clone());
                bound.extend(def.params.iter().map(|(name, _)| name.clone()));
                match &mut def.body {
                    DefBody::Expr(value) => visit(value, bound, hook)?,
                    DefBody::Function(binders, value) => {
                        let pushed = visit_binders(binders, bound, hook)?;
                        visit(value, bound, hook)?;
                        bound.truncate(bound.len() - pushed);
                    }
                    DefBody::Instance(_) => {}
                }
                bound.truncate(outer);
                bound.push(def.name.clone());
            }
            visit(body, bound, hook)?;
            bound.truncate(before);
        }
        Kind::Lambda(names, body) => {
            let before = bound.len();
            bound.extend(names.iter().cloned());
            visit(body, bound, hook)?;
            bound.truncate(before);
        }
        Kind::Except(base, updates) => {
            visit(base, bound, hook)?;
            for (path, value) in updates {
                for step in path {
                    if let PathStep::Index(keys) = step {
                        for key in keys {
                            visit(key, bound, hook)?;
                        }
                    }
                }
                visit(value, bound, hook)?;
            }
        }
        Kind::Unary(_, a)
        | Kind::Prime(a)
        | Kind::Field(a, _)
        | Kind::Unchanged(a)
        | Kind::Enabled(a)
        | Kind::Always(a)
        | Kind::Eventually(a) => visit(a, bound, hook)?,
        Kind::Binary(_, a, b) | Kind::FnSet(a, b) | Kind::Action(_, a, b) | Kind::Fair(_, a, b) => {
            visit(a, bound, hook)?;
            visit(b, bound, hook)?;
        }
        Kind::Apply(f, args) => {
            visit(f, bound, hook)?;
            for arg in args {
                visit(arg, bound, hook)?;
            }
        }
        Kind::Junction(_, items) | Kind::SetEnum(items) | Kind::Tuple(items) => {
            for item in items {
                visit(item, bound, hook)?;
            }
        }
        Kind::Record(fields) | Kind::RecordSet(fields) => {
            for (_, value) in fields {
                visit(value, bound, hook)?;
            }
        }
        Kind::If(c, a, b) => {
            visit(c, bound, hook)?;
            visit(a, bound, hook)?;
            visit(b, bound, hook)?;
        }
        Kind::Case(arms, other) => {
            for (guard, value) in arms {
                visit(guard, bound, hook)?;
                visit(value, bound, hook)?;
            }
            if let Some(other) = other {
                visit(other, bound, hook)?;
            }
        }
        Kind::Num(_)
        | Kind::Str(_)
        | Kind::Bool(_)
        | Kind::At
        | Kind::Unsupported(_)
        | Kind::OpArg(_) => {}
    }
    Ok(())
}

fn free_names(e: &Expr) -> Vec<String> {
    let mut copy = e.clone();
    let mut out = Vec::new();
    let _ = visit(&mut copy, &mut Vec::new(), &mut |node, bound| {
        if let Kind::Name(name, _) = &node.kind
            && !bound.contains(name)
            && !out.contains(name)
        {
            out.push(name.clone());
        }
        Ok(false)
    });
    out
}

#[derive(Clone)]
enum Arg {
    Value(Expr),
    Op(Vec<String>, Expr),
}

fn substitute(template: &Expr, args: &HashMap<String, Arg>) -> Option<Expr> {
    let mut out = template.clone();
    let mut fits = true;
    let _ = visit(&mut out, &mut Vec::new(), &mut |node, bound| {
        let Kind::Name(name, call_args) = &node.kind else {
            return Ok(false);
        };
        if !fits || bound.contains(name) {
            return Ok(!fits);
        }
        let Some(arg) = args.get(name) else {
            return Ok(false);
        };
        let captured = |free: Vec<String>, own: &[String]| {
            free.iter()
                .any(|name| !own.contains(name) && bound.contains(name))
        };
        let replacement = match arg {
            Arg::Value(value) if call_args.is_empty() && !captured(free_names(value), &[]) => {
                Some(value.clone())
            }
            Arg::Op(params, body)
                if params.len() == call_args.len() && !captured(free_names(body), params) =>
            {
                let mut inner = HashMap::new();
                let mut all = true;
                for (param, call_arg) in params.iter().zip(call_args) {
                    match substitute(call_arg, args) {
                        Some(call_arg) => {
                            inner.insert(param.clone(), Arg::Value(call_arg));
                        }
                        None => all = false,
                    }
                }
                all.then(|| substitute_plain(body, &inner))
            }
            _ => None,
        };
        match replacement {
            Some(mut replacement) => {
                replacement.at = node.at.clone();
                node.replace_value(replacement);
            }
            None => fits = false,
        }
        Ok(true)
    });
    fits.then_some(out)
}

fn substitute_plain(body: &Expr, args: &HashMap<String, Arg>) -> Expr {
    let mut out = body.clone();
    let _ = visit(&mut out, &mut Vec::new(), &mut |node, bound| {
        if let Kind::Name(name, call_args) = &node.kind
            && call_args.is_empty()
            && !bound.contains(name)
            && let Some(Arg::Value(value)) = args.get(name)
        {
            let mut value = value.clone();
            value.at = node.at.clone();
            node.replace_value(value);
            return Ok(true);
        }
        Ok(false)
    });
    out
}

fn call_args(op: &Op, args: &[Expr]) -> Option<HashMap<String, Arg>> {
    if op.params.len() != args.len() {
        return None;
    }
    let mut map = HashMap::new();
    for ((param, arity), arg) in op.params.iter().zip(args) {
        let value = if *arity == 0 {
            Arg::Value(arg.clone())
        } else {
            match &arg.kind {
                Kind::Lambda(names, body) if names.len() == *arity => {
                    Arg::Op(names.clone(), (**body).clone())
                }
                Kind::Name(name, none) if none.is_empty() => {
                    let names: Vec<String> = (0..*arity).map(|k| format!("#arg{k}")).collect();
                    let call = names
                        .iter()
                        .map(|n| Expr::new(Kind::Name(n.clone(), Vec::new()), arg.at.clone()))
                        .collect();
                    Arg::Op(
                        names,
                        Expr::new(Kind::Name(name.clone(), call), arg.at.clone()),
                    )
                }
                _ => return None,
            }
        };
        map.insert(param.clone(), value);
    }
    Some(map)
}

struct Local {
    name: String,
    op: Op,
    depth: usize,
    siblings: Vec<String>,
}

fn expandable(def: &Def) -> bool {
    !def.params.is_empty() && !def.recursive && matches!(def.body, DefBody::Expr(_))
}

fn expand(
    e: &mut Expr,
    globals: &HashMap<String, (Op, Vec<String>)>,
    params: &[(String, usize)],
    builtin_select_seq: bool,
) -> R<()> {
    let mut locals: Vec<Local> = Vec::new();
    let mut outer: Vec<String> = params.iter().map(|(name, _)| name.clone()).collect();
    visit(e, &mut outer, &mut |node, bound| {
        if let Kind::Let(defs, _) = &node.kind {
            let siblings: Vec<String> = defs.iter().map(|def| def.name.clone()).collect();
            for def in defs.iter().filter(|def| expandable(def)) {
                let DefBody::Expr(body) = &def.body else {
                    unreachable!()
                };
                locals.push(Local {
                    name: def.name.clone(),
                    op: Op {
                        params: def.params.clone(),
                        body: body.clone(),
                    },
                    depth: bound.len(),
                    siblings: siblings.clone(),
                });
            }
            return Ok(false);
        }
        if let Kind::Name(name, args) = &mut node.kind
            && (builtin_select_seq && name == "SelectSeq"
                || super::table_keys::key_operator(name) == Some("SelectSeq"))
            && args.len() == 2
            && !bound.contains(name)
        {
            if let Some(cast) = args[1].casts.first() {
                return Err(super::annot::error(
                    &cast.at,
                    "a cast on an operator argument of SelectSeq cannot describe a value; cast the predicate result instead",
                ));
            }
            if let Kind::Name(test, none) = &args[1].kind
                && none.is_empty()
                && test != "selected"
            {
                let at = args[1].at.clone();
                let param = Expr::new(Kind::Name("selected".into(), Vec::new()), at.clone());
                let call = Expr::new(Kind::Name(test.clone(), vec![param]), at.clone());
                args[1] = Expr::new(Kind::Lambda(vec!["selected".into()], Box::new(call)), at);
            }
        }
        for _ in 0..64 {
            let Kind::Name(name, args) = &node.kind else {
                return Ok(false);
            };
            if args.is_empty() {
                return Ok(false);
            }
            let local = locals
                .iter()
                .rev()
                .find(|local| local.name == *name && bound.contains(name));
            let (op, captured) = match (local, globals.get(name)) {
                (Some(local), _) => {
                    let shadowed = |free: &String| {
                        !local.siblings.contains(free)
                            && bound
                                .iter()
                                .rposition(|known| known == free)
                                .is_some_and(|at| at >= local.depth)
                    };
                    let own: Vec<&String> = local.op.params.iter().map(|(p, _)| p).collect();
                    let captured = free_names(&local.op.body)
                        .iter()
                        .any(|free| !own.contains(&free) && shadowed(free));
                    (local.op.clone(), captured)
                }
                (None, Some((op, free))) if !bound.contains(name) => {
                    let own: Vec<&String> = op.params.iter().map(|(p, _)| p).collect();
                    let captured = free
                        .iter()
                        .any(|name| !own.contains(&name) && bound.contains(name));
                    (op.clone(), captured)
                }
                _ => return Ok(false),
            };
            let Some(map) = call_args(&op, args).filter(|_| !captured) else {
                return Ok(false);
            };
            let Some(replacement) = substitute(&op.body, &map) else {
                return Ok(false);
            };
            let mut replacement = super::cast::retain_checks(args, replacement);
            replacement.at = node.at.clone();
            node.replace_value(replacement);
        }
        Ok(false)
    })?;
    visit(e, &mut Vec::new(), &mut |node, _| {
        if let Kind::Let(defs, body) = &mut node.kind {
            cleanup::let_defs(defs, body);
            if defs.is_empty() {
                let at = node.at.clone();
                let body = std::mem::replace(&mut **body, Expr::new(Kind::Bool(true), at));
                node.replace_value(body);
            }
        }
        Ok(false)
    })
}

fn higher_order(def: &Def) -> bool {
    def.params.iter().any(|(_, arity)| *arity > 0)
        && !def.recursive
        && matches!(def.body, DefBody::Expr(_))
}

pub(super) fn expand_model(model: &mut Model) -> R<()> {
    #[cfg(test)]
    super::semantic::observe::before_expansion(model);
    let builtin_select_seq = matches!(
        model.global("SelectSeq", &model.root_place),
        Ok(super::scope::Global::Builtin("SelectSeq"))
    );
    let names: Vec<String> = model
        .defs
        .keys()
        .map(String::as_str)
        .chain(model.replaced_names())
        .map(str::to_string)
        .collect();
    let mut globals: HashMap<String, (Op, Vec<String>)> = HashMap::new();
    for name in names {
        if let Some(def) = model.def_named(&name).filter(|def| higher_order(def))
            && let DefBody::Expr(body) = &def.body
        {
            let op = Op {
                params: def.params.clone(),
                body: body.clone(),
            };
            globals.insert(name, (op, free_names(body)));
        }
    }
    for def in model.defs.values_mut() {
        if higher_order(def) {
            continue;
        }
        match &mut def.body {
            DefBody::Expr(body) => expand(body, &globals, &def.params, builtin_select_seq)?,
            DefBody::Function(binders, body) => {
                let bound: Vec<(String, usize)> = binders
                    .iter()
                    .flat_map(|binder| match &binder.pattern {
                        Pattern::Name(name) => vec![(name.clone(), 0)],
                        Pattern::Tuple(names) => names.iter().map(|n| (n.clone(), 0)).collect(),
                    })
                    .collect();
                expand(body, &globals, &bound, builtin_select_seq)?
            }
            DefBody::Instance(_) => {}
        }
    }
    for (_, assume) in &mut model.assumes {
        expand(assume, &globals, &[], builtin_select_seq)?;
    }
    Ok(())
}
