use super::ast::{Def, DefBody, Expr, Kind};
use super::{Refusal, expand};

type R<T> = Result<T, Refusal>;

pub(super) fn lift(def: &mut Def) -> R<Vec<Def>> {
    let mut lifted = Vec::new();
    let outer = def.name.clone();
    let mut hook = |e: &mut Expr, bound: &[String]| -> R<bool> {
        let Kind::Let(defs, body) = &mut e.kind else {
            return Ok(false);
        };
        while let Some(index) = defs.iter().position(|d| d.recursive) {
            let d = defs.remove(index);
            let mut local: Vec<String> = bound.to_vec();
            local.extend(defs[..index].iter().map(|earlier| earlier.name.clone()));
            let (from, arity) = (d.name.clone(), d.params.len());
            let mut done = one(&outer, d, &local, defs);
            if let Ok((new, captured)) = &done {
                for later in defs[index..].iter_mut() {
                    if let DefBody::Expr(value) = &mut later.body
                        && let Err(refusal) = rewrite(value, &from, &new.name, captured, arity)
                    {
                        done = Err(refusal);
                        break;
                    }
                }
            }
            if let Ok((new, captured)) = &done
                && let Err(refusal) = rewrite(body, &from, &new.name, captured, arity)
            {
                done = Err(refusal);
            }
            match done {
                Ok((new, _)) => lifted.push(new),
                Err(refusal) => {
                    *e = Expr::new(Kind::Unsupported(refusal.message), refusal.place);
                    return Ok(true);
                }
            }
        }
        if defs.is_empty() {
            let inner = std::mem::replace(&mut **body, Expr::new(Kind::Bool(true), e.at.clone()));
            e.replace_value(inner);
        }
        Ok(false)
    };
    let mut bound: Vec<String> = def.params.iter().map(|(name, _)| name.clone()).collect();
    match &mut def.body {
        DefBody::Expr(body) => expand::visit(body, &mut bound, &mut hook)?,
        DefBody::Function(binders, body) => {
            for binder in binders.iter_mut() {
                if let Some(domain) = &mut binder.domain {
                    expand::visit(domain, &mut bound, &mut hook)?;
                }
            }
            for binder in binders.iter() {
                match &binder.pattern {
                    super::ast::Pattern::Name(name) => bound.push(name.clone()),
                    super::ast::Pattern::Tuple(names) => bound.extend(names.iter().cloned()),
                }
            }
            expand::visit(body, &mut bound, &mut hook)?;
        }
        DefBody::Instance(_) => {}
    }
    let mut out = Vec::new();
    for mut new in lifted {
        out.extend(lift(&mut new)?);
        out.push(new);
    }
    Ok(out)
}

fn one(outer: &str, d: Def, local: &[String], others: &[Def]) -> R<(Def, Vec<String>)> {
    let refuse = |what: &str| Err(Refusal::unsupported(d.at.clone(), what));
    let DefBody::Expr(body) = &d.body else {
        return refuse("RECURSIVE inside LET for a function definition");
    };
    if d.params.is_empty() || d.params.iter().any(|(_, arity)| *arity > 0) {
        return refuse(
            "RECURSIVE inside LET for a definition without parameters or with an operator parameter",
        );
    }
    let mut names = Vec::new();
    collect(body, &mut names);
    if names
        .iter()
        .any(|(name, _)| others.iter().any(|o| o.recursive && &o.name == name))
    {
        return refuse("mutual recursion inside LET (census OP7)");
    }
    let params: Vec<&String> = d.params.iter().map(|(name, _)| name).collect();
    let mut captured: Vec<String> = Vec::new();
    for (name, applied) in &names {
        if local.contains(name) && !params.contains(&name) && *name != d.name {
            if *applied {
                return refuse(&format!(
                    "a RECURSIVE LET definition that calls the local operator {name}"
                ));
            }
            if !captured.contains(name) {
                captured.push(name.clone());
            }
        }
    }
    let name = format!("{outer}!{}", d.name);
    let mut new = Def {
        name: name.clone(),
        params: d.params.clone(),
        body: d.body.clone(),
        at: d.at.clone(),
        symbol: false,
        recursive: true,
        local: false,
    };
    #[cfg(test)]
    super::semantic::observe::lifted(&new.at, &captured);
    new.params
        .extend(captured.iter().map(|captured| (captured.clone(), 0)));
    if let DefBody::Expr(value) = &mut new.body {
        rewrite(value, &d.name, &name, &captured, d.params.len())?;
    }
    Ok((new, captured))
}

fn collect(e: &Expr, out: &mut Vec<(String, bool)>) {
    if let Kind::Name(name, args) = &e.kind {
        out.push((name.clone(), !args.is_empty()));
    }
    for child in super::emit::stmt::children(e) {
        crate::stack::maybe_grow(|| collect(child, out));
    }
}

fn rewrite(e: &mut Expr, from: &str, to: &str, captured: &[String], arity: usize) -> R<()> {
    let mut bound = Vec::new();
    expand::visit(e, &mut bound, &mut |node: &mut Expr, _: &[String]| {
        if let Kind::Name(name, args) = &mut node.kind
            && name == from
        {
            if args.len() != arity {
                return Err(Refusal::unsupported(
                    node.at.clone(),
                    &format!("{from}, a RECURSIVE LET definition, named without its arguments"),
                ));
            }
            *name = to.to_string();
            let at = node.at.clone();
            args.extend(
                captured
                    .iter()
                    .map(|c| Expr::new(Kind::Name(c.clone(), Vec::new()), at.clone())),
            );
        }
        Ok(false)
    })
}
