use super::annot::{Annotation, Target};
use super::ast::{Def, DefBody, Expr, Kind};
use super::infer::{DefTy, IResult, Infer};
use super::types::Ty;

pub(super) fn check(inferred: &Infer<'_>) -> IResult<()> {
    for (name, measure) in &inferred.model.measures {
        if inferred.defs.contains_key(name) {
            continue;
        }
        if let Some(def) = inferred.model.defs.get(name) {
            check_measure(inferred, def, measure)?;
        }
    }
    Ok(())
}

fn check_measure(inferred: &Infer<'_>, def: &Def, measure: &Expr) -> IResult<()> {
    let model = inferred.model;
    let mut value = measure.clone();
    let mut operator_call = false;
    super::expand::visit(&mut value, &mut Vec::new(), &mut |e, bound| {
        while let Kind::If(c, a, b) = &e.kind {
            let Kind::Bool(take_then) = c.kind else { break };
            let branch = if take_then { a } else { b };
            e.replace_value((**branch).clone());
        }
        if let Kind::Name(name, args) = &e.kind {
            operator_call |= !args.is_empty()
                && !bound.contains(name)
                && def.params.iter().any(|(p, arity)| p == name && *arity > 0);
        }
        Ok(false)
    })?;
    if operator_call {
        return Ok(());
    }
    value.at = measure.at.clone();

    let mut isolated = global_types(inferred)?;
    let params = def
        .params
        .iter()
        .map(|(name, _)| {
            let ty = isolated.u.fresh();
            isolated.locals.push((name.clone(), ty.clone(), 0));
            ty
        })
        .collect();
    let result = isolated.u.fresh();
    isolated.defs.insert(
        def.name.clone(),
        DefTy {
            params,
            result,
            level: 0,
        },
    );
    let typed = (|| {
        let (ty, _) = isolated.expr(&value)?;
        isolated.unify(&Ty::Int, &ty, &measure.at)?;
        isolated.solve()
    })();
    typed.map_err(|why| {
        super::annot::error(
            &measure.at,
            format!(
                "the decreases measure of {} must be an integer: {why}",
                def.name
            ),
        )
    })?;
    super::measure_static::check(model, def, &value)?;
    if !calls_itself(def)? {
        return Err(super::annot::error(
            &measure.at,
            format!(
                "a decreases measure on the non-recursive operator {}",
                def.name
            ),
        ));
    }
    Ok(())
}

fn global_types<'m>(inferred: &Infer<'m>) -> IResult<Infer<'m>> {
    let mut isolated = Infer::new(inferred.model)?;
    isolated.u = inferred.u.clone();
    isolated.vars = inferred.vars.clone();
    isolated.consts = inferred.consts.clone();
    isolated.enums = inferred.enums.clone();
    isolated.sums = inferred.sums.clone();
    isolated.nones = inferred.nones.clone();
    isolated.lone = inferred.lone.clone();
    for (name, ty) in &inferred.defs {
        let declared = inferred.model.declared.iter().any(|item| {
            matches!(&item.target, Target::Operator(target) if target == name)
                && matches!(
                    item.annotation,
                    Annotation::Type(_) | Annotation::Signature(_)
                )
        });
        if ty.params.is_empty() || declared {
            isolated.defs.insert(name.clone(), ty.clone());
        }
    }
    Ok(isolated)
}

fn calls_itself(def: &Def) -> IResult<bool> {
    let DefBody::Expr(body) = &def.body else {
        return Ok(false);
    };
    let mut copy = body.clone();
    let mut found = false;
    super::expand::visit(&mut copy, &mut Vec::new(), &mut |e, bound| {
        if let Kind::Name(name, args) = &e.kind {
            found |= name == &def.name && !args.is_empty() && !bound.contains(name);
        }
        Ok(false)
    })?;
    Ok(found)
}
