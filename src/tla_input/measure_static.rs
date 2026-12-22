use super::Refusal;
use super::annot::{Annotation, Target};
use super::ast::{Def, DefBody, Expr, Kind};
use super::load::Model;
use super::scope::Global;
use std::collections::BTreeSet;

fn pure_builtin(name: &str) -> bool {
    matches!(
        name,
        "Len" | "Cardinality" | "Head" | "Tail" | "Append" | "SubSeq"
    )
}

fn dependencies(
    model: &Model,
    root: &Def,
    e: &Expr,
    annotation_scope: bool,
    reads: &mut BTreeSet<usize>,
    fuel: &mut usize,
) -> Option<()> {
    *fuel = fuel.checked_sub(1)?;
    match &e.kind {
        Kind::Num(_) | Kind::Bool(_) | Kind::Str(_) => Some(()),
        Kind::Name(name, args) => {
            if annotation_scope && let Some(index) = root.params.iter().position(|(p, _)| p == name)
            {
                if !args.is_empty() || root.params[index].1 != 0 {
                    return None;
                }
                reads.insert(index);
                return Some(());
            }
            match model.global(name, &e.at).ok()? {
                Global::Const(..) if args.is_empty() => Some(()),
                Global::Def(def) if args.is_empty() && def.params.is_empty() => {
                    let DefBody::Expr(body) = &def.body else {
                        return None;
                    };
                    dependencies(model, root, body, false, reads, fuel)
                }
                Global::Builtin(builtin) if pure_builtin(builtin) => {
                    for arg in args {
                        dependencies(model, root, arg, annotation_scope, reads, fuel)?;
                    }
                    Some(())
                }
                _ => None,
            }
        }
        Kind::Unary(op, _) if matches!(op.as_str(), "-" | "~") => {
            children_dependencies(model, root, e, annotation_scope, reads, fuel)
        }
        Kind::Binary(op, _, _)
            if matches!(
                op.as_str(),
                "+" | "-"
                    | "*"
                    | "\\div"
                    | "%"
                    | "^"
                    | "="
                    | "#"
                    | "<"
                    | ">"
                    | "<="
                    | ">="
                    | "=>"
                    | "<=>"
                    | "\\in"
                    | "\\notin"
            ) =>
        {
            children_dependencies(model, root, e, annotation_scope, reads, fuel)
        }
        Kind::If(..)
        | Kind::Junction(..)
        | Kind::Tuple(_)
        | Kind::SetEnum(_)
        | Kind::Record(_)
        | Kind::Field(..) => children_dependencies(model, root, e, annotation_scope, reads, fuel),
        _ => None,
    }
}

fn children_dependencies(
    model: &Model,
    root: &Def,
    e: &Expr,
    scope: bool,
    reads: &mut BTreeSet<usize>,
    fuel: &mut usize,
) -> Option<()> {
    for child in super::emit::stmt::children(e) {
        dependencies(model, root, child, scope, reads, fuel)?;
    }
    Some(())
}

struct Calls {
    found: bool,
    unchanged: bool,
    complete: bool,
}

fn calls(model: &Model, root: &Def, reads: &BTreeSet<usize>) -> Calls {
    let identity = (0..root.params.len()).map(Some).collect::<Vec<_>>();
    let mut pending = vec![(root, identity)];
    let mut seen = BTreeSet::new();
    let mut result = Calls {
        found: false,
        unchanged: true,
        complete: true,
    };
    let mut fuel = 4096usize;
    while let Some((def, bindings)) = pending.pop() {
        if !seen.insert((def.name.clone(), bindings.clone())) {
            continue;
        }
        let DefBody::Expr(body) = &def.body else {
            result.complete = false;
            continue;
        };
        let mut copy = body.clone();
        let walked = super::expand::visit(&mut copy, &mut Vec::new(), &mut |e, bound| {
            let Some(left) = fuel.checked_sub(1) else {
                result.complete = false;
                return Ok(true);
            };
            fuel = left;
            match &e.kind {
                Kind::Name(name, args) => {
                    let parameter = def.params.iter().position(|(p, _)| p == name);
                    if bound.contains(name) || parameter.is_some() {
                        if !args.is_empty() {
                            result.complete = false;
                        }
                        return Ok(false);
                    }
                    match model.global(name, &e.at) {
                        Ok(Global::Def(callee)) => {
                            if callee.params.len() != args.len()
                                || callee.params.iter().any(|(_, arity)| *arity != 0)
                            {
                                result.found |= callee.name == root.name;
                                result.complete = false;
                                return Ok(false);
                            }
                            let next: Vec<Option<usize>> = args
                                .iter()
                                .map(|arg| {
                                    let Kind::Name(p, inner) = &arg.kind else {
                                        return None;
                                    };
                                    if !inner.is_empty() || bound.contains(p) {
                                        return None;
                                    }
                                    let index =
                                        def.params.iter().position(|(param, _)| param == p)?;
                                    bindings[index]
                                })
                                .collect();
                            if callee.name == root.name {
                                result.found = true;
                                result.unchanged &= reads.iter().all(|i| next[*i] == Some(*i));
                            } else {
                                pending.push((callee, next));
                            }
                        }
                        Ok(Global::Const(..) | Global::Var(_)) if args.is_empty() => {}
                        Ok(Global::Builtin(builtin)) if pure_builtin(builtin) => {}
                        _ => result.complete = false,
                    }
                }
                Kind::Let(..)
                | Kind::Lambda(..)
                | Kind::Apply(..)
                | Kind::Through(..)
                | Kind::Unsupported(_)
                | Kind::OpArg(_) => {
                    result.complete = false;
                    return Ok(true);
                }
                _ => {}
            }
            Ok(false)
        });
        if walked.is_err() {
            result.complete = false;
        }
        if fuel == 0 {
            result.complete = false;
            break;
        }
    }
    result
}

pub(super) fn check(model: &Model, def: &Def, measure: &Expr) -> Result<(), Refusal> {
    let mut reads = BTreeSet::new();
    if dependencies(model, def, measure, true, &mut reads, &mut 512).is_none() {
        return Ok(());
    }
    let calls = calls(model, def, &reads);
    if !calls.found {
        return Ok(());
    }
    let text = model
        .declared
        .iter()
        .find_map(|item| match (&item.target, &item.annotation) {
            (Target::Operator(name), Annotation::Decreases(text, _)) if name == &def.name => {
                Some(text.trim())
            }
            _ => None,
        })
        .ok_or_else(|| {
            super::annot::error(
                &measure.at,
                format!(
                    "the decreases measure of {} has no declaration metadata",
                    def.name
                ),
            )
        })?;
    let reason = if reads.is_empty() {
        format!(
            "the measure {text} of {} reads no parameter of {}, so it has the same value at each self-call",
            def.name, def.name,
        )
    } else if calls.complete && calls.unchanged {
        let params = reads
            .iter()
            .map(|i| def.params[*i].0.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "the measure {text} of {} reads only {params}, and each self-call passes {params} on unchanged",
            def.name,
        )
    } else {
        return Ok(());
    };
    Err(super::annot::error(&measure.at, reason))
}

#[cfg(test)]
mod tests {
    #[test]
    fn missing_measure_declaration_is_an_error() {
        let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/tla-input/MeasureUnchangedComment.tla");
        let mut model = super::super::load::load(&fixture, &fixture.with_extension("cfg")).unwrap();
        model.declared.clear();
        let def = model.def_named("F").unwrap();
        let measure = &model.measures["F"];
        let error = super::check(&model, def, measure).unwrap_err().to_string();
        assert!(
            error.contains("the decreases measure of F has no declaration metadata"),
            "{error}"
        );
        assert!(
            error.contains("MeasureUnchangedComment.tla:6:22"),
            "{error}"
        );
    }
}
