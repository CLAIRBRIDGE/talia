use super::*;
use crate::tla_input::{
    ast::{Def, DefBody, Expr, Instance, Kind, Module, Unit},
    instance,
};

fn omitted_spelling(g: &ScopeGraph, a: &Actual) -> String {
    let d = g.symbol(a.declaration);
    let at = d.original.span.at.clone();
    let declaration = if d.kind == SymbolKind::Variable {
        Unit::Variables(vec![(d.name.clone(), at.clone())])
    } else {
        Unit::Constants(vec![(d.name.clone(), d.arity, at.clone())])
    };
    let witness = Module {
        name: "OmittedWitness".into(),
        extends: Vec::new(),
        at: at.clone(),
        units: vec![
            declaration,
            Unit::Def(Def {
                name: "$Witness".into(),
                params: Vec::new(),
                body: DefBody::Expr(Expr::new(
                    Kind::Name(d.name.clone(), Vec::new()),
                    at.clone(),
                )),
                at: at.clone(),
                symbol: false,
                recursive: false,
                local: false,
            }),
        ],
    };
    let added = instance::instantiate(
        witness,
        &Instance {
            module: "OmittedWitness".into(),
            with: Vec::new(),
            at,
            local: false,
        },
        None,
        crate::tla_input::instance_enabled::Site::Unnamed,
    )
    .unwrap();
    let DefBody::Expr(body) = &added.defs[0].body else {
        panic!("witness body")
    };
    let Kind::Name(name, _) = &body.kind else {
        panic!("witness spelling")
    };
    name.clone()
}

pub(super) fn differences(
    s: &SourceGraph,
    g: &ScopeGraph,
    path: &Path,
    cfg: Option<&Path>,
) -> Vec<String> {
    let candidates: Vec<_> = g
        .checked_instances
        .iter()
        .flat_map(|i| {
            i.actuals
                .iter()
                .filter(|a| a.origin == ActualOrigin::Default)
                .filter_map(move |a| {
                    let resolved = actual_symbol(g, a);
                    if resolved.is_some_and(|id| {
                        g.symbol(id).visibility == Visibility::Local
                            && !matches!(g.symbol(id).kind, SymbolKind::Formal | SymbolKind::Bound)
                    }) || matches!(a.value, ActualValue::Unresolved(_))
                    {
                        Some((i, a, resolved))
                    } else {
                        None
                    }
                })
        })
        .collect();
    if candidates.is_empty() {
        return Vec::new();
    }
    let old = cfg.map(|cfg| crate::tla_input::load::load(path, cfg));
    candidates
        .into_iter()
        .map(|(i, a, resolved)| {
            let name = omitted_spelling(g, a);
            let pass = resolved.map_or_else(
                || {
                    if g.context(a.scope).pending_instances.is_empty()
                        && g.lookup(a.scope, &name).is_none()
                    {
                        "<missing or retained actual>".into()
                    } else {
                        "<retained actual>".into()
                    }
                },
                |id| {
                    let symbol = g.symbol(id);
                    format!(
                        "{}!{} [original {}:{}:{}]",
                        s.module(symbol.owner).name,
                        symbol.name,
                        original_module(s, g, id),
                        symbol.original.span.at.line,
                        symbol.original.span.at.col
                    )
                },
            );
            let today = match &old {
                Some(Ok(model)) => {
                    if let Some(def) = model.defs.get(&name) {
                        format!(
                            "{name} [definition {}:{}:{}]",
                            def.at.file, def.at.line, def.at.col
                        )
                    } else if let Some((_, at)) = model
                        .variables
                        .iter()
                        .find(|(n, _)| n.as_str() == name.as_str())
                    {
                        format!("{name} [variable {}:{}:{}]", at.file, at.line, at.col)
                    } else if let Some((_, _, at)) = model
                        .constants
                        .iter()
                        .find(|(n, _, _)| n.as_str() == name.as_str())
                    {
                        format!("{name} [constant {}:{}:{}]", at.file, at.line, at.col)
                    } else {
                        format!("{name} [unqualified; no final model binding]")
                    }
                }
                Some(Err(refusal)) => format!("{name} [loader refused: {refusal}]"),
                None => format!("{name} [unqualified omitted spelling; no cfg]"),
            };
            format!(
                "{}:{}:{} {} -> {}: pass={pass}; today={today}",
                path.strip_prefix(fixture("")).unwrap().display(),
                i.span.at.line,
                i.span.at.col,
                s.module(g.instances[i.id.0].owner).name,
                s.module(i.target).name
            )
        })
        .collect()
}

#[test]
fn omitted_spelling_observation_and_public_control() {
    let (s, g) = model("PrivateCopy", "Loc");
    let i = site(&s, &g, "LocMid", "LocLib");
    assert_eq!(omitted_spelling(&g, actual(&g, i, "a")), "a");
    let p = fixture("semantic/instances/PrivateCopy/Loc.tla");
    let report = differences(&s, &g, &p, Some(&p.with_extension("cfg")));
    assert_eq!(report.len(), 1);
    assert!(
        report[0].contains("pass=LocMid!a [original LocMid:3:1]"),
        "{}",
        report[0]
    );
    assert!(report[0].contains("today=a ["));
    let (s, g) = produce(&fixture("Round3LocPublic.tla"));
    assert!(differences(&s, &g, &fixture("Round3LocPublic.tla"), None).is_empty());
}
