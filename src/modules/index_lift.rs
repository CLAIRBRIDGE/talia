use super::*;

#[derive(Default)]
pub(super) struct IndexLift {
    pub(super) reads: BTreeSet<String>,
    pub(super) calls: BTreeSet<String>,
    pub(super) functions: BTreeMap<String, usize>,
    pub(super) relations: BTreeSet<String>,
    pub(super) enabled: EnabledGuards,
}

pub(super) fn mapped_relations(plan: &InstancePlan) -> BTreeSet<String> {
    if plan.parsed.index.is_some() {
        return BTreeSet::new();
    }
    plan.reference
        .actions
        .difference(&plan.reference.updates)
        .cloned()
        .collect()
}

pub(super) fn lifted_names(plan: &InstancePlan, template_declarations: &[Decl]) -> IndexLift {
    let mut lift = IndexLift::default();
    if plan.parsed.index.is_none() {
        return lift;
    }
    lift.reads = plan.reference.states.clone();
    lift.calls = plan.reference.actions.clone();
    for declaration in template_declarations {
        let Some(symbol) = plan.symbols.get(&declaration.name) else {
            continue;
        };
        if plan.reference.shared.contains(&symbol.generated) {
            continue;
        }
        let generated = symbol.generated.clone();
        match &declaration.kind {
            DeclKind::Derived(_) => {
                lift.reads.insert(generated);
            }
            DeclKind::Fn(function) => {
                lift.functions
                    .insert(generated.clone(), function.parameters.len());
                lift.calls.insert(generated);
            }
            DeclKind::Property(..) if !stays_property(&declaration.name) => {
                lift.calls.insert(generated);
            }
            _ => {}
        }
    }
    lift
}

pub(super) fn function_property(
    names: &mut NameTable,
    declaration: &Decl,
    generated: &str,
    mapped: bool,
    indexed: bool,
    step: bool,
) {
    let DeclKind::Property(kind, _) = &declaration.kind else {
        return;
    };
    if indexed && declaration.name.ends_with(INDEXED_JOB_SUFFIX) {
        return;
    }
    if mapped {
        names.mapped_properties.insert(generated.to_string());
    } else if declaration.name.contains("__talia_refinement_") {
        return;
    } else {
        names.indexed_properties.insert(generated.to_string());
    }
    if kind == "invariant" && step {
        names.insert_action_predicate(generated.to_string());
    }
    if kind == "reach" {
        names.reach_functions.insert(generated.to_string());
    }
    if indexed && kind == "temporal" {
        names
            .indexed_temporal_functions
            .insert(generated.to_string());
    }
}

pub(super) const INDEXED_JOB_SUFFIX: &str = "__talia_indexed";

fn stays_property(name: &str) -> bool {
    name.contains("__talia_refinement_") || name.ends_with(INDEXED_JOB_SUFFIX)
}

pub(super) fn nested_refinement_property(plan: &InstancePlan, declaration: &Decl) -> bool {
    plan.parsed.index.is_some()
        && plan.template_names.is_some()
        && matches!(declaration.kind, DeclKind::Property(..))
        && stays_property(&declaration.name)
}

pub(super) fn lift_declaration(declaration: &mut Decl, index: &str, domain: &Expr, nested: bool) {
    quantify_assumption(declaration, index, domain);
    let name = declaration.name.clone();
    match &mut declaration.kind {
        DeclKind::Derived(value) => {
            let span = value.span.clone();
            *value = Expr {
                kind: ExprKind::Map {
                    binders: vec![Binder {
                        name: index.to_string(),
                        span: span.clone(),
                        pattern: None,
                        domain: domain.clone(),
                    }],
                    value: Box::new(Block {
                        bindings: Vec::new(),
                        value: value.clone(),
                        span: span.clone(),
                    }),
                },
                span: span.generated(format_args!("indexed-derived:{name}")),
            };
        }
        DeclKind::Property(_, body) if nested => {
            let span = declaration.span.generated("indexed-frame");
            *body = Block {
                bindings: vec![],
                value: Expr {
                    kind: ExprKind::Quant {
                        universal: true,
                        binder: index.to_string(),
                        binder_span: span.generated("binder"),
                        pattern: None,
                        domain: Box::new(domain.clone()),
                        value: Box::new(body.clone()),
                        temporal: false,
                    },
                    span: span.generated("each"),
                },
                span,
            };
        }
        _ => {}
    }
}
