use super::*;

pub(super) fn check_alone(
    plan: &InstancePlan,
    declarations: Vec<Decl>,
    mut globals: BTreeMap<String, Symbol>,
    types: &BTreeMap<String, TypeSyntax>,
    names: &NameTable,
) -> Result<()> {
    let has = |wanted: fn(&DeclKind) -> bool| declarations.iter().any(|d| wanted(&d.kind));
    let init = has(|kind| matches!(kind, DeclKind::Init(_)));
    let step = has(|kind| matches!(kind, DeclKind::Step(_)));
    if !init || !step {
        return Ok(());
    }
    let mut names = names.clone();
    let scope = plan.template_scope();
    for (name, symbol) in &plan.symbols {
        if !plan.reference.shared.contains(&symbol.generated) {
            if scope.contains_key(name) {
                globals.insert(name.clone(), symbol.clone());
            }
            if *name != symbol.generated {
                names.remove_name(name);
            }
        }
    }
    let environment = Environment {
        globals: globals.into(),
        namespaces: BTreeMap::new(),
        instances: BTreeMap::new(),
        hidden: None,
        star_built_ins: BTreeMap::new(),
    };
    let alone = declarations
        .into_iter()
        .filter(read_alone)
        .map(|mut declaration| {
            declaration.expectations.clear();
            rewrite_declaration_configured(
                declaration,
                &environment,
                &BTreeMap::new(),
                types,
                None,
                &IndexLift::default(),
            )
        })
        .collect::<Result<Vec<_>>>()?;
    let checked = crate::check::check_with_names(alone, names)?;
    crate::backend::resolve::resolve(&checked)
        .and_then(|model| crate::backend::validate::source(&model))
        .map_err(|mut error| {
            error.message = checked.names.translate_text(&error.message);
            error
        })
}

fn read_alone(declaration: &Decl) -> bool {
    match &declaration.kind {
        DeclKind::Param(Some(annotation)) => {
            annotation.name != "Type" || !annotation.args.is_empty()
        }
        DeclKind::Spec { .. } | DeclKind::Scenario { .. } => false,
        _ => true,
    }
}
