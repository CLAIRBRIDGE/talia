use super::*;
use crate::check::constructor_name_help;

fn core_constructor(name: &str) -> bool {
    static NAMES: std::sync::OnceLock<BTreeSet<String>> = std::sync::OnceLock::new();
    NAMES
        .get_or_init(|| {
            parser::parse("talia:option", OPTION)
                .expect("the embedded option prelude parses")
                .into_iter()
                .filter_map(|declaration| match declaration.kind {
                    DeclKind::Message(constructors) => Some(constructors),
                    _ => None,
                })
                .flatten()
                .map(|constructor| constructor.name)
                .collect()
        })
        .contains(name)
}

pub(super) fn check_constructor_patterns(
    module: &ModuleData,
    environment: &Environment,
) -> Result<()> {
    let known = |name: &str| {
        name == "True"
            || name == "False"
            || name.contains('.')
            || environment.globals.contains_key(name)
            || core_constructor(name)
    };
    for declaration in crate::check::authored_syntax_declarations(&module.parsed) {
        if let DeclKind::Action(_, body)
        | DeclKind::Update(_, body)
        | DeclKind::Branch(_, body)
        | DeclKind::Init(body)
        | DeclKind::Step(body) = &declaration.kind
        {
            choose_binders(body, &known)?;
        }
        let mut error = None;
        crate::check::visit_syntax_declaration(&declaration, &mut |expression| {
            if error.is_none() {
                error = expression_patterns(expression, &known).err();
            }
        });
        if let DeclKind::Spec {
            body: Some(body), ..
        } = &declaration.kind
        {
            for value in body.bindings.iter().map(|(_, value)| value) {
                crate::check::visit_syntax_expression(value, &mut |expression| {
                    if error.is_none() {
                        error = expression_patterns(expression, &known).err();
                    }
                });
            }
            crate::check::visit_syntax_expression(&body.value, &mut |expression| {
                if error.is_none() {
                    error = expression_patterns(expression, &known).err();
                }
            });
        }
        if let Some(error) = error {
            return Err(error);
        }
    }
    Ok(())
}

fn choose_binders(statements: &[Stmt], known: &impl Fn(&str) -> bool) -> Result<()> {
    for statement in statements {
        match &statement.kind {
            StmtKind::Choose { binder, body } => {
                if let Some((_, Some(pattern), _, span)) = binder {
                    binder_pattern(pattern, "a `choose` binder", span, known)?;
                }
                choose_binders(body, known)?;
            }
            StmtKind::Inline(body) => choose_binders(body, known)?,
            _ => {}
        }
    }
    Ok(())
}

fn expression_patterns(expression: &Expr, known: &impl Fn(&str) -> bool) -> Result<()> {
    let (binders, place) = match &expression.kind {
        ExprKind::Quant {
            universal,
            pattern: Some(pattern),
            binder_span,
            ..
        } => {
            let place = if *universal {
                "an `all` binder"
            } else {
                "an `any` binder"
            };
            return binder_pattern(pattern, place, binder_span, known);
        }
        ExprKind::Case(_, arms) => return case_arms(arms, known),
        ExprKind::Map { binders, .. } => (binders, "a map comprehension"),
        ExprKind::SetMap { binders, .. } => (binders, "a set image"),
        ExprKind::SetFilter { binders, .. } => (binders, "a set filter"),
        ExprKind::ListMap { binders, .. } => (binders, "a list image"),
        ExprKind::ListFilter { binders, .. } => (binders, "a list filter"),
        _ => return Ok(()),
    };
    for binder in binders {
        if let Some(pattern) = &binder.pattern {
            binder_pattern(pattern, place, &binder.span, known)?;
        }
    }
    Ok(())
}

fn case_arms(arms: &[(Pattern, Block)], known: &impl Fn(&str) -> bool) -> Result<()> {
    if let [(pattern, body)] = arms {
        return binder_pattern(pattern, "a case arm", &body.span, known);
    }
    for (pattern, body) in arms {
        let (Pattern::Name(name) | Pattern::Constructor { name, .. }) = pattern else {
            continue;
        };
        if Pattern::names_constructor(name) && !known(name) {
            return Err(body.span.error(format!(
                "unknown case constructor {name}\n{}",
                constructor_name_help(name)
            )));
        }
    }
    Ok(())
}

fn binder_pattern(
    pattern: &Pattern,
    place: &str,
    span: &Span,
    known: &impl Fn(&str) -> bool,
) -> Result<()> {
    match pattern {
        Pattern::Name(name) if Pattern::names_constructor(name) && !known(name) => {
            Err(span.error(format!(
                "unknown constructor {name} in {place}\n{}",
                constructor_name_help(name)
            )))
        }
        Pattern::Name(_) => Ok(()),
        Pattern::Constructor { name, .. } if !known(name) => {
            Err(span.error(format!("unknown constructor {name} in binder pattern")))
        }
        Pattern::Constructor { .. } => Ok(()),
        Pattern::Tuple(elements) => elements
            .iter()
            .try_for_each(|element| binder_pattern(element, place, span, known)),
    }
}
