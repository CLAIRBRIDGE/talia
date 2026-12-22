use super::*;

pub(crate) fn fairness_warnings(model: &Checked) -> Vec<Warning> {
    let indices: BTreeMap<_, _> = model
        .declarations
        .iter()
        .enumerate()
        .map(|(index, declaration)| (declaration.name.as_str(), index))
        .collect();
    let mut warnings = Vec::new();
    let mut seen = BTreeSet::new();
    for spec in &model.declarations {
        let DeclKind::Spec {
            alias,
            body,
            fairness: clauses,
            ..
        } = &spec.kind
        else {
            continue;
        };
        let Ok(fairness) = crate::check::validate_spec(body.as_ref(), alias.as_deref(), clauses)
        else {
            continue;
        };
        for fairness in fairness {
            let Some(target) = fairness_target_name(fairness.target) else {
                continue;
            };
            let mut covered = BTreeSet::new();
            collect_env(target, model, &indices, &mut BTreeSet::new(), &mut covered);
            for environment in covered {
                let key = (spec.name.clone(), target.to_string(), environment.clone());
                if !seen.insert(key) {
                    continue;
                }
                let kind = indices
                    .get(environment.as_str())
                    .and_then(|index| model.declarations.get(*index))
                    .map(|declaration| {
                        if matches!(declaration.kind, DeclKind::Branch(..)) {
                            "branch"
                        } else {
                            "action"
                        }
                    })
                    .unwrap_or("action");
                let message = if target == environment {
                    format!(
                        "spec {} fairness directly covers env {kind} {}",
                        spec.name, environment
                    )
                } else {
                    format!(
                        "spec {} fairness covers env {kind} {} through action {}",
                        spec.name, environment, target
                    )
                };
                warnings.push(Warning {
                    kind: WarningKind::Fairness,
                    message,
                    source: fairness.span.clone(),
                    value: None,
                    places: Vec::new(),
                    trace: None,
                });
            }
        }
    }
    warnings.extend(crate::check::warnings(model).into_iter().map(|warning| {
        Warning {
            kind: match warning.kind {
                crate::check::CheckWarningKind::LargePermutations => WarningKind::LargePermutations,
                crate::check::CheckWarningKind::LargeDependentProduct => {
                    WarningKind::LargeDependentProduct
                }
                crate::check::CheckWarningKind::EnabledNotStep => WarningKind::EnabledNotStep,
                crate::check::CheckWarningKind::EvaluationOrder => WarningKind::EvaluationOrder,
                crate::check::CheckWarningKind::NonCanonicalMembership => {
                    WarningKind::NonCanonicalMembership
                }
                crate::check::CheckWarningKind::NonCanonicalPrecedence => {
                    WarningKind::NonCanonicalPrecedence
                }
                crate::check::CheckWarningKind::NonCanonicalPrime => WarningKind::NonCanonicalPrime,
                crate::check::CheckWarningKind::NotCellStep => WarningKind::NotCellStep,
                crate::check::CheckWarningKind::NotCheckedYet => WarningKind::NotCheckedYet,
                crate::check::CheckWarningKind::RefinementConstraint => {
                    WarningKind::RefinementConstraint
                }
                crate::check::CheckWarningKind::UnreachedStage => WarningKind::UnreachedStage,
                crate::check::CheckWarningKind::UnusedScenario => WarningKind::UnusedScenario,
                crate::check::CheckWarningKind::ViewHidesState => WarningKind::ViewHidesState,
            },
            places: model
                .names
                .warning_places
                .get(&(warning.span.clone(), warning.message.clone()))
                .cloned()
                .unwrap_or_default(),
            message: if warning.help.is_empty() {
                warning.message
            } else {
                format!("{}\nhelp: {}", warning.message, warning.help)
            },
            source: warning.span,
            value: None,
            trace: None,
        }
    }));
    warnings
}

fn fairness_target_name(expression: &crate::ast::Expr) -> Option<&str> {
    match &expression.kind {
        ExprKind::Name(name) => Some(name),
        ExprKind::Call(callee, _) => expression_name(callee),
        _ => None,
    }
}

fn expression_name(expression: &crate::ast::Expr) -> Option<&str> {
    match &expression.kind {
        ExprKind::Name(name) => Some(name),
        _ => None,
    }
}

fn collect_env(
    name: &str,
    model: &Checked,
    indices: &BTreeMap<&str, usize>,
    visiting: &mut BTreeSet<String>,
    output: &mut BTreeSet<String>,
) {
    if !visiting.insert(name.into()) {
        return;
    }
    let Some(index) = indices.get(name).copied() else {
        return;
    };
    let declaration = &model.declarations[index];
    if declaration.env {
        output.insert(declaration.name.clone());
    }
    let body = match &declaration.kind {
        DeclKind::Action(_, body) | DeclKind::Branch(_, body) => body,
        _ => return,
    };
    let mut invoked = Vec::new();
    invoked_actions(body, &mut invoked);
    for invoked in invoked {
        collect_env(invoked, model, indices, visiting, output);
    }
}

fn invoked_actions<'a>(statements: &'a [Stmt], output: &mut Vec<&'a str>) {
    for statement in statements {
        match &statement.kind {
            StmtKind::Invoke(expression) => match &expression.kind {
                ExprKind::Name(name) => output.push(name),
                ExprKind::Call(callee, _) => {
                    if let ExprKind::Name(name) = &callee.kind {
                        output.push(name);
                    }
                }
                _ => {}
            },
            StmtKind::Choose { body, .. } | StmtKind::Inline(body) => invoked_actions(body, output),
            _ => {}
        }
    }
}

pub(crate) fn unforced_warnings(build: &crate::artifact::Build) -> Vec<Warning> {
    use crate::artifact::Unforced;
    let mut seen = std::collections::BTreeSet::new();
    build
        .unforced
        .iter()
        .filter(|(_, source)| seen.insert((source.file.clone(), source.start, source.end)))
        .map(|(unforced, source)| {
            let (kind, message) = match unforced {
                Unforced::LazyValue => (
                    WarningKind::LazyValue,
                    "TLC does not evaluate an entry of this map or filter that nothing reads; \
                     native and Z3 evaluate every entry, so a failing entry is an error there\n\
                     help: --strict-tla makes TLC evaluate every entry where the value is made",
                ),
                Unforced::UnreadArgument => (
                    WarningKind::UnreadArgument,
                    "TLC does not evaluate this argument where the body does not read it; \
                     native and Z3 evaluate every argument at the call, so a failing argument \
                     is an error there\n\
                     help: --strict-tla makes TLC evaluate the argument at the call",
                ),
            };
            Warning {
                kind,
                message: message.into(),
                source: source.clone(),
                value: None,
                places: Vec::new(),
                trace: None,
            }
        })
        .collect()
}
