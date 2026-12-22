use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckWarning {
    pub kind: CheckWarningKind,
    pub message: String,
    pub help: String,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckWarningKind {
    EnabledNotStep,
    EvaluationOrder,
    LargePermutations,
    LargeDependentProduct,
    NonCanonicalMembership,
    NonCanonicalPrecedence,
    NonCanonicalPrime,
    NotCellStep,
    NotCheckedYet,
    RefinementConstraint,
    UnreachedStage,
    UnusedScenario,
    ViewHidesState,
}

pub(crate) fn authored_syntax_declarations(module: &crate::parser::Module) -> Vec<Decl> {
    let mut declarations = module.declarations.clone();
    let mut expressions = Vec::new();
    for instance in &module.instances {
        if let Some((_, domain)) = &instance.index {
            expressions.push(domain);
        }
        expressions.extend(instance.arguments.iter().map(|(_, value)| value));
        expressions.extend(instance.mappings.iter().map(|(_, value)| value));
    }
    declarations.extend(
        expressions
            .into_iter()
            .enumerate()
            .map(|(index, value)| Decl {
                name: format!("__talia_authored_expression_{index}"),
                name_span: value.span.clone(),
                type_parameters: Vec::new(),
                kind: DeclKind::Property(
                    "invariant".into(),
                    Block {
                        bindings: Vec::new(),
                        value: value.clone(),
                        span: value.span.clone(),
                    },
                ),
                span: value.span.clone(),
                public: false,
                expectations: Vec::new(),
                allowances: Vec::new(),
                env: false,
                synthetic_eval: false,
                process: None,
            }),
    );
    declarations
}

pub(crate) fn authored_precedence_rewrites(
    module: &crate::parser::Module,
) -> Result<Vec<PrecedenceRewrite>> {
    precedence::rewrites(&authored_syntax_declarations(module))
}

#[doc(hidden)]
pub fn canonicalize_property_prime_syntax(declarations: &mut [Decl]) -> Result<()> {
    canonicalize_property_primes(declarations).map(|_| ())
}

#[doc(hidden)]
pub fn canonicalize_warning_syntax(declarations: &mut [Decl]) -> Result<()> {
    canonicalize_property_primes(declarations)?;
    canonicalize_negated_memberships(declarations);
    Ok(())
}

#[cfg(feature = "native")]
pub(crate) fn precedence_rewrites(
    declarations: &[Decl],
) -> Result<Vec<precedence::PrecedenceRewrite>> {
    precedence::rewrites(declarations)
}

pub fn warnings(model: &Checked) -> Vec<CheckWarning> {
    let specs = model
        .declarations
        .iter()
        .filter(|declaration| matches!(declaration.kind, DeclKind::Spec { .. }))
        .collect::<Vec<_>>();
    let spec_names = specs
        .iter()
        .map(|d| d.name.as_str())
        .collect::<BTreeSet<_>>();
    let mut all_scenarios = false;
    let mut selected_scenarios = BTreeSet::new();
    for declaration in &specs {
        if let DeclKind::Spec { runs, .. } = &declaration.kind {
            all_scenarios |= runs.is_empty();
            selected_scenarios.extend(
                runs.iter()
                    .flat_map(|r| r.scenarios.iter().map(|s| s.name.as_str())),
            );
        }
    }
    let mut warnings = model
        .declarations
        .iter()
        .filter_map(|scenario| {
            let DeclKind::Scenario { spec, .. } = &scenario.kind else {
                return None;
            };
            let covered = spec.as_ref().map_or_else(
                || all_scenarios || selected_scenarios.contains(scenario.name.as_str()),
                |owner| spec_names.contains(owner.as_str()),
            );
            let scenario_name = model.names.display(&scenario.name);
            (!covered).then(|| CheckWarning {
                kind: CheckWarningKind::UnusedScenario,
                message: format!("no spec runs scenario {scenario_name}"),
                help: format!(
                    "add `run {}` to a spec, or remove its run clause to run every scenario",
                    scenario_name
                ),
                span: scenario.span.clone(),
            })
        })
        .collect::<Vec<_>>();
    warnings.extend(model.prime_rewrites.iter().map(|rewrite| CheckWarning {
        kind: CheckWarningKind::NonCanonicalPrime,
        message: rewrite.message.clone(),
        help: format!("write out the next-state reads as {}", rewrite.canonical),
        span: rewrite.span.clone(),
    }));
    warnings.extend(
        model
            .precedence_rewrites
            .iter()
            .map(|rewrite| CheckWarning {
                kind: CheckWarningKind::NonCanonicalPrecedence,
                message: rewrite.message.clone(),
                help: String::new(),
                span: rewrite.span.clone(),
            }),
    );
    warnings.extend(
        membership::negated_membership_rewrites(&model.authored_declarations)
            .into_iter()
            .map(|rewrite| {
                let canonical = model.names.translate_text(&rewrite.canonical);
                CheckWarning {
                    kind: CheckWarningKind::NonCanonicalMembership,
                    message: format!("write {canonical}"),
                    help: String::new(),
                    span: rewrite.span,
                }
            }),
    );
    let indices = model
        .authored_declarations
        .iter()
        .enumerate()
        .map(|(index, declaration)| (declaration.name.as_str(), index))
        .collect::<BTreeMap<_, _>>();
    fn reachable(
        statements: &[Stmt],
        declarations: &[Decl],
        indices: &BTreeMap<&str, usize>,
        output: &mut BTreeSet<String>,
    ) {
        for statement in statements {
            match &statement.kind {
                StmtKind::Invoke(expression) => {
                    let name = match &expression.kind {
                        ExprKind::Name(name) => Some(name.clone()),
                        ExprKind::Call(callee, _) => call_name(callee),
                        _ => None,
                    };
                    if let Some(name) = name
                        && output.insert(name.clone())
                        && let Some(index) = indices.get(name.as_str())
                        && let DeclKind::Action(_, body) | DeclKind::Branch(_, body) =
                            &declarations[*index].kind
                    {
                        reachable(body, declarations, indices, output);
                    }
                }
                StmtKind::Inline(body) | StmtKind::Choose { body, .. } => {
                    reachable(body, declarations, indices, output)
                }
                _ => {}
            }
        }
    }
    let mut from_step = BTreeSet::from(["step".to_string()]);
    if let Some(step) =
        model
            .authored_declarations
            .iter()
            .find_map(|declaration| match &declaration.kind {
                DeclKind::Step(body) => Some(body.as_slice()),
                _ => None,
            })
    {
        reachable(step, &model.authored_declarations, &indices, &mut from_step);
    }
    let mut seen = BTreeSet::new();
    for (_, name, span) in &model.enabled_uses {
        if !from_step.contains(name) && seen.insert(name) {
            let display = model.names.display(name);
            warnings.push(CheckWarning {
                kind: CheckWarningKind::EnabledNotStep,
                message: format!(
                    "{display} is used in enabled but never runs as a step; its writes are not checked"
                ),
                help: format!("add {display} to step, or remove the enabled check"),
                span: span.clone(),
            });
        }
    }
    warnings.extend(unreached_stages(model));
    warnings.extend(view_warnings::hidden_state_reads(model));
    warnings.extend(cost_warnings::permutations(model));
    warnings.extend(model.names.cost_warnings.iter().cloned());
    warnings.extend(evaluation_order::evaluation_order(model));
    warnings
}

fn unreached_stages(model: &Checked) -> Vec<CheckWarning> {
    model
        .authored_declarations
        .iter()
        .filter_map(|declaration| declaration.process.as_deref())
        .flat_map(|process| {
            process.unreached.iter().map(|stage| CheckWarning {
                kind: CheckWarningKind::UnreachedStage,
                message: format!(
                    "no action reaches stage {} of process {}",
                    stage.name, process.process
                ),
                help: format!(
                    "give a member of {} the target {}, or start the process at {}",
                    process.process, stage.name, stage.name
                ),
                span: stage.span.clone(),
            })
        })
        .collect()
}
