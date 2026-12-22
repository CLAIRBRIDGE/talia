use super::*;

pub(super) fn assumption_dependencies(
    java: &str,
    jar: &Path,
    model: &Checked,
    job: &Job,
    timeout: Duration,
    memory: JvmBudget,
    options: crate::backend::CompileOptions,
    variants: &mut BTreeMap<(String, Span, bool, bool), Build>,
    execution: TlcExecutionOptions,
) -> Result<AssumptionResult, String> {
    let assumptions = fairness_assumptions(model, &job.spec);
    let mut dependencies = Vec::new();
    for dependency in assumptions {
        let key = (
            job.spec.clone(),
            dependency.source.clone(),
            options.fold_constant_eventually,
            options.simplify_temporal_negation,
        );
        if !variants.contains_key(&key) {
            let declarations =
                without_fairness(&model.authored_declarations, &job.spec, &dependency.source);
            let variant = crate::check::check_with_names(declarations, model.names.clone())
                .map_err(|error| error.to_string())?;
            let compilation = crate::backend::compile_with_options(&variant, "Model", options)
                .map_err(|error| error.to_string())?;
            variants.insert(key.clone(), compilation.artifacts);
        }
        let compilation = &variants[&key];
        let variant_job = compilation
            .jobs
            .iter()
            .find(|candidate| {
                candidate.property == job.property
                    && candidate.scenario == job.scenario
                    && candidate.spec == job.spec
            })
            .ok_or_else(|| "generated fairness variant is missing its temporal job".to_string())?;
        let temporary = TempDir::new()?;
        let result = run_tlc_job(
            java,
            jar,
            compilation,
            variant_job,
            &temporary.0,
            timeout,
            memory,
            execution,
        )?;
        if result.interrupted || result.timed_out {
            return Ok(AssumptionResult {
                dependencies,
                interrupted: result.interrupted,
                timed_out: result.timed_out,
            });
        }
        let (actual, _) = classify(
            result.returncode,
            result.timed_out,
            &result.output,
            variant_job,
        );
        if actual == Actual::Counterexample {
            dependencies.push(dependency);
        }
    }
    Ok(AssumptionResult {
        dependencies,
        interrupted: false,
        timed_out: false,
    })
}

pub(super) struct AssumptionResult {
    pub(super) dependencies: Vec<FairnessDependency>,
    pub(super) interrupted: bool,
    pub(super) timed_out: bool,
}

pub(crate) fn fairness_assumptions(model: &Checked, spec_name: &str) -> Vec<FairnessDependency> {
    let Some(spec) = model
        .declarations
        .iter()
        .find(|declaration| declaration.name == spec_name)
    else {
        return vec![];
    };
    let DeclKind::Spec {
        alias,
        body,
        fairness,
        ..
    } = &spec.kind
    else {
        return vec![];
    };
    crate::check::validate_spec(body.as_ref(), alias.as_deref(), fairness)
        .map(|fairness| {
            fairness
                .into_iter()
                .map(|fairness| FairnessDependency {
                    meaning: fairness_meaning(model, fairness.target),
                    text: format!(
                        "{}fair {}",
                        if fairness.kind == crate::check::FairnessKind::Strong {
                            "strong "
                        } else {
                            ""
                        },
                        model
                            .names
                            .translate_text(&expression_text(fairness.target))
                    ),
                    source: fairness.span.clone(),
                })
                .collect()
        })
        .unwrap_or_default()
}

pub(crate) fn stuttering_without_fairness(
    model: &Checked,
    spec_name: &str,
    trace: &Trace,
) -> Option<Diagnosis> {
    if !matches!(trace.end, Some(TraceEnd::Stuttering { .. }))
        || !fairness_assumptions(model, spec_name).is_empty()
    {
        return None;
    }
    Some(Diagnosis {
        kind: format!("no_fairness_stuttering:{spec_name}"),
        actions: Vec::new(),
        loop_actions: Vec::new(),
    })
}

pub(crate) fn stuttering_is_allowed(model: &Checked, spec_name: &str, trace: &Trace) -> bool {
    matches!(trace.end, Some(TraceEnd::Stuttering { .. }))
        && model.declarations.iter().any(|declaration| {
            declaration.name == spec_name
                && declaration
                    .allowances
                    .iter()
                    .any(|allowance| allowance.value == "Stuttering")
        })
}

fn expression_text(expression: &Expr) -> String {
    match &expression.kind {
        ExprKind::Name(name) | ExprKind::Int(name) => name.clone(),
        ExprKind::Bool(value) => if *value { "True" } else { "False" }.into(),
        ExprKind::String(value) => format!("\"{}\"", value.replace('"', "\\\"")),
        ExprKind::Unary(operator, value) => format!("{operator}{}", expression_text(value)),
        ExprKind::Call(callee, arguments) => format!(
            "{}({})",
            expression_text(callee),
            arguments
                .iter()
                .map(expression_text)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => "<expression>".into(),
    }
}

pub(super) fn without_fairness(
    declarations: &[Decl],
    spec_name: &str,
    removed: &Span,
) -> Vec<Decl> {
    let mut declarations = declarations.to_vec();
    let Some(spec) = declarations
        .iter_mut()
        .find(|declaration| declaration.name == spec_name)
    else {
        return declarations;
    };
    let DeclKind::Spec { body, fairness, .. } = &mut spec.kind else {
        return declarations;
    };
    if body.is_none() {
        fairness.retain(|clause| clause.span != *removed);
        return declarations;
    }
    let body = body.as_mut().expect("legacy spec body");
    let mut conjuncts = Vec::new();
    owned_conjuncts(&body.value, &mut conjuncts);
    conjuncts.retain(|expression| expression.span != *removed);
    if let Some(value) = conjuncts.into_iter().reduce(|left, right| Expr {
        span: left.span.through(&right.span),
        kind: ExprKind::Binary("&&".into(), Box::new(left), Box::new(right)),
    }) {
        body.value = value;
    }
    declarations
}

fn owned_conjuncts(expression: &Expr, output: &mut Vec<Expr>) {
    if let ExprKind::Binary(operator, left, right) = &expression.kind
        && operator == "&&"
    {
        owned_conjuncts(left, output);
        owned_conjuncts(right, output);
    } else {
        output.push(expression.clone());
    }
}
