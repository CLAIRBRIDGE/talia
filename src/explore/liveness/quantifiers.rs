use super::*;

pub(in crate::explore) fn supports_annotated_quotient<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    group: &SymmetryGroup,
) -> AnnotatedQuotientSupport {
    let Some(property) = explorer.model.symbols.iter().position(|symbol| {
        symbol.source_name == job.property && symbol.kind == SymbolKind::Property
    }) else {
        return default_property_quantifier_reason(explorer, job);
    };
    let Some(DefinitionKind::Value(expression)) = explorer.definitions[property] else {
        return default_property_quantifier_reason(explorer, job);
    };
    let mut store = FormulaStore::new(explorer, &job.scenario);
    let indexed = match indexed_property(&store, *expression, group) {
        Ok(indexed) => indexed,
        Err(_) => return property_quantifier_reason(explorer, job, *expression, group),
    };
    let root = indexed.as_ref().map_or_else(
        || ExpressionRef::plain(*expression),
        |(root, _)| root.clone(),
    );
    if store.build(root, true).is_err() {
        return property_quantifier_reason(explorer, job, *expression, group);
    }
    let literals_supported = store.formulas.iter().all(|formula| match formula {
        Formula::Literal(expression, _) | Formula::Step(expression, ..) => {
            indexed.as_ref().map_or_else(
                || invariant_expression(group, expression),
                |(_, thread)| invariant_expression_except(group, expression, thread.binder),
            )
        }
        _ => true,
    });
    if !literals_supported {
        return property_quantifier_reason(explorer, job, *expression, group);
    }
    match classify_fairness(explorer, job, group) {
        Ok(Some(_)) => AnnotatedQuotientSupport::Supported,
        Ok(None) | Err(_) => AnnotatedQuotientSupport::Fairness(
            first_unsupported_fairness(explorer, job, group).unwrap_or_else(|| {
                trace::fairness_assumptions(explorer.checked, &job.spec)
                    .first()
                    .and_then(|dependency| {
                        fairness_action_name(explorer.checked, &job.spec, &dependency.source)
                    })
                    .expect("unsupported fairness has a source action")
            }),
        ),
    }
}

pub(super) fn default_property_quantifier_reason<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
) -> AnnotatedQuotientSupport {
    let set = job
        .symmetry
        .as_ref()
        .and_then(|symmetry| symmetry.sets.first())
        .map(|set| explorer.checked.names.display(&set.name).to_string())
        .unwrap_or_else(|| "<set>".into());
    AnnotatedQuotientSupport::PropertyQuantifier(set)
}

pub(super) fn property_quantifier_reason<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    expression: ExprId,
    group: &SymmetryGroup,
) -> AnnotatedQuotientSupport {
    let store = FormulaStore::new(explorer, &job.scenario);
    let allowed = indexed_property(&store, expression, group)
        .ok()
        .flatten()
        .map(|_| expression);
    let mut found = Vec::new();
    collect_symmetric_quantifiers(
        &store,
        job,
        ExpressionRef::plain(expression),
        allowed,
        &mut BTreeSet::new(),
        &mut found,
    );
    found.sort_by_key(|(span, _)| (span.file.clone(), span.start));
    let set = found
        .into_iter()
        .next()
        .map(|(_, set)| set)
        .or_else(|| {
            job.symmetry
                .as_ref()
                .and_then(|symmetry| symmetry.sets.first())
                .map(|set| explorer.checked.names.display(&set.name).to_string())
        })
        .unwrap_or_else(|| "<set>".into());
    AnnotatedQuotientSupport::PropertyQuantifier(set)
}

pub(super) fn collect_symmetric_quantifiers<'a>(
    store: &FormulaStore<'_, 'a>,
    job: &Job,
    expression: ExpressionRef<'a>,
    allowed: Option<ExprId>,
    seen: &mut BTreeSet<ExprId>,
    output: &mut Vec<(crate::ast::Span, String)>,
) {
    if !seen.insert(expression.id) {
        return;
    }
    let node = store.explorer.model.expression(expression.id);
    let child = |id| ExpressionRef {
        id,
        bindings: expression.bindings.clone(),
        substitutions: expression.substitutions.clone(),
    };
    match &node.kind {
        ExprKind::Name(symbol) => {
            if let Some(value) = expression.substitution(*symbol).cloned() {
                collect_symmetric_quantifiers(store, job, value, allowed, seen, output);
            } else if let Some(DefinitionKind::Value(value)) = store.explorer.definitions[symbol.0]
            {
                collect_symmetric_quantifiers(store, job, child(*value), allowed, seen, output);
            }
        }
        ExprKind::Call(symbol, arguments) => {
            if let Some(DefinitionKind::Function { parameters, body }) =
                store.explorer.definitions[symbol.0]
            {
                let mut substitutions = expression.substitutions.clone();
                for (parameter, argument) in parameters.iter().zip(arguments) {
                    substitutions.retain(|(candidate, _)| candidate != parameter);
                    substitutions.push((*parameter, Box::new(child(*argument))));
                }
                substitutions.sort_by_key(|(symbol, _)| *symbol);
                collect_symmetric_quantifiers(
                    store,
                    job,
                    ExpressionRef {
                        id: *body,
                        bindings: expression.bindings,
                        substitutions,
                    },
                    allowed,
                    seen,
                    output,
                );
            }
        }
        ExprKind::Quant { domain, value, .. } => {
            let domain_ref = child(*domain);
            if allowed != Some(expression.id)
                && let Ok(values) = store.eval_set(&domain_ref, None)
                && let Some(symmetry) = &job.symmetry
            {
                for set in &symmetry.sets {
                    let owner = store
                        .explorer
                        .model
                        .symbols
                        .iter()
                        .position(|symbol| symbol.source_name == set.enum_name)
                        .map(SymbolId)
                        .expect("resolved symmetric enum");
                    let DefinitionKind::Enum(variants) = store.explorer.definitions[owner.0]
                        .as_ref()
                        .expect("resolved symmetric enum definition")
                    else {
                        unreachable!("symmetric owner is an enum")
                    };
                    let expected = set
                        .constructors
                        .iter()
                        .map(|constructor| {
                            Value::Enum(
                                owner,
                                variants
                                    .iter()
                                    .position(|variant| variant == constructor)
                                    .expect("checked symmetric constructor"),
                            )
                        })
                        .collect_set(store.explorer.arena);
                    if values == expected {
                        output.push((
                            node.origin.clone(),
                            store.explorer.checked.names.display(&set.name).to_string(),
                        ));
                        break;
                    }
                }
            }
            collect_symmetric_quantifiers(store, job, child(*value), allowed, seen, output);
        }
        ExprKind::Unary(_, value) | ExprKind::After(value) => {
            collect_symmetric_quantifiers(store, job, child(*value), allowed, seen, output);
        }
        ExprKind::Binary(_, left, right) => {
            collect_symmetric_quantifiers(store, job, child(*left), allowed, seen, output);
            collect_symmetric_quantifiers(store, job, child(*right), allowed, seen, output);
        }
        _ => {}
    }
}
