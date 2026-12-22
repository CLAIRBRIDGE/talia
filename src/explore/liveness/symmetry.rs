use super::*;

pub(super) fn invariant_value<'a>(group: &SymmetryGroup, value: &Value<'a>) -> bool {
    group
        .permutations
        .iter()
        .all(|permutation| SymmetryGroup::permute_value(value, permutation) == *value)
}

pub(super) fn invariant_expression<'a>(
    group: &SymmetryGroup,
    expression: &ExpressionRef<'a>,
) -> bool {
    expression
        .bindings
        .iter()
        .all(|(_, value)| invariant_value(group, value))
        && expression
            .substitutions
            .iter()
            .all(|(_, value)| invariant_expression(group, value))
}

pub(super) fn invariant_expression_except<'a>(
    group: &SymmetryGroup,
    expression: &ExpressionRef<'a>,
    binder: SymbolId,
) -> bool {
    expression
        .bindings
        .iter()
        .all(|(symbol, value)| *symbol == binder || invariant_value(group, value))
        && expression
            .substitutions
            .iter()
            .all(|(_, value)| invariant_expression_except(group, value, binder))
}

pub(super) fn symmetry_domains<'a>(group: &SymmetryGroup) -> Vec<Vec<Value<'a>>> {
    let mut domains = BTreeMap::<SymbolId, BTreeSet<usize>>::new();
    for permutation in &group.permutations {
        for ((owner, from), to) in permutation {
            domains.entry(*owner).or_default().insert(*from);
            domains.entry(*owner).or_default().insert(*to);
        }
    }
    domains
        .into_iter()
        .map(|(owner, variants)| {
            variants
                .into_iter()
                .map(|variant| Value::Enum(owner, variant))
                .collect()
        })
        .collect()
}

pub(super) fn indexed_property<'a>(
    store: &FormulaStore<'_, 'a>,
    expression: ExprId,
    group: &SymmetryGroup,
) -> Result<Option<(ExpressionRef<'a>, PropertyThread<'a>)>, RuntimeError> {
    let node = store.explorer.model.expression(expression);
    let ExprKind::Quant {
        universal: true,
        binder,
        domain,
        value,
    } = node.kind
    else {
        return Ok(None);
    };
    if node.effect.base != core::Level::Temporal {
        return Ok(None);
    }
    let domain_values = store.eval_set(&ExpressionRef::plain(domain), None)?;
    if !symmetry_domains(group)
        .iter()
        .any(|domain| domain.iter().cloned().collect_set(domain_values.arena()) == domain_values)
    {
        return Ok(None);
    }
    let Some(initial) = domain_values.into_iter().next() else {
        return Ok(None);
    };
    Ok(Some((
        ExpressionRef {
            id: value,
            bindings: vec![(binder, initial)],
            substitutions: vec![],
        },
        PropertyThread { binder, initial },
    )))
}

pub(super) fn classify_fairness<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    group: &SymmetryGroup,
) -> Result<Option<FairnessPlan<'a>>, RuntimeError> {
    let (conditions, groups) = fairness(explorer, &job.scenario, &job.spec)?;
    let domains = symmetry_domains(group);
    let mut direct = Vec::new();
    let mut threaded = Vec::new();
    for group_id in 0..groups.len() {
        let family = conditions
            .iter()
            .filter(|condition| condition.group == group_id)
            .cloned()
            .collect::<Vec<_>>();
        if family.is_empty() {
            continue;
        }
        if family.iter().all(|condition| {
            condition
                .arguments
                .iter()
                .all(|argument| invariant_value(group, argument))
        }) {
            direct.extend(family);
            continue;
        }
        let first = &family[0];
        let Some((domain, position)) = domains.iter().find_map(|domain| {
            (0..first.arguments.len()).find_map(|position| {
                let values = family
                    .iter()
                    .map(|condition| condition.arguments[position])
                    .collect::<BTreeSet<_>>();
                (values.len() == domain.len()
                    && values == domain.iter().cloned().collect::<BTreeSet<_>>()
                    && family.len() == domain.len())
                .then_some((domain, position))
            })
        }) else {
            return Ok(None);
        };
        if family.iter().any(|condition| {
            condition.strong != first.strong
                || condition.target != first.target
                || condition.variables != first.variables
                || condition
                    .arguments
                    .iter()
                    .enumerate()
                    .any(|(index, argument)| index != position && !invariant_value(group, argument))
        }) {
            return Ok(None);
        }
        let strong = first.strong;
        let by_index = family
            .into_iter()
            .map(|condition| (condition.arguments[position], condition))
            .collect::<BTreeMap<_, _>>();
        if by_index.len() != domain.len() {
            return Ok(None);
        }
        threaded.push(ThreadFamily {
            conditions: by_index,
            strong,
            group: group_id,
        });
    }
    Ok(Some(FairnessPlan {
        direct,
        threaded,
        groups,
    }))
}
