use super::*;

pub(in crate::explore) fn lasso_falsifies<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    expression: ExprId,
    bindings: &[(SymbolId, Value<'a>)],
    states: &[State<'a>],
    end: Option<&TraceEnd>,
) -> Option<bool> {
    let (start, count) = match end {
        Some(TraceEnd::Loop { step }) => {
            let last = states.len().checked_sub(1)?;
            let closed = *step < last && states.get(*step)? == &states[last];
            (Some(*step), if closed { last } else { last + 1 })
        }
        Some(TraceEnd::Stuttering { step }) => (Some(*step), step.checked_add(1)?),
        None => (None, states.len()),
    };
    if count == 0 || count > states.len() || start.is_some_and(|start| start >= count) {
        return None;
    }
    let states = &states[..count];
    let next = |place: usize| {
        if place + 1 < count {
            Some(place + 1)
        } else {
            start
        }
    };
    let after = |truths: &[bool], place: usize| next(place).is_none_or(|next| truths[next]);
    let mut store = FormulaStore::new(explorer, scenario);
    let mut bindings = bindings.to_vec();
    bindings.sort_by_key(|(symbol, _)| *symbol);
    let root = store
        .build(
            ExpressionRef {
                id: expression,
                bindings,
                substitutions: vec![],
            },
            false,
        )
        .ok()?;
    let mut values: Vec<Vec<bool>> = Vec::with_capacity(store.formulas.len());
    for formula in &store.formulas {
        let mut result = match formula {
            Formula::True => vec![true; count],
            Formula::False => vec![false; count],
            Formula::Literal(atom, positive) => states
                .iter()
                .map(|state| match store.eval(atom, Some(state)) {
                    Ok(Value::Bool(value)) => Some(value == *positive),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?,
            Formula::Step(atom, inner, positive) => (0..count)
                .map(|place| {
                    let Some(next) = next(place) else {
                        return Some(true);
                    };
                    let (before, after) = (&states[place], &states[next]);
                    let holds =
                        before != after && store.eval_step(atom, before, after).ok()? == *inner;
                    Some(holds == *positive)
                })
                .collect::<Option<Vec<_>>>()?,
            Formula::And(left, right) => (0..count)
                .map(|place| values[*left as usize][place] && values[*right as usize][place])
                .collect(),
            Formula::Or(left, right) => (0..count)
                .map(|place| values[*left as usize][place] || values[*right as usize][place])
                .collect(),
            Formula::Next(value) => (0..count)
                .map(|place| after(&values[*value as usize], place))
                .collect(),
            Formula::Until(..) => vec![false; count],
            Formula::Release(..) => vec![true; count],
        };
        if let Formula::Until(left, right) | Formula::Release(left, right) = formula {
            let until = matches!(formula, Formula::Until(..));
            loop {
                let updated: Vec<bool> = (0..count)
                    .map(|place| {
                        let left = values[*left as usize][place];
                        let right = values[*right as usize][place];
                        if until {
                            right || (left && after(&result, place))
                        } else {
                            right && (left || after(&result, place))
                        }
                    })
                    .collect();
                if updated == result {
                    break;
                }
                result = updated;
            }
        }
        values.push(result);
    }
    Some(!values[root as usize][0])
}
