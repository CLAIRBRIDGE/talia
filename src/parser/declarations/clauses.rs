use super::*;

pub(super) fn named_spec_clause(pair: Pair<'_, Rule>, source: &Source<'_>) -> ConstraintClause {
    let span = source.span(pair.as_span());
    let name = pair
        .into_inner()
        .find(|part| part.as_rule() == Rule::target_name)
        .expect("named spec clause");
    ConstraintClause {
        target: SpannedName {
            name: name.as_str().into(),
            span: source.span(name.as_span()),
        },
        span,
    }
}

pub(super) fn check_clause(pair: Pair<'_, Rule>, source: &Source<'_>) -> CheckClause {
    let span = source.span(pair.as_span());
    let properties = pair
        .into_inner()
        .filter(|part| part.as_rule() == Rule::target_name)
        .map(|name| SpannedName {
            name: name.as_str().into(),
            span: source.span(name.as_span()),
        })
        .collect();
    CheckClause { properties, span }
}

pub(super) fn symmetric_clause(pair: Pair<'_, Rule>, source: &Source<'_>) -> SymmetryClause {
    let span = source.span(pair.as_span());
    let sets = pair
        .into_inner()
        .filter(|part| part.as_rule() == Rule::name)
        .map(|name| SpannedName {
            name: name.as_str().into(),
            span: source.span(name.as_span()),
        })
        .collect();
    SymmetryClause { sets, span }
}

pub(super) fn outcome(value: Pair<'_, Rule>, source: &Source<'_>) -> Result<Outcome> {
    match value.as_str() {
        "Holds" => Ok(Outcome::Holds),
        "Counterexample" => Ok(Outcome::Counterexample),
        "Witness" => Ok(Outcome::Witness),
        "Unreachable" => Ok(Outcome::Unreachable),
        "Deadlock" => Ok(Outcome::Deadlock),
        _ => Err(source
            .span(value.as_span())
            .error("unknown expected outcome")),
    }
}

pub(super) fn fairness_clause(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<FairnessClause> {
    let span = source.span(pair.as_span());
    let mut parts = pair.into_inner().peekable();
    let strong = parts
        .peek()
        .is_some_and(|part| part.as_rule() == Rule::kw_strong);
    if strong {
        parts.next();
    }
    parts.next().expect("fair keyword");
    let target = parts.next().expect("fairness target");
    let target = expressions::build(
        target.into_inner().next().expect("fairness expression"),
        source,
    )?
    .expr;
    let variables = parts.next().map(|frame| {
        frame
            .into_inner()
            .filter(|part| part.as_rule() == Rule::name)
            .map(|name| SpannedName {
                name: name.as_str().into(),
                span: source.span(name.as_span()),
            })
            .collect()
    });
    Ok(FairnessClause {
        strong,
        target,
        variables,
        span,
    })
}

pub(super) fn spec_allowance(pair: Pair<'_, Rule>, source: &Source<'_>) -> Allowance {
    let mut parts = pair.into_inner();
    let keyword = parts.next().unwrap();
    let value = parts.next().unwrap();
    Allowance {
        value: value.as_str().into(),
        span: source.span(keyword.as_span()),
    }
}

pub(super) fn spec_expectation(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Expectation> {
    let mut parts = pair.into_inner();
    let keyword = parts.next().unwrap();
    let value = parts.next().unwrap();
    let span = source.span(keyword.as_span());
    let outcome = outcome(value, source)?;
    parts.next().expect("for keyword");
    let targets: Vec<(String, Span)> = parts
        .map(|name| (name.as_str().into(), source.span(name.as_span())))
        .collect::<Vec<_>>();
    Ok(Expectation {
        outcome,
        targets: targets.iter().map(|(name, _)| name.clone()).collect(),
        target_spans: targets.into_iter().map(|(_, span)| span).collect(),
        properties: true,
        span,
    })
}

pub(super) fn run_clause(pair: Pair<'_, Rule>, source: &Source<'_>) -> RunClause {
    let span = source.span(pair.as_span());
    let scenarios = pair
        .into_inner()
        .filter(|part| part.as_rule() == Rule::name)
        .map(|name| SpannedName {
            name: name.as_str().into(),
            span: source.span(name.as_span()),
        })
        .collect();
    RunClause { scenarios, span }
}
