use super::*;

#[derive(Clone)]
pub(super) enum KeyMatch {
    Any,
    Whole,
    Key(std::rc::Rc<AnalyzedExpr>, std::rc::Rc<Bindings>),
}

pub(super) type Bindings = BTreeMap<core::SymbolId, std::rc::Rc<AnalyzedExpr>>;

pub(super) fn path_bindings(expander: &Expander<'_>, path: &ResolvedPath) -> std::rc::Rc<Bindings> {
    std::rc::Rc::new(
        path.bindings
            .iter()
            .map(|(parameter, argument)| (*parameter, expander.expression(*argument)))
            .collect(),
    )
}

pub(super) fn write_keys(
    expander: &Expander<'_>,
    write: &core::Write,
    bindings: &std::rc::Rc<Bindings>,
) -> Vec<(KeyMatch, core::ExprId)> {
    match write {
        core::Write::Keep(_) => vec![],
        core::Write::Set { value, .. } | core::Write::Uniform { value, .. } => {
            vec![(KeyMatch::Whole, *value)]
        }
        core::Write::Entries { entries, .. } => entries
            .iter()
            .map(|entry| match entry.keys.as_slice() {
                [key] => (
                    KeyMatch::Key(expander.expression(*key), bindings.clone()),
                    entry.value,
                ),
                _ => (KeyMatch::Whole, entry.value),
            })
            .collect(),
    }
}

pub(super) fn resolved_constrained_variants(
    model: &core::Model,
    expander: &Expander<'_>,
    guards: &[core::ExprId],
    state: &str,
    variants: &BTreeSet<String>,
    key: &KeyMatch,
) -> Option<Constraint> {
    let state_domain = expander.fixed_domain(state);
    let mut cache = BTreeMap::new();
    let mut found: Option<Constraint> = None;
    for guard in guards {
        let expression = expander.expression(*guard);
        if let Some(constraint) = resolved_expression_variants(
            model,
            &expression,
            state,
            state_domain.as_deref(),
            variants,
            key,
            &mut cache,
        ) {
            found = Some(match found {
                Some(current) => Constraint {
                    values: current
                        .values
                        .intersection(&constraint.values)
                        .cloned()
                        .collect(),
                    qualifier: current.qualifier.or(constraint.qualifier),
                },
                None => constraint,
            });
        }
    }
    found
}

pub(super) fn resolved_expression_variants(
    model: &core::Model,
    expression: &AnalyzedExpr,
    state: &str,
    state_domain: Option<&AnalyzedExpr>,
    variants: &BTreeSet<String>,
    key: &KeyMatch,
    cache: &mut BTreeMap<usize, Option<Constraint>>,
) -> Option<Constraint> {
    let address = std::ptr::from_ref(expression) as usize;
    if let Some(value) = cache.get(&address) {
        return value.clone();
    }
    let result = expression_variants(model, expression, state, state_domain, variants, key, cache);
    cache.insert(address, result.clone());
    result
}

fn expression_variants(
    model: &core::Model,
    expression: &AnalyzedExpr,
    state: &str,
    state_domain: Option<&AnalyzedExpr>,
    variants: &BTreeSet<String>,
    key: &KeyMatch,
    cache: &mut BTreeMap<usize, Option<Constraint>>,
) -> Option<Constraint> {
    if let AnalyzedExpr::Quant {
        universal: true,
        binder,
        domain,
        value,
    } = expression
        && state_domain.is_some_and(|expected| super::expression_equality::equal(domain, expected))
    {
        let variant = resolved_quantified_state_equality(model, value, state, *binder, variants)?;
        return Some(Constraint {
            values: BTreeSet::from([variant]),
            qualifier: Some("all".into()),
        });
    }
    let AnalyzedExpr::Binary(operator, left, right) = expression else {
        return None;
    };
    match operator {
        core::Binary::Equal => resolved_state_equality(model, left, right, state, variants, key)
            .or_else(|| resolved_state_equality(model, right, left, state, variants, key))
            .map(|variant| Constraint {
                values: BTreeSet::from([variant]),
                qualifier: None,
            }),
        core::Binary::And => match (
            resolved_expression_variants(model, left, state, state_domain, variants, key, cache),
            resolved_expression_variants(model, right, state, state_domain, variants, key, cache),
        ) {
            (Some(left), Some(right)) => Some(Constraint {
                values: left.values.intersection(&right.values).cloned().collect(),
                qualifier: left.qualifier.or(right.qualifier),
            }),
            (Some(values), None) | (None, Some(values)) => Some(values),
            (None, None) => None,
        },
        core::Binary::Or => match (
            resolved_expression_variants(model, left, state, state_domain, variants, key, cache),
            resolved_expression_variants(model, right, state, state_domain, variants, key, cache),
        ) {
            (Some(mut left), Some(right)) => {
                left.values.extend(right.values);
                if left.qualifier != right.qualifier {
                    left.qualifier = None;
                }
                Some(left)
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn resolved_quantified_state_equality(
    model: &core::Model,
    expression: &AnalyzedExpr,
    state: &str,
    binder: core::SymbolId,
    variants: &BTreeSet<String>,
) -> Option<String> {
    let AnalyzedExpr::Binary(core::Binary::Equal, left, right) = expression else {
        return None;
    };
    resolved_quantified_state_side(model, left, right, state, binder, variants)
        .or_else(|| resolved_quantified_state_side(model, right, left, state, binder, variants))
}

pub(super) fn resolved_quantified_state_side(
    model: &core::Model,
    candidate: &AnalyzedExpr,
    value: &AnalyzedExpr,
    state: &str,
    binder: core::SymbolId,
    variants: &BTreeSet<String>,
) -> Option<String> {
    let AnalyzedExpr::Index(root, index) = candidate else {
        return None;
    };
    if !resolved_state_name(model, root, state)
        || !matches!(index.as_ref(), AnalyzedExpr::Name(symbol) if *symbol == binder)
    {
        return None;
    }
    analyzed_direct_variant(value, variants)
}

pub(super) fn resolved_state_equality(
    model: &core::Model,
    candidate: &AnalyzedExpr,
    value: &AnalyzedExpr,
    state: &str,
    variants: &BTreeSet<String>,
    key: &KeyMatch,
) -> Option<String> {
    if !resolved_state_key_reference(model, candidate, state, key) {
        return None;
    }
    analyzed_direct_variant(value, variants)
}

pub(super) fn resolved_state_reference(
    model: &core::Model,
    expression: &AnalyzedExpr,
    state: &str,
) -> bool {
    match expression {
        AnalyzedExpr::Name(_) => resolved_state_name(model, expression, state),
        AnalyzedExpr::Index(root, _) => resolved_state_name(model, root, state),
        _ => false,
    }
}

pub(super) fn resolved_state_key_reference(
    model: &core::Model,
    expression: &AnalyzedExpr,
    state: &str,
    key: &KeyMatch,
) -> bool {
    match (expression, key) {
        (_, KeyMatch::Any) => resolved_state_reference(model, expression, state),
        (AnalyzedExpr::Name(_), _) => resolved_state_name(model, expression, state),
        (AnalyzedExpr::Index(root, index), KeyMatch::Key(written, bindings)) => {
            resolved_state_name(model, root, state) && same_key(model, bindings, index, written)
        }
        _ => false,
    }
}

fn same_key(
    model: &core::Model,
    bindings: &Bindings,
    left: &AnalyzedExpr,
    right: &AnalyzedExpr,
) -> bool {
    use AnalyzedExpr as E;
    let (left, right) = (bound(bindings, left), bound(bindings, right));
    match (left, right) {
        (E::Literal(a), E::Literal(b)) => a == b,
        (E::Name(a), E::Name(b)) => a == b && bound_once(model, *a, false),
        (E::Unary(a, x), E::Unary(b, y)) => a == b && same_key(model, bindings, x, y),
        (E::Binary(a, x, y), E::Binary(b, u, v)) => {
            a == b && same_key(model, bindings, x, u) && same_key(model, bindings, y, v)
        }
        (E::Case(a), E::Case(b)) => same_constant(model, bindings, *a, *b),
        (E::Call(a, xs), E::Call(b, ys)) if a == b && xs.len() == ys.len() => xs
            .iter()
            .zip(ys)
            .all(|(x, y)| same_key(model, bindings, x, y)),
        (E::Builtin(a, xs), E::Builtin(b, ys)) if a == b && xs.len() == ys.len() => xs
            .iter()
            .zip(ys)
            .all(|(x, y)| same_key(model, bindings, x, y)),
        (E::Index(x, y), E::Index(u, v)) => {
            same_key(model, bindings, x, u) && same_key(model, bindings, y, v)
        }
        (
            E::SetFilter {
                binders: a,
                predicate: x,
            },
            E::SetFilter {
                binders: b,
                predicate: y,
            },
        ) => same_binders(model, bindings, a, b) && same_key(model, bindings, x, y),
        (
            E::Map {
                binders: a,
                value: x,
            },
            E::Map {
                binders: b,
                value: y,
            },
        ) => same_binders(model, bindings, a, b) && same_key(model, bindings, x, y),
        (
            E::Quant {
                universal: a,
                binder: b,
                domain: c,
                value: d,
            },
            E::Quant {
                universal: w,
                binder: x,
                domain: y,
                value: z,
            },
        ) => a == w && b == x && same_key(model, bindings, c, y) && same_key(model, bindings, d, z),
        _ => false,
    }
}

fn bound_once(model: &core::Model, symbol: core::SymbolId, raw: bool) -> bool {
    use self::core::SymbolKind as S;
    match model.symbol(symbol).kind {
        S::Constant | S::Local => true,
        S::Parameter => {
            !raw || !model.definitions.iter().any(|definition| {
                matches!(&definition.kind, core::DefinitionKind::Function { parameters, .. }
                    if parameters.contains(&symbol))
            })
        }
        _ => false,
    }
}

fn same_binders(
    model: &core::Model,
    bindings: &Bindings,
    left: &[(core::SymbolId, std::rc::Rc<AnalyzedExpr>)],
    right: &[(core::SymbolId, std::rc::Rc<AnalyzedExpr>)],
) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|((a, x), (b, y))| a == b && same_key(model, bindings, x, y))
}

fn bound<'a>(bindings: &'a Bindings, mut expression: &'a AnalyzedExpr) -> &'a AnalyzedExpr {
    for _ in 0..=bindings.len() {
        match expression {
            AnalyzedExpr::Name(symbol) if bindings.contains_key(symbol) => {
                expression = &bindings[symbol];
            }
            _ => break,
        }
    }
    expression
}

fn bound_symbol(bindings: &Bindings, symbol: core::SymbolId) -> core::SymbolId {
    match bound(bindings, &AnalyzedExpr::Name(symbol)) {
        AnalyzedExpr::Name(symbol) => *symbol,
        _ => symbol,
    }
}

fn same_constant(
    model: &core::Model,
    bindings: &Bindings,
    left: core::ExprId,
    right: core::ExprId,
) -> bool {
    use self::core::ExprKind as K;
    let fields = |a: &[(String, core::ExprId)], b: &[(String, core::ExprId)]| {
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|((x, u), (y, v))| x == y && same_constant(model, bindings, *u, *v))
    };
    match (
        &model.expressions[left.0].kind,
        &model.expressions[right.0].kind,
    ) {
        (K::Literal(a), K::Literal(b)) => match (a, b) {
            (core::Literal::Int(a), core::Literal::Int(b))
            | (core::Literal::String(a), core::Literal::String(b)) => a == b,
            (core::Literal::Bool(a), core::Literal::Bool(b)) => a == b,
            (
                core::Literal::Enum {
                    owner: a,
                    variant: x,
                },
                core::Literal::Enum {
                    owner: b,
                    variant: y,
                },
            ) => a == b && x == y,
            _ => false,
        },
        (
            K::Message {
                constructor: a,
                fields: x,
            },
            K::Message {
                constructor: b,
                fields: y,
            },
        ) => a == b && fields(x, y),
        (K::Name(a), K::Name(b)) => {
            if bindings.contains_key(a) || bindings.contains_key(b) {
                let (a, b) = (bound_symbol(bindings, *a), bound_symbol(bindings, *b));
                a == b && bound_once(model, a, false)
            } else {
                a == b && bound_once(model, *a, true)
            }
        }
        (K::Record(x), K::Record(y)) => fields(x, y),
        (K::Position(x, i), K::Position(y, j)) => i == j && same_constant(model, bindings, *x, *y),
        (K::Tuple(x), K::Tuple(y)) => {
            x.len() == y.len()
                && x.iter()
                    .zip(y)
                    .all(|(u, v)| same_constant(model, bindings, *u, *v))
        }
        _ => false,
    }
}

pub(super) fn resolved_state_name(
    model: &core::Model,
    expression: &AnalyzedExpr,
    state: &str,
) -> bool {
    matches!(expression, AnalyzedExpr::Name(symbol) if model.symbol(*symbol).source_name == state)
}

pub(super) fn analyzed_direct_variant(
    expression: &AnalyzedExpr,
    variants: &BTreeSet<String>,
) -> Option<String> {
    match expression {
        AnalyzedExpr::Literal(AnalyzedLiteral::Enum { variant, .. })
            if variants.contains(variant) =>
        {
            Some(variant.clone())
        }
        _ => None,
    }
}

pub(super) fn resolved_direct_variant(
    model: &core::Model,
    expression: core::ExprId,
    variants: &BTreeSet<String>,
) -> Option<String> {
    match &model.expression(expression).kind {
        core::ExprKind::Literal(core::Literal::Enum { variant, .. })
            if variants.contains(variant) =>
        {
            Some(variant.clone())
        }
        _ => None,
    }
}

pub(super) fn resolved_targets(
    model: &core::Model,
    expander: &Expander<'_>,
    key: &KeyMatch,
    expression: core::ExprId,
    state: &str,
    variants: &BTreeSet<String>,
) -> Vec<String> {
    if let Some(variant) = resolved_direct_variant(model, expression, variants) {
        return vec![variant];
    }
    let keeps = |id: core::ExprId| match &model.expression(id).kind {
        core::ExprKind::Name(_) => {
            resolved_state_key_reference(model, &expander.expression(id), state, key)
        }
        core::ExprKind::Index(root, _)
            if matches!(model.expression(*root).kind, core::ExprKind::Name(_)) =>
        {
            resolved_state_key_reference(model, &expander.expression(id), state, key)
        }
        _ => false,
    };
    if keeps(expression) {
        return vec![KEEPS.into()];
    }
    match &model.expression(expression).kind {
        core::ExprKind::Case { arms, .. } => arms
            .iter()
            .flat_map(|(_, arm)| resolved_targets(model, expander, key, *arm, state, variants))
            .collect(),
        _ => vec!["computed".into()],
    }
}
