use super::operand::Operand;
use super::*;

fn arithmetic_with<'a, F>(
    left: Operand<'a, i64>,
    right: Operand<'a, i64>,
    source: Span,
    operation: F,
) -> Thunk<'a, i64>
where
    F: Fn(i64, i64) -> Result<i64, &'static str> + Send + Sync + 'a,
{
    guarded(
        move |e, s, b, c| {
            let left = left.get(e, s, b, c)?;
            let right = right.get(e, s, b, c)?;
            let value = operation(left, right).map_err(|message| RuntimeError {
                stop: None,
                message: message.into(),
                source: source.clone(),
            })?;
            e.integer_range.record(value, &source);
            Ok(value)
        },
        false,
    )
}

pub(super) fn arithmetic<'a>(
    op: Binary,
    left: Operand<'a, i64>,
    right: Operand<'a, i64>,
    source: Span,
) -> Thunk<'a, i64> {
    match op {
        Binary::Add => arithmetic_with(left, right, source, |l, r| {
            l.checked_add(r).ok_or(NATIVE_INTEGER_LIMIT)
        }),
        Binary::Sub => arithmetic_with(left, right, source, |l, r| {
            l.checked_sub(r).ok_or(NATIVE_INTEGER_LIMIT)
        }),
        Binary::Mul => arithmetic_with(left, right, source, |l, r| {
            l.checked_mul(r).ok_or(NATIVE_INTEGER_LIMIT)
        }),
        Binary::Div => arithmetic_with(left, right, source, |l, r| {
            if r <= 0 {
                Err("division requires a positive divisor")
            } else {
                Ok(l.div_euclid(r))
            }
        }),
        Binary::Mod => arithmetic_with(left, right, source, |l, r| {
            if r <= 0 {
                Err("modulo requires a positive divisor")
            } else {
                Ok(l.rem_euclid(r))
            }
        }),
        Binary::Pow => arithmetic_with(left, right, source, |l, r| {
            if r < 0 {
                return Err("power requires a non-negative exponent");
            }
            if l == 0 && r == 0 {
                return Err("0 ^ 0 is undefined");
            }
            checked_power(l, r).ok_or(NATIVE_INTEGER_LIMIT)
        }),
        _ => unreachable!("typed integer arithmetic"),
    }
}

fn compare<'a, T: 'a, F>(left: Thunk<'a, T>, right: Thunk<'a, T>, predicate: F) -> Thunk<'a, bool>
where
    F: Fn(T, T) -> bool + Send + Sync + 'a,
{
    guarded(
        move |e, s, b, c| Ok(predicate(left(e, s, b, c)?, right(e, s, b, c)?)),
        false,
    )
}

fn compare_operands<'a, T: Scalar, F>(
    left: Operand<'a, T>,
    right: Operand<'a, T>,
    predicate: F,
) -> Thunk<'a, bool>
where
    F: Fn(T, T) -> bool + Send + Sync + 'a,
{
    guarded(
        move |e, s, b, c| Ok(predicate(left.get(e, s, b, c)?, right.get(e, s, b, c)?)),
        false,
    )
}

pub(super) fn compare_int<'a>(
    op: Binary,
    left: Operand<'a, i64>,
    right: Operand<'a, i64>,
) -> Thunk<'a, bool> {
    match op {
        Binary::Less => compare_operands(left, right, |l, r| l < r),
        Binary::Greater => compare_operands(left, right, |l, r| l > r),
        Binary::LessEqual => compare_operands(left, right, |l, r| l <= r),
        Binary::GreaterEqual => compare_operands(left, right, |l, r| l >= r),
        Binary::Equal => compare_operands(left, right, |l, r| l == r),
        Binary::NotEqual => compare_operands(left, right, |l, r| l != r),
        _ => unreachable!("typed integer comparison"),
    }
}

pub(super) fn compare_bool<'a>(
    op: Binary,
    left: Operand<'a, bool>,
    right: Operand<'a, bool>,
) -> Thunk<'a, bool> {
    if op == Binary::Equal {
        compare_operands(left, right, |l, r| l == r)
    } else {
        compare_operands(left, right, |l, r| l != r)
    }
}

pub(super) fn boolean<'a>(op: Binary, left: Node<'a>, right: Node<'a>) -> Option<Thunk<'a, bool>> {
    match op {
        Binary::And => {
            let left = left.boolean();
            let right = right.boolean();
            Some(guarded(
                move |e, s, b, c| Ok(left(e, s, b, c)? && right(e, s, b, c)?),
                false,
            ))
        }
        Binary::Or => {
            let left = left.boolean();
            let right = right.boolean();
            Some(guarded(
                move |e, s, b, c| Ok(left(e, s, b, c)? || right(e, s, b, c)?),
                false,
            ))
        }
        Binary::Implies => {
            let left = left.boolean();
            let right = right.boolean();
            Some(guarded(
                move |e, s, b, c| Ok(!left(e, s, b, c)? || right(e, s, b, c)?),
                false,
            ))
        }
        Binary::Equivalent => Some(compare(left.boolean(), right.boolean(), |l, r| l == r)),
        Binary::Less => Some(compare(left.int(), right.int(), |l, r| l < r)),
        Binary::Greater => Some(compare(left.int(), right.int(), |l, r| l > r)),
        Binary::LessEqual => Some(compare(left.int(), right.int(), |l, r| l <= r)),
        Binary::GreaterEqual => Some(compare(left.int(), right.int(), |l, r| l >= r)),
        Binary::Equal | Binary::NotEqual => match (left, right) {
            (Node::Int(left), Node::Int(right)) => Some(if op == Binary::Equal {
                compare(left, right, |l, r| l == r)
            } else {
                compare(left, right, |l, r| l != r)
            }),
            (Node::Bool(left), Node::Bool(right)) => Some(if op == Binary::Equal {
                compare(left, right, |l, r| l == r)
            } else {
                compare(left, right, |l, r| l != r)
            }),
            (left, right) => Some(if op == Binary::Equal {
                compare(left.value(), right.value(), |l, r| l == r)
            } else {
                compare(left.value(), right.value(), |l, r| l != r)
            }),
        },
        _ => None,
    }
}

fn quantify_items<'a>(
    universal: bool,
    binder: SymbolId,
    value: &Thunk<'a, bool>,
    e: &Explorer<'a>,
    s: Option<&State<'a>>,
    b: &mut Environment<'a>,
    c: &mut EvalCache<'a>,
    items: impl IntoIterator<Item = Value<'a>>,
) -> Result<bool, RuntimeError> {
    let saved = b[binder.0];
    let mut result = universal;
    for item in items {
        e.poll_work()?;
        b[binder.0] = Some(item);
        let current = value(e, s, b, c)?;
        if current != universal {
            result = current;
            break;
        }
    }
    b[binder.0] = saved;
    Ok(result)
}

pub(super) fn quantifier<'a>(
    universal: bool,
    binder: SymbolId,
    domain: ExprId,
    value: Thunk<'a, bool>,
    range: Option<(Thunk<'a, i64>, Thunk<'a, i64>)>,
) -> Thunk<'a, bool> {
    guarded(
        move |e, s, b, c| {
            if let Some((lo, hi)) = &range {
                let lo = lo(e, s, b, c)?;
                let hi = hi(e, s, b, c)?;
                return quantify_items(
                    universal,
                    binder,
                    &value,
                    e,
                    s,
                    b,
                    c,
                    (lo..=hi).map(Value::Int),
                );
            }
            let domain = e.eval_set_cached(domain, s, b, c)?;
            if let (Some(Value::Int(lo)), Some(Value::Int(hi))) =
                (domain.iter().next(), domain.iter().next_back())
                && hi
                    .checked_sub(*lo)
                    .and_then(|v| v.checked_add(1))
                    .and_then(|v| usize::try_from(v).ok())
                    == Some(domain.len())
            {
                return quantify_items(
                    universal,
                    binder,
                    &value,
                    e,
                    s,
                    b,
                    c,
                    (*lo..=*hi).map(Value::Int),
                );
            }
            quantify_items(
                universal,
                binder,
                &value,
                e,
                s,
                b,
                c,
                domain.iter().copied(),
            )
        },
        false,
    )
}
