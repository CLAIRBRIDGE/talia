use super::*;

pub(super) fn equal(left: &AnalyzedExpr, right: &AnalyzedExpr) -> bool {
    compare(left, right, &mut BTreeSet::new())
}

fn compare(left: &AnalyzedExpr, right: &AnalyzedExpr, seen: &mut BTreeSet<(usize, usize)>) -> bool {
    if std::ptr::eq(left, right) {
        return true;
    }
    let key = (
        std::ptr::from_ref(left) as usize,
        std::ptr::from_ref(right) as usize,
    );
    if !seen.insert(key) {
        return true;
    }
    use AnalyzedExpr as E;
    match (left, right) {
        (E::Literal(a), E::Literal(b)) => a == b,
        (E::Name(a), E::Name(b)) => a == b,
        (E::Case(a), E::Case(b)) => a == b,
        (E::Unary(a, x), E::Unary(b, y)) => a == b && compare(x, y, seen),
        (E::Binary(a, x, y), E::Binary(b, u, v)) => {
            a == b && compare(x, u, seen) && compare(y, v, seen)
        }
        (E::Index(x, y), E::Index(u, v)) => compare(x, u, seen) && compare(y, v, seen),
        (E::Call(a, xs), E::Call(b, ys)) => a == b && values(xs, ys, seen),
        (E::Builtin(a, xs), E::Builtin(b, ys)) => a == b && values(xs, ys, seen),
        (
            E::Map {
                binders: a,
                value: x,
            },
            E::Map {
                binders: b,
                value: y,
            },
        ) => bindings(a, b, seen) && compare(x, y, seen),
        (
            E::SetFilter {
                binders: a,
                predicate: x,
            },
            E::SetFilter {
                binders: b,
                predicate: y,
            },
        ) => bindings(a, b, seen) && compare(x, y, seen),
        (
            E::SetMap {
                binders: a,
                value: x,
                predicate: p,
            },
            E::SetMap {
                binders: b,
                value: y,
                predicate: q,
            },
        ) => {
            bindings(a, b, seen)
                && compare(x, y, seen)
                && match (p, q) {
                    (Some(p), Some(q)) => compare(p, q, seen),
                    (None, None) => true,
                    _ => false,
                }
        }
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
        ) => a == w && b == x && compare(c, y, seen) && compare(d, z, seen),
        _ => false,
    }
}

fn values(
    left: &[std::rc::Rc<AnalyzedExpr>],
    right: &[std::rc::Rc<AnalyzedExpr>],
    seen: &mut BTreeSet<(usize, usize)>,
) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(a, b)| compare(a, b, seen))
}

fn bindings(
    left: &[(core::SymbolId, std::rc::Rc<AnalyzedExpr>)],
    right: &[(core::SymbolId, std::rc::Rc<AnalyzedExpr>)],
    seen: &mut BTreeSet<(usize, usize)>,
) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|((a, x), (b, y))| a == b && compare(x, y, seen))
}
