use super::*;
use crate::backend::rewrites::Before;

pub(super) fn reduce(c: &mut Lowering<'_>, value: TlaId) -> TlaId {
    if !c.proofs_on() {
        return value;
    }
    let mut memberships = Vec::new();
    collect(&c.module, value, &mut memberships);
    c.begin_pass("implied-domain");
    let reduced = prune(c, value, &memberships, &mut Vec::new());
    c.end_pass_at(value, reduced);
    reduced
}

fn collect(module: &tla::Module, id: TlaId, out: &mut Vec<(TlaId, TlaId)>) {
    match &module.expressions[id.0].kind {
        tla::Kind::And(parts) => {
            for part in parts {
                collect(module, *part, out);
            }
        }
        tla::Kind::Binary(tla::Binary::In, map, set)
            if matches!(
                module.expressions[set.0].kind,
                tla::Kind::FunctionSet { .. }
            ) =>
        {
            out.push((*map, *set));
        }
        _ => {}
    }
}

fn same(module: &tla::Module, a: TlaId, b: TlaId, fuel: usize) -> bool {
    if a == b {
        return true;
    }
    if fuel == 0 {
        return false;
    }
    use tla::Kind as K;
    match (&module.expressions[a.0].kind, &module.expressions[b.0].kind) {
        (K::Name(a), K::Name(b)) => a == b,
        (K::Literal(tla::Literal::Int(a)), K::Literal(tla::Literal::Int(b))) => a == b,
        (K::Index(a, x), K::Index(b, y)) => {
            same(module, *a, *b, fuel - 1) && same(module, *x, *y, fuel - 1)
        }
        (K::Binary(a, x, y), K::Binary(b, u, v)) if a == b => {
            same(module, *x, *u, fuel - 1) && same(module, *y, *v, fuel - 1)
        }
        _ => false,
    }
}

fn function_set(
    module: &tla::Module,
    map: TlaId,
    memberships: &[(TlaId, TlaId)],
    scope: &[(SymbolId, TlaId)],
    fuel: usize,
) -> Option<TlaId> {
    if fuel == 0 {
        return None;
    }
    if let Some((_, set)) = memberships.iter().find(|(m, _)| same(module, map, *m, 64)) {
        return Some(*set);
    }
    let tla::Kind::Index(parent, key) = module.expressions[map.0].kind else {
        return None;
    };
    let tla::Kind::Name(binder) = module.expressions[key.0].kind else {
        return None;
    };
    let (_, key_domain) = scope.iter().rev().find(|(s, _)| *s == binder)?;
    let set = function_set(module, parent, memberships, scope, fuel - 1)?;
    let tla::Kind::FunctionSet { domain, range } = module.expressions[set.0].kind else {
        return None;
    };
    same(module, domain, *key_domain, 64).then_some(range)
}

fn implied_domain(
    module: &tla::Module,
    actual: TlaId,
    expected: TlaId,
    memberships: &[(TlaId, TlaId)],
    scope: &[(SymbolId, TlaId)],
) -> bool {
    let tla::Kind::Unary(tla::Unary::Domain, map) = module.expressions[actual.0].kind else {
        return false;
    };
    memberships.iter().any(|membership| {
        let Some(set) = function_set(module, map, std::slice::from_ref(membership), scope, 64)
        else {
            return false;
        };
        matches!(module.expressions[set.0].kind, tla::Kind::FunctionSet { domain, .. }
            if same(module, domain, expected, 64))
    })
}

fn witnessed_domain(module: &tla::Module, domain: TlaId, memberships: &[(TlaId, TlaId)]) -> bool {
    memberships.iter().any(|(_, set)| {
        let mut set = *set;
        while let tla::Kind::FunctionSet {
            domain: actual,
            range,
        } = module.expressions[set.0].kind
        {
            if same(module, actual, domain, 64) {
                return true;
            }
            set = range;
        }
        false
    })
}

fn prune(
    c: &mut Lowering<'_>,
    id: TlaId,
    memberships: &[(TlaId, TlaId)],
    scope: &mut Vec<(SymbolId, TlaId)>,
) -> TlaId {
    use tla::Kind as K;
    match c.module.expressions[id.0].kind.clone() {
        K::And(parts) => {
            let mut local = memberships.to_vec();
            collect(&c.module, id, &mut local);
            let mut retained = Vec::new();
            let mut pairs = Vec::new();
            let count = parts.len();
            for old in parts {
                let part = prune(c, old, &local, scope);
                if c.module.rewrites.is_some() {
                    pairs.push((old, part));
                }
                if !matches!(
                    c.module.expressions[part.0].kind,
                    K::Literal(tla::Literal::Bool(true))
                ) {
                    retained.push(part);
                }
            }
            let parts = retained;
            let folded = parts.len() != count || count < 2;
            let result = match parts.as_slice() {
                [] => c.truth(),
                [only] => *only,
                _ => c.node(K::And(parts)),
            };
            if folded {
                c.note_rewrite("fold-and", Before::Input(id.0), result, || pairs);
            }
            result
        }
        K::Quant {
            universal: true,
            binder,
            domain,
            value,
        } => {
            scope.push((binder, domain));
            let value = prune(c, value, memberships, scope);
            scope.pop();
            if matches!(
                c.module.expressions[value.0].kind,
                K::Literal(tla::Literal::Bool(true))
            ) && witnessed_domain(&c.module, domain, memberships)
            {
                c.record("implied-domain", tla::FactClass::Static, None);
                c.note_rewrite("implied-domain", Before::Input(id.0), value, Vec::new);
                value
            } else {
                c.node(K::Quant {
                    universal: true,
                    binder,
                    domain,
                    value,
                })
            }
        }
        K::Binary(tla::Binary::Equal, a, b)
            if implied_domain(&c.module, a, b, memberships, scope)
                || implied_domain(&c.module, b, a, memberships, scope) =>
        {
            c.record("implied-domain", tla::FactClass::Static, None);
            let truth = c.truth();
            c.note_rewrite("implied-domain", Before::Input(id.0), truth, Vec::new);
            truth
        }
        _ => id,
    }
}
