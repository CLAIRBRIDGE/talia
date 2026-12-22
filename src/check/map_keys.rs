use super::spec::{ConstantEnv, ConstantEvaluator, ConstantValue, constant_value};
use super::*;

pub(crate) fn repeated_key_message(file: &str, line: usize, column: usize) -> String {
    format!("map literal repeats a key; first key at {file}:{line}:{column}")
}

pub(super) struct LiteralKeys {
    keys: Vec<Expr>,
    locals: Vec<String>,
}

impl Checker<'_> {
    pub(super) fn record_map_literal(
        &mut self,
        literal: &Expr,
        entries: &[(Expr, Expr)],
        env: &Env,
    ) {
        if entries.len() < 2 || self.map_literals.contains_key(&literal.span) {
            return;
        }
        let keys = entries.iter().map(|(key, _)| key.clone()).collect();
        let locals = env.iter().map(|(name, _)| name.clone()).collect();
        self.map_literals
            .insert(literal.span.clone(), LiteralKeys { keys, locals });
    }
}

pub(super) fn key_spans(literals: &BTreeMap<Span, LiteralKeys>) -> BTreeMap<Span, Vec<Span>> {
    literals
        .iter()
        .map(|(span, literal)| {
            let keys = literal.keys.iter().map(|key| key.span.clone()).collect();
            (span.clone(), keys)
        })
        .collect()
}

pub(super) fn validate(model: &Checked, literals: &BTreeMap<Span, LiteralKeys>) -> Result<()> {
    let evaluator = ConstantEvaluator::new(model);
    for literal in literals.values() {
        let environment: ConstantEnv = literal
            .locals
            .iter()
            .map(|name| (name.clone(), None))
            .collect();
        let mut seen: Vec<(Option<ConstantValue>, &Expr)> = Vec::new();
        for key in &literal.keys {
            let value = constant_value(key, &evaluator, &environment, &mut BTreeSet::new()).ok();
            let repeated = seen.iter().find(|(earlier, first)| {
                (value.is_some() && *earlier == value) || same_key(first, key)
            });
            if let Some((_, first)) = repeated {
                let first = &first.span;
                return Err(key.span.error(repeated_key_message(
                    &first.file,
                    first.line,
                    first.column,
                )));
            }
            seen.push((value, key));
        }
    }
    Ok(())
}

pub(super) fn same_key(a: &Expr, b: &Expr) -> bool {
    use ExprKind as K;
    let all =
        |a: &[Expr], b: &[Expr]| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same_key(a, b));
    let optional = |a: &Option<Box<Expr>>, b: &Option<Box<Expr>>| match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => same_key(a, b),
        _ => false,
    };
    match (&a.kind, &b.kind) {
        (K::Parenthesized(a), _) => same_key(a, b),
        (_, K::Parenthesized(b)) => same_key(a, b),
        (K::Int(x), K::Int(y)) | (K::String(x), K::String(y)) => x == y,
        (K::Name(x), K::Name(y)) => x == y && !x.starts_with('$'),
        (K::Bool(x), K::Bool(y)) => x == y,
        (K::Unary(o, x), K::Unary(p, y)) => o == p && same_key(x, y),
        (K::Binary(o, x, u), K::Binary(p, y, v)) => o == p && same_key(x, y) && same_key(u, v),
        (K::Call(f, x), K::Call(g, y)) => same_key(f, g) && all(x, y),
        (K::Tuple(x), K::Tuple(y)) => all(x, y),
        (K::Member(x, f), K::Member(y, g)) => f == g && same_key(x, y),
        (K::Position(x, i), K::Position(y, j)) => i == j && same_key(x, y),
        (K::Index(x, u), K::Index(y, v)) => same_key(x, y) && same_key(u, v),
        (K::Slice(x, l, h), K::Slice(y, m, k)) => {
            same_key(x, y) && optional(l, m) && optional(h, k)
        }
        (
            K::Record {
                constructor: c,
                copy: x,
                fields: f,
            },
            K::Record {
                constructor: d,
                copy: y,
                fields: g,
            },
        ) => {
            c == d
                && optional(x, y)
                && f.len() == g.len()
                && f.iter().all(|(name, x, _)| {
                    g.iter()
                        .any(|(other, y, _)| name == other && same_key(x, y))
                })
        }
        (
            K::MapLiteral {
                spread: x,
                entries: f,
            },
            K::MapLiteral {
                spread: y,
                entries: g,
            },
        ) => {
            optional(x, y)
                && f.len() == g.len()
                && f.iter()
                    .zip(g)
                    .all(|(f, g)| same_key(&f.0, &g.0) && same_key(&f.1, &g.1))
        }
        _ => false,
    }
}
