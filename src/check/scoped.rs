use crate::ast::{Binder, Block, Expr, ExprKind, Pattern};

#[derive(Clone, Default)]
pub(crate) struct Bound(Vec<String>);

impl Bound {
    pub(crate) fn contains(&self, name: &str) -> bool {
        self.0.iter().any(|bound| bound == name)
    }

    pub(crate) fn mark(&self) -> usize {
        self.0.len()
    }

    pub(crate) fn release(&mut self, mark: usize) {
        self.0.truncate(mark);
    }

    pub(crate) fn bind(&mut self, name: &str) {
        if name != "_" {
            self.0.push(name.to_string());
        }
    }

    pub(crate) fn bind_pattern(&mut self, pattern: &Pattern) {
        match pattern {
            Pattern::Name(name) => {
                if !Pattern::names_constructor(name) {
                    self.bind(name);
                }
            }
            Pattern::Tuple(values) => {
                for value in values {
                    self.bind_pattern(value);
                }
            }
            Pattern::Constructor { fields, .. } => {
                for field in fields {
                    self.bind(&field.binding);
                }
            }
        }
    }

    pub(crate) fn bind_binder(&mut self, name: &str, pattern: Option<&Pattern>) {
        match pattern {
            Some(pattern) => self.bind_pattern(pattern),
            None => self.bind(name),
        }
    }
}

impl<'a> FromIterator<&'a str> for Bound {
    fn from_iter<T: IntoIterator<Item = &'a str>>(names: T) -> Self {
        let mut bound = Self::default();
        for name in names {
            bound.bind(name);
        }
        bound
    }
}

pub(crate) fn free_name<'e>(expression: &'e Expr, bound: &Bound) -> Option<&'e str> {
    match &expression.kind {
        ExprKind::Name(name) | ExprKind::Prime(name) if !bound.contains(name) => Some(name),
        _ => None,
    }
}

pub(crate) fn walk_expr(
    expression: &Expr,
    bound: &mut Bound,
    visit: &mut dyn FnMut(&Expr, &Bound) -> bool,
) {
    crate::stack::maybe_grow(|| walk_expr_inner(expression, bound, visit));
}

pub(crate) fn walk_block(
    block: &Block,
    bound: &mut Bound,
    visit: &mut dyn FnMut(&Expr, &Bound) -> bool,
) {
    let mark = bound.mark();
    for (name, value) in &block.bindings {
        walk_expr(value, bound, visit);
        bound.bind(name);
    }
    walk_expr(&block.value, bound, visit);
    bound.release(mark);
}

fn walk_binders(
    binders: &[Binder],
    bound: &mut Bound,
    visit: &mut dyn FnMut(&Expr, &Bound) -> bool,
) {
    for binder in binders {
        walk_expr(&binder.domain, bound, visit);
        bound.bind_binder(&binder.name, binder.pattern.as_ref());
    }
}

fn walk_expr_inner(
    expression: &Expr,
    bound: &mut Bound,
    visit: &mut dyn FnMut(&Expr, &Bound) -> bool,
) {
    if !visit(expression, bound) {
        return;
    }
    let mark = bound.mark();
    match &expression.kind {
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_)
        | ExprKind::Prime(_) => {}
        ExprKind::After(value)
        | ExprKind::Parenthesized(value)
        | ExprKind::Unary(_, value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => walk_expr(value, bound, visit),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            walk_expr(left, bound, visit);
            walk_expr(right, bound, visit);
        }
        ExprKind::Call(callee, arguments) => {
            walk_expr(callee, bound, visit);
            for argument in arguments {
                walk_expr(argument, bound, visit);
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                walk_expr(value, bound, visit);
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                walk_expr(copy, bound, visit);
            }
            for (_, value, _) in fields {
                walk_expr(value, bound, visit);
            }
        }
        ExprKind::Slice(value, start, stop) => {
            walk_expr(value, bound, visit);
            for limit in [start, stop].into_iter().flatten() {
                walk_expr(limit, bound, visit);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                walk_expr(spread, bound, visit);
            }
            for (key, value) in entries {
                walk_expr(key, bound, visit);
                walk_expr(value, bound, visit);
            }
        }
        ExprKind::Map { binders, value }
        | ExprKind::SetFilter {
            binders,
            predicate: value,
        }
        | ExprKind::ListFilter {
            binders,
            predicate: value,
        } => {
            walk_binders(binders, bound, visit);
            walk_block(value, bound, visit);
        }
        ExprKind::SetMap {
            binders,
            value,
            predicate,
        }
        | ExprKind::ListMap {
            binders,
            value,
            predicate,
        } => {
            walk_binders(binders, bound, visit);
            walk_expr(value, bound, visit);
            if let Some(predicate) = predicate {
                walk_block(predicate, bound, visit);
            }
        }
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            walk_expr(domain, bound, visit);
            bound.bind_binder(binder, pattern.as_ref());
            walk_block(value, bound, visit);
        }
        ExprKind::Lambda(parameters, _, body) => {
            for parameter in parameters {
                bound.bind(&parameter.name);
            }
            walk_block(body, bound, visit);
        }
        ExprKind::Temporal(_, body) => walk_block(body, bound, visit),
        ExprKind::Case(value, arms) => {
            walk_expr(value, bound, visit);
            for (pattern, arm) in arms {
                let arm_mark = bound.mark();
                bound.bind_pattern(pattern);
                walk_block(arm, bound, visit);
                bound.release(arm_mark);
            }
        }
    }
    bound.release(mark);
}

pub(crate) fn free_names(block: &Block) -> std::collections::BTreeSet<String> {
    let mut names = std::collections::BTreeSet::new();
    walk_block(block, &mut Bound::default(), &mut |part, bound| {
        if let Some(name) = free_name(part, bound) {
            names.insert(name.to_string());
        }
        true
    });
    names
}

#[cfg(test)]
mod tests {
    use super::*;

    fn free(text: &str) -> Vec<String> {
        let expression = crate::parser::parse_expression("scoped.tal", text).unwrap();
        let block = Block {
            bindings: Vec::new(),
            span: expression.span.clone(),
            value: expression,
        };
        free_names(&block).into_iter().collect()
    }

    #[test]
    fn a_binder_hides_a_name_in_its_scope_only() {
        assert_eq!(free("all go in go { go == n }"), ["go", "n"]);
        assert_eq!(free("any go in s { go == n } && go"), ["go", "n", "s"]);
        assert_eq!(free("{go in s | go == n}"), ["n", "s"]);
        assert_eq!(free("{go + k for go in s, k in 1..go | k < n}"), ["n", "s"]);
        assert_eq!(free("[go in xs | go == n]"), ["n", "xs"]);
        assert_eq!(free("[go for go in xs]"), ["xs"]);
        assert_eq!(free("{go in s |-> go + n}"), ["n", "s"]);
        assert_eq!(free("f(fn(go) { go + n })"), ["f", "n"]);
        assert_eq!(free("all (go, k) in s { go == k + n }"), ["n", "s"]);
        assert_eq!(free("all Used(go) in s { go == n }"), ["n", "s"]);
        assert_eq!(free("all (On, k) in s { On == k }"), ["On", "s"]);
        assert_eq!(free("go' == go"), ["go"]);
        assert_eq!(free("all go in s { go' == 1 }"), ["s"]);
    }
}
