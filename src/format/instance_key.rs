use crate::ast::{Binder, Block, Expr, ExprKind, Span, TypeSyntax};

pub(super) fn instance_key(value: &Expr) -> String {
    let mut value = value.clone();
    crate::stack::grow(|| {
        drop_parentheses(&mut value);
        crate::modules::source_spans::expr(&mut value, &mut |span| *span = no_position());
        crate::check::expression_key(&value)
    })
}

fn no_position() -> Span {
    Span {
        file: String::new(),
        line: 0,
        column: 0,
        start: 0,
        end: 0,
        node: None,
    }
}

fn drop_parentheses(value: &mut Expr) {
    crate::stack::maybe_grow(|| drop_parentheses_inner(value));
}

fn drop_parentheses_inner(value: &mut Expr) {
    while let ExprKind::Parenthesized(inner) = &mut value.kind {
        let kind = std::mem::replace(&mut inner.kind, ExprKind::Bool(false));
        value.kind = kind;
    }
    match &mut value.kind {
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_)
        | ExprKind::Prime(_) => {}
        ExprKind::Parenthesized(inner)
        | ExprKind::After(inner)
        | ExprKind::Unary(_, inner)
        | ExprKind::Member(inner, _)
        | ExprKind::Position(inner, _) => drop_parentheses(inner),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            drop_parentheses(left);
            drop_parentheses(right);
        }
        ExprKind::Call(callee, arguments) => {
            drop_parentheses(callee);
            arguments.iter_mut().for_each(drop_parentheses);
        }
        ExprKind::Tuple(values) => values.iter_mut().for_each(drop_parentheses),
        ExprKind::Record { copy, fields, .. } => {
            copy.iter_mut().for_each(|copy| drop_parentheses(copy));
            fields
                .iter_mut()
                .for_each(|(_, value, _)| drop_parentheses(value));
        }
        ExprKind::Slice(inner, start, stop) => {
            drop_parentheses(inner);
            start
                .iter_mut()
                .chain(stop.iter_mut())
                .for_each(|bound| drop_parentheses(bound));
        }
        ExprKind::MapLiteral { spread, entries } => {
            spread
                .iter_mut()
                .for_each(|spread| drop_parentheses(spread));
            for (key, value) in entries {
                drop_parentheses(key);
                drop_parentheses(value);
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
            binder_domains(binders);
            block(value);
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
            binder_domains(binders);
            drop_parentheses(value);
            predicate.iter_mut().for_each(|predicate| block(predicate));
        }
        ExprKind::Quant { domain, value, .. } => {
            drop_parentheses(domain);
            block(value);
        }
        ExprKind::Lambda(parameters, result, body) => {
            parameters
                .iter_mut()
                .filter_map(|parameter| parameter.annotation.as_mut())
                .chain(result.iter_mut())
                .for_each(type_ranges);
            block(body);
        }
        ExprKind::Case(inner, arms) => {
            drop_parentheses(inner);
            arms.iter_mut().for_each(|(_, arm)| block(arm));
        }
        ExprKind::Temporal(_, body) => block(body),
    }
}

fn binder_domains(binders: &mut [Binder]) {
    binders
        .iter_mut()
        .for_each(|binder| drop_parentheses(&mut binder.domain));
}

fn block(block: &mut Block) {
    block
        .bindings
        .iter_mut()
        .for_each(|(_, value)| drop_parentheses(value));
    drop_parentheses(&mut block.value);
}

fn type_ranges(annotation: &mut TypeSyntax) {
    if let Some(range) = &mut annotation.range {
        drop_parentheses(&mut range.0);
        drop_parentheses(&mut range.1);
    }
    annotation.args.iter_mut().for_each(type_ranges);
}
