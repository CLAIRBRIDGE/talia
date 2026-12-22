use crate::tla_input::{
    ast::{Expr, Kind},
    raw::{RawSource, SourceSpan},
};
use std::collections::HashMap;

thread_local! {
    static TREES: std::cell::RefCell<Vec<HashMap<usize, SourceSpan>>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

fn address(e: &Expr) -> usize {
    e as *const Expr as usize
}

fn known(e: &Expr) -> Option<SourceSpan> {
    TREES.with(|t| {
        t.borrow()
            .iter()
            .rev()
            .find_map(|m| m.get(&address(e)).cloned())
    })
}

pub(super) fn with_tree<R>(raw: &RawSource, root: &Expr, f: impl FnOnce() -> R) -> R {
    if known(root).is_some() {
        return f();
    }
    let mut map = HashMap::new();
    fill(raw, root, &mut map);
    TREES.with(|t| t.borrow_mut().push(map));
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            TREES.with(|t| t.borrow_mut().pop());
        }
    }
    let _pop = Pop;
    f()
}

fn fill(raw: &RawSource, e: &Expr, map: &mut HashMap<usize, SourceSpan>) -> SourceSpan {
    crate::stack::maybe_grow(|| {
        let children: Vec<_> = crate::tla_input::emit::stmt::children(e)
            .into_iter()
            .map(|child| fill(raw, child, map))
            .collect();
        let span = enclose(raw, e, &super::syntax::at(raw, &e.at), &children);
        map.insert(address(e), span.clone());
        span
    })
}

pub(super) fn syntax_span(raw: &RawSource, e: &Expr) -> SourceSpan {
    if let Some(span) = known(e) {
        return span;
    }
    fill(raw, e, &mut HashMap::new())
}

pub(super) fn enclose(
    raw: &RawSource,
    e: &Expr,
    own: &SourceSpan,
    children: &[SourceSpan],
) -> SourceSpan {
    super::cost::visit(1);
    let index = raw.index();
    let tokens = &raw.tokens;
    let mut span = own.clone();
    for child in children {
        let child = parenthesized(raw, child);
        if child.bytes.start < span.bytes.start {
            span.bytes.start = child.bytes.start;
            span.at = child.at.clone();
        }
        span.bytes.end = span.bytes.end.max(child.bytes.end);
    }
    if matches!(e.kind, Kind::Through(..))
        && let Some(selector) = super::syntax::selector_at(raw, &e.at)
    {
        span.bytes.end = span.bytes.end.max(selector.span.bytes.end);
    }
    let Some(start) = index.plain_at(tokens, &e.at) else {
        return span;
    };
    let token = |p: usize| index.plain_token(tokens, p);
    let group = match &e.kind {
        Kind::SetEnum(_)
        | Kind::SetFilter(..)
        | Kind::SetMap(..)
        | Kind::FnCons(..)
        | Kind::FnSet(..)
        | Kind::Record(_)
        | Kind::RecordSet(_)
        | Kind::Except(..)
        | Kind::Tuple(_) => Some(start),
        Kind::Name(_, args)
            if !args.is_empty() && token(start + 1).is_some_and(|t| t.token.is_op("(")) =>
        {
            Some(start + 1)
        }
        Kind::Apply(..) => children
            .first()
            .and_then(|c| index.square_from(index.plain_from(c.bytes.end))),
        _ => None,
    };
    if let Some(close) = group.and_then(|group| index.closing(group)) {
        let close = token(close).unwrap();
        span.bytes.end = span.bytes.end.max(close.span.bytes.end);
    }
    if let Some(child) = children.first() {
        let child = parenthesized(raw, child);
        let next = index.plain_from(child.bytes.end);
        match (&e.kind, token(next)) {
            (Kind::Prime(_), Some(t)) if t.token.is_op("'") => span.bytes.end = t.span.bytes.end,
            (Kind::Field(..), Some(t)) if t.token.is_op(".") => {
                if let Some(field) = token(next + 1) {
                    span.bytes.end = field.span.bytes.end;
                }
            }
            _ => {}
        }
    }
    span
}

fn parenthesized(raw: &RawSource, span: &SourceSpan) -> SourceSpan {
    let index = raw.index();
    let mut span = span.clone();
    let Some(mut start) = index.plain_starting(span.bytes.start) else {
        return span;
    };
    let Some(mut end) = index.plain_ending(span.bytes.end) else {
        return span;
    };
    let token = |p: usize| index.plain_token(&raw.tokens, p);
    while start > 0
        && token(start - 1).is_some_and(|t| t.token.is_op("("))
        && token(end + 1).is_some_and(|t| t.token.is_op(")"))
    {
        super::cost::visit(1);
        start -= 1;
        end += 1;
        let (first, last) = (token(start).unwrap(), token(end).unwrap());
        span.bytes = first.span.bytes.start..last.span.bytes.end;
        span.at = first.span.at.clone();
    }
    span
}

pub(super) fn without_outer_parentheses(raw: &RawSource, span: &SourceSpan) -> SourceSpan {
    let index = raw.index();
    let token = |p: usize| index.plain_token(&raw.tokens, p).unwrap();
    let (mut lo, mut hi) = (
        index.plain_from(span.bytes.start),
        index.plain_from(span.bytes.end),
    );
    while lo < hi && token(lo).token.is_op("(") {
        let mut depth = 0;
        let closing = (lo..hi).find(|p| {
            super::cost::visit(1);
            let t = token(*p);
            if t.token.is_op("(") {
                depth += 1;
            }
            if t.token.is_op(")") {
                depth -= 1;
            }
            depth == 0
        });
        if closing != Some(hi - 1) {
            break;
        }
        lo += 1;
        hi -= 1;
    }
    if lo < hi {
        let (first, last) = (token(lo), token(hi - 1));
        SourceSpan {
            bytes: first.span.bytes.start..last.span.bytes.end,
            at: first.span.at.clone(),
        }
    } else {
        span.clone()
    }
}
