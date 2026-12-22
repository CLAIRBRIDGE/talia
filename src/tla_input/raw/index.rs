use super::{RawSource, RawToken};
use crate::tla_input::Place;
use std::collections::HashMap;

const OPEN: [(&str, &str); 4] = [("(", ")"), ("[", "]"), ("{", "}"), ("<<", ">>")];

#[derive(Clone, Debug)]
pub(crate) struct RawIndex {
    by_place: HashMap<(usize, usize), usize>,
    pub(crate) plain: Vec<usize>,
    plain_of: Vec<usize>,
    starts: Vec<usize>,
    ends: Vec<usize>,
    closes: Vec<Option<usize>>,
    squares: Vec<Option<usize>>,
    pub(crate) reader: Vec<usize>,
}

impl RawIndex {
    pub(crate) fn new(source: &RawSource) -> Self {
        crate::tla_input::semantic::cost::visit(source.tokens.len());
        let tokens = &source.tokens;
        let mut by_place = HashMap::with_capacity(tokens.len());
        let mut plain = Vec::new();
        let mut plain_of = vec![usize::MAX; tokens.len()];
        for (i, t) in tokens.iter().enumerate() {
            by_place.entry((t.span.at.line, t.span.at.col)).or_insert(i);
            if t.token.comment().is_none() {
                plain_of[i] = plain.len();
                plain.push(i);
            }
        }
        let starts = plain.iter().map(|i| tokens[*i].span.bytes.start).collect();
        let ends = plain.iter().map(|i| tokens[*i].span.bytes.end).collect();
        let is = |p: usize, op: &str| tokens[plain[p]].token.is_op(op);
        let mut close_of = vec![None; plain.len()];
        let mut stack: Vec<(usize, &str)> = Vec::new();
        for p in 0..plain.len() {
            if let Some((_, close)) = OPEN.iter().find(|(open, _)| is(p, open)) {
                stack.push((p, close));
            } else if stack.last().is_some_and(|(_, close)| is(p, close)) {
                let (open, _) = stack.pop().unwrap();
                close_of[open] = Some(p);
            }
        }
        let mut closes = vec![None; plain.len()];
        let mut squares = vec![None; plain.len()];
        let (mut opener, mut square) = (None, None);
        for p in (0..plain.len()).rev() {
            if OPEN.iter().any(|(open, _)| is(p, open)) {
                opener = Some(p);
            }
            if is(p, "[") {
                square = Some(p);
            }
            closes[p] = opener.and_then(|o| close_of[o]);
            squares[p] = square;
        }
        let lexed: Vec<_> = tokens.iter().map(|t| t.token.clone()).collect();
        let reader = (0..tokens.len())
            .filter(|i| {
                tokens[*i].token.comment().is_none() || crate::tla_input::cast::is_cast(&lexed, *i)
            })
            .collect();
        Self {
            by_place,
            plain,
            plain_of,
            starts,
            ends,
            closes,
            squares,
            reader,
        }
    }

    pub(crate) fn token_at(&self, tokens: &[RawToken], place: &Place) -> Option<usize> {
        crate::tla_input::semantic::cost::visit(1);
        self.by_place
            .get(&(place.line, place.col))
            .copied()
            .filter(|i| tokens[*i].span.at == *place)
    }

    pub(crate) fn token_at_column(&self, place: &Place) -> Option<usize> {
        crate::tla_input::semantic::cost::visit(1);
        self.by_place.get(&(place.line, place.col)).copied()
    }

    pub(crate) fn plain_at(&self, tokens: &[RawToken], place: &Place) -> Option<usize> {
        self.token_at(tokens, place)
            .map(|i| self.plain_of[i])
            .filter(|p| *p != usize::MAX)
    }

    pub(crate) fn plain_from(&self, byte: usize) -> usize {
        crate::tla_input::semantic::cost::visit(1);
        self.starts.partition_point(|s| *s < byte)
    }

    pub(crate) fn plain_starting(&self, byte: usize) -> Option<usize> {
        let p = self.plain_from(byte);
        (self.starts.get(p) == Some(&byte)).then_some(p)
    }

    pub(crate) fn plain_ending(&self, byte: usize) -> Option<usize> {
        crate::tla_input::semantic::cost::visit(1);
        let p = self.ends.partition_point(|e| *e < byte);
        (self.ends.get(p) == Some(&byte)).then_some(p)
    }

    pub(crate) fn closing(&self, p: usize) -> Option<usize> {
        crate::tla_input::semantic::cost::visit(1);
        self.closes.get(p).copied().flatten()
    }

    pub(crate) fn square_from(&self, p: usize) -> Option<usize> {
        crate::tla_input::semantic::cost::visit(1);
        self.squares.get(p).copied().flatten()
    }

    pub(crate) fn plain_token<'a>(&self, tokens: &'a [RawToken], p: usize) -> Option<&'a RawToken> {
        self.plain.get(p).map(|i| &tokens[*i])
    }

    pub(crate) fn plain_within<'a>(
        &self,
        tokens: &'a [RawToken],
        bytes: &std::ops::Range<usize>,
    ) -> Vec<&'a RawToken> {
        let (lo, hi) = (self.plain_from(bytes.start), self.plain_from(bytes.end));
        let hi = hi.max(lo);
        crate::tla_input::semantic::cost::visit(hi - lo);
        self.plain[lo..hi].iter().map(|i| &tokens[*i]).collect()
    }

    pub(crate) fn reader_within(
        &self,
        tokens: &[RawToken],
        bytes: &std::ops::Range<usize>,
    ) -> std::ops::Range<usize> {
        crate::tla_input::semantic::cost::visit(1);
        let start = |i: &usize| tokens[*i].span.bytes.start;
        let lo = self.reader.partition_point(|i| start(i) < bytes.start);
        let hi = self.reader.partition_point(|i| start(i) < bytes.end);
        lo..hi.max(lo)
    }
}
