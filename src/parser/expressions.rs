use super::{Rule, TaliaGrammar, declarations, source::Source};
use crate::ast::{Binder, Block, Expr, ExprKind, Result};
use pest::{
    Parser,
    iterators::{Pair, Pairs},
};

mod binders;
mod collections;
mod operators;
mod terminal;
mod unreachable;
use binders::*;
#[allow(unused_imports)]
pub(super) use binders::{build_binder, build_binder_list};
use collections::*;
pub use operators::target;
use operators::*;
use terminal::*;

const KEYWORD_REFERENCES: [&str; 3] = ["state", "init", "step"];

fn is_keyword(word: &str) -> bool {
    TaliaGrammar::parse(Rule::keyword, word).is_ok_and(|mut pairs| {
        pairs
            .next()
            .is_some_and(|pair| pair.as_span().end() == word.len())
    })
}

pub struct Parsed {
    pub expr: Expr,
    pub end: usize,
    parenthesized: bool,
}

pub fn build(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Parsed> {
    crate::stack::maybe_grow(move || build_inner(pair, source))
}

fn build_inner(mut pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Parsed> {
    loop {
        match pair.as_rule() {
            Rule::expression | Rule::prefix => {
                pair = pair.into_inner().next().expect("expression child");
            }
            Rule::equivalence
            | Rule::implication
            | Rule::disjunction
            | Rule::conjunction
            | Rule::comparison
            | Rule::coalesce
            | Rule::range
            | Rule::sum
            | Rule::product
            | Rule::power => return build_binary(pair, source),
            _ => return build_terminal(pair, source),
        }
    }
}
