use crate::tla_input::{
    ast::{Expr, Kind},
    lexer::Tok,
    raw::*,
};

pub(super) fn substitutions(raw: &RawSource, expr: &RawExpr) -> Vec<(RawName, RawExpr)> {
    let r = Reader::new(raw);
    raw.syntax
        .actuals
        .iter()
        .filter(|a| expr.tokens.contains(&r.sig[a.name]))
        .filter(|a| {
            !raw.syntax.actuals.iter().any(|outer| {
                outer.tokens.contains(&a.name) && expr.tokens.contains(&r.sig[outer.name])
            })
        })
        .map(|a| {
            (
                r.name(a.name, a.name + 1),
                r.expression(a.tokens.start, a.tokens.end),
            )
        })
        .collect()
}

pub(super) fn actual_expression(raw: &RawSource, e: &RawExpr) -> Option<Expr> {
    let tokens: Vec<_> = raw.tokens[e.tokens.clone()]
        .iter()
        .filter(|t| t.token.comment().is_none())
        .collect();
    if tokens.len() == 1
        && let Tok::Op(name) = &tokens[0].token.tok
    {
        return Some(Expr::new(
            Kind::OpArg(name.clone()),
            tokens[0].span.at.clone(),
        ));
    }
    if tokens.len() == 2 && tokens[0].token.is_op("-") && tokens[1].token.is_op(".") {
        return Some(Expr::new(
            Kind::OpArg("-.".into()),
            tokens[0].span.at.clone(),
        ));
    }
    super::syntax::expression(raw, e)
}
