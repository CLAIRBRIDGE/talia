use super::*;
use crate::ast::Span;

const FORM: &str = "write unreachable(\"text\"), with the text as one string literal";

pub(super) fn build(
    pair: Pair<'_, Rule>,
    source: &Source<'_>,
    span: Span,
    end: usize,
) -> Result<Parsed> {
    let arguments = pair
        .into_inner()
        .find(|part| part.as_rule() == Rule::arguments)
        .map(|arguments| {
            arguments
                .into_inner()
                .filter(|part| part.as_rule() == Rule::expression)
                .map(|part| super::build(part, source).map(|value| value.expr))
                .collect::<Result<Vec<_>>>()
        })
        .transpose()?
        .unwrap_or_default();
    let text = match arguments.as_slice() {
        [] => return Err(span.error(format!("unreachable needs its text: {FORM}"))),
        [argument] => match &argument.unparenthesized().kind {
            ExprKind::String(text) => text.clone(),
            _ => {
                return Err(argument.span.error(format!(
                    "the text of unreachable is no string literal: {FORM}"
                )));
            }
        },
        [_, extra, ..] => {
            return Err(extra
                .span
                .error(format!("unreachable takes one text: {FORM}")));
        }
    };
    Ok(Parsed {
        expr: Expr {
            kind: ExprKind::Unreachable(text),
            span,
        },
        end,
        parenthesized: false,
    })
}
