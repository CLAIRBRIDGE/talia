use super::source::DependencyKind;
use crate::tla_input::{
    lexer::Tok,
    raw::{RawModule, RawName, RawSource, RawUnitKind},
};

pub(super) fn dependencies(raw: &RawSource, module: &RawModule) -> Vec<(DependencyKind, RawName)> {
    let mut out: Vec<_> = module
        .extends
        .iter()
        .cloned()
        .map(|name| (DependencyKind::Extends, name))
        .collect();
    for unit in &module.units {
        let range = match &unit.kind {
            RawUnitKind::Definition(def) => def.body.tokens.clone(),
            RawUnitKind::Instance(expr) => expr.tokens.clone(),
            RawUnitKind::Assumption(statement) | RawUnitKind::Theorem(statement)
                if !statement.opaque =>
            {
                statement.body.tokens.clone()
            }
            RawUnitKind::Unparsed => unit.tokens.clone(),
            _ => continue,
        };
        let tokens: Vec<_> = raw.tokens[range]
            .iter()
            .filter(|t| t.token.comment().is_none())
            .collect();
        for pair in tokens.windows(2) {
            if pair[0].token.is_word("INSTANCE")
                && let Tok::Word(name) = &pair[1].token.tok
            {
                out.push((
                    DependencyKind::Instance,
                    RawName {
                        text: name.clone(),
                        span: pair[1].span.clone(),
                    },
                ));
            }
        }
    }
    out
}
