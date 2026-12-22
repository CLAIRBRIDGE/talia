use crate::tla_input::{
    Place,
    ast::{Binder, DefBody, Expr},
    parser::Parser,
    raw::*,
};

pub(super) fn is_instance(raw: &RawSource, e: &RawExpr) -> bool {
    raw.tokens[e.tokens.clone()]
        .iter()
        .find(|t| t.token.comment().is_none())
        .is_some_and(|t| t.token.is_word("INSTANCE"))
}
pub(super) fn definition_span(d: &RawDefinition) -> SourceSpan {
    SourceSpan {
        bytes: d.header.bytes.start..d.body.span.bytes.end,
        at: d.header.at.clone(),
    }
}
pub(super) fn at(raw: &RawSource, place: &Place) -> SourceSpan {
    raw.index()
        .token_at_column(place)
        .map(|i| raw.tokens[i].span.clone())
        .unwrap_or_else(|| SourceSpan {
            bytes: 0..0,
            at: place.clone(),
        })
}
fn tokens(
    raw: &RawSource,
    range: std::ops::Range<usize>,
    labels: &[RawLabel],
) -> Vec<crate::tla_input::lexer::Token> {
    super::cost::visit(range.len());
    raw.tokens[range]
        .iter()
        .filter(|t| {
            !labels
                .iter()
                .any(|l| l.header.bytes.contains(&t.span.bytes.start))
        })
        .map(|t| {
            let mut token = t.token.clone();
            if token.is_op("\\AA") {
                token.tok = crate::tla_input::lexer::Tok::Op("\\A".into());
            }
            if token.is_op("\\EE") {
                token.tok = crate::tla_input::lexer::Tok::Op("\\E".into());
            }
            token
        })
        .collect()
}
pub(super) fn expression(raw: &RawSource, e: &RawExpr) -> Option<Expr> {
    let mut p = Parser::new(&raw.file, tokens(raw, e.tokens.clone(), &e.labels));
    p.scope_mode = true;
    let value = p.expr().ok()?;
    (p.at == p.tokens.len()).then_some(value)
}
pub(super) fn arguments(raw: &RawSource, span: &SourceSpan) -> Option<Vec<Expr>> {
    let r = Reader::within(raw, &span.bytes);
    let expr = r.expression(0, r.sig.len());
    let mut p = Parser::new(&raw.file, tokens(raw, expr.tokens, &expr.labels));
    p.scope_mode = true;
    p.expect_op("(").ok()?;
    let args = p.list_until(")").ok()?;
    (p.at == p.tokens.len()).then_some(args)
}
pub(super) fn function(raw: &RawSource, d: &RawDefinition) -> Option<(Vec<Binder>, Expr)> {
    let start = raw
        .tokens
        .partition_point(|t| t.span.bytes.start < d.header.bytes.start);
    super::cost::visit(1);
    (raw.tokens.get(start)?.span.bytes.start == d.header.bytes.start).then_some(())?;
    let mut p = Parser::new(
        &raw.file,
        tokens(raw, start..d.body.tokens.end, &definition_labels(raw, d)),
    );
    p.scope_mode = true;
    match p.definition(false).ok()?.body {
        DefBody::Function(binders, body) => Some((binders, body)),
        _ => None,
    }
}
pub(super) fn let_units(raw: &RawSource, place: &Place) -> Option<(Vec<RawUnit>, RawExpr)> {
    let r = Reader::new(raw);
    let token = raw.index().token_at(&raw.tokens, place)?;
    let start = r.sig.partition_point(|i| *i < token);
    (r.sig.get(start) == Some(&token)).then_some(())?;
    if !r.word(start, "LET") {
        return None;
    }
    let (_, units, body, end) = raw.syntax.lets.iter().find(|(at, _, _, _)| *at == start)?;
    Some((
        units.iter().map(|u| r.parsed_unit(u)).collect(),
        r.expression(*body, *end),
    ))
}
pub(super) fn binding_name(raw: &RawSource, place: &Place, name: &str) -> SourceSpan {
    let start = raw.index().token_at(&raw.tokens, place);
    let Some(start) = start else {
        return at(raw, place);
    };
    if raw.tokens[start].token.is_op("\\in") {
        return raw.tokens[..start]
            .iter()
            .rev()
            .find(|t| t.token.is_word(name))
            .map(|t| t.span.clone())
            .unwrap_or_else(|| at(raw, place));
    }
    raw.tokens[start..]
        .iter()
        .take_while(|t| !t.token.is_op(":") && !t.token.is_op("\\in"))
        .find(|t| t.token.is_word(name))
        .map(|t| t.span.clone())
        .unwrap_or_else(|| at(raw, place))
}

pub(super) fn canonical(name: &str) -> &str {
    match name {
        "\\leq" | "=<" => "<=",
        "\\geq" => ">=",
        "\\neq" | "/=" => "#",
        "\\lnot" | "\\neg" => "~",
        "\\land" => "/\\",
        "\\lor" => "\\/",
        "\\equiv" => "<=>",
        "\\intersect" => "\\cap",
        "\\union" => "\\cup",
        "\\times" => "\\X",
        "\\oplus" => "(+)",
        "\\ominus" => "(-)",
        "\\odot" => "(.)",
        "\\oslash" => "(/)",
        "\\otimes" => "(\\X)",
        "\\circ" => "\\o",
        _ => name,
    }
}

pub(super) fn spelling(name: &str) -> &str {
    match name {
        "~" | "\\neg" => "\\lnot",
        "/\\" => "\\land",
        "\\/" => "\\lor",
        "<=>" => "\\equiv",
        "#" => "/=",
        "<=" | "=<" => "\\leq",
        ">=" => "\\geq",
        "\\X" => "\\times",
        "\\cap" => "\\intersect",
        "\\cup" => "\\union",
        "(+)" => "\\oplus",
        "(-)" => "\\ominus",
        "(.)" => "\\odot",
        "(/)" => "\\oslash",
        "(\\X)" => "\\otimes",
        "\\circ" => "\\o",
        _ => name,
    }
}

pub(super) fn selector_at(raw: &RawSource, place: &Place) -> Option<RawSelector> {
    super::cost::visit(1);
    let selectors = raw.selectors.get_or_init(|| {
        let mut map = std::collections::HashMap::new();
        for u in raw.modules.first().map_or(&[][..], |m| &m.units[..]) {
            let e = match &u.kind {
                RawUnitKind::Definition(d) => &d.body,
                RawUnitKind::Assumption(s) | RawUnitKind::Theorem(s) => &s.body,
                RawUnitKind::Instance(e) => e,
                _ => continue,
            };
            for s in &e.selectors {
                super::cost::visit(1);
                map.entry((s.base.span.at.line, s.base.span.at.col))
                    .or_insert_with(|| s.clone());
            }
        }
        map
    });
    selectors
        .get(&(place.line, place.col))
        .filter(|s| s.base.span.at == *place)
        .cloned()
}

pub(super) fn definition_labels(raw: &RawSource, def: &RawDefinition) -> Vec<RawLabel> {
    let r = Reader::within(raw, &def.header.bytes);
    let mut labels = r.expression(0, r.sig.len()).labels;
    labels.extend(def.body.labels.clone());
    labels
}

impl Parser {
    pub(crate) fn scope_operator_argument(&mut self) -> Option<Expr> {
        if !self.scope_mode {
            return None;
        }
        let token = self.peek()?.clone();
        let name = match &token.tok {
            crate::tla_input::lexer::Tok::Op(s) | crate::tla_input::lexer::Tok::Word(s) => s,
            _ => return None,
        };
        let dotted_minus = name == "-" && self.peek_at(1).is_some_and(|t| t.is_op("."));
        let width = if dotted_minus { 2 } else { 1 };
        if !self
            .peek_at(width)
            .is_some_and(|t| t.is_op(",") || t.is_op(")"))
        {
            return None;
        }
        if crate::tla_input::ops::infix(name).is_none()
            && crate::tla_input::ops::prefix(name).is_none()
            && !matches!(name.as_str(), "^+" | "^*" | "^#")
        {
            return None;
        }
        self.at += width;
        Some(Expr::new(
            crate::tla_input::ast::Kind::OpArg(if dotted_minus {
                "-.".into()
            } else {
                name.clone()
            }),
            token.place(&self.file),
        ))
    }
}
