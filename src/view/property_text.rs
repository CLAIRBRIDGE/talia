use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TemporalPart {
    pub operator: String,
    pub body: Source,
}

pub(super) fn property_text(
    files: &[(&str, &str)],
    body: &Block,
    temporal: bool,
) -> (Option<Source>, Vec<TemporalPart>) {
    let mut parts = Vec::new();
    if temporal {
        for expression in body
            .bindings
            .iter()
            .map(|(_, binding)| binding)
            .chain([&body.value])
        {
            flow::walk(expression, &mut |expression| {
                if let ExprKind::Temporal(operator, inner) = &expression.kind
                    && let Some(body) = block_text(files, inner)
                {
                    parts.push(TemporalPart {
                        operator: operator.clone(),
                        body,
                    });
                }
            });
        }
    }
    (block_text(files, body), parts)
}

fn block_text(files: &[(&str, &str)], block: &Block) -> Option<Source> {
    let span = if block.bindings.is_empty() {
        &block.value.span
    } else {
        &block.span
    };
    slice(files, span)
}

fn slice(files: &[(&str, &str)], span: &Span) -> Option<Source> {
    if span.node.is_some() {
        return None;
    }
    let (_, text) = files.iter().find(|(name, _)| *name == span.file)?;
    let source = text.get(span.start..span.end)?;
    (!source.trim().is_empty()).then(|| Source {
        source: source.into(),
        span: span.clone(),
    })
}
