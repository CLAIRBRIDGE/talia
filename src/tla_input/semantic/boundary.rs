use super::{
    checked::CheckedGraph,
    graph::Severity,
    source::{EdgeResolution, SourceRule},
};
use crate::tla_input::{Place, Refusal, raw::SourceSpan};

pub(crate) fn place(g: &CheckedGraph, span: &SourceSpan) -> Place {
    let Some(module) = g
        .source
        .modules
        .iter()
        .find(|m| *m.raw.file == *span.at.file && span.bytes.end <= m.raw.text.len())
    else {
        return span.at.clone();
    };
    let text = &module.raw.text[..span.bytes.start];
    let line = text.bytes().filter(|b| *b == b'\n').count() + 1;
    let start = text.rfind('\n').map_or(0, |i| i + 1);
    Place::new(&span.at.file, line, text[start..].chars().count() + 1)
}

pub(crate) fn profile_gap(g: &CheckedGraph) -> bool {
    g.source
        .edges
        .iter()
        .any(|e| e.resolution == EdgeResolution::Missing && supplied_without_source(&e.name))
}

pub(crate) fn supplied_without_source(name: &str) -> bool {
    use crate::tla_input::sources::{JAVA_ONLY, TABLE_MODULES};
    TABLE_MODULES.contains(&name) || JAVA_ONLY.contains(&name)
}

pub(crate) fn errors(g: &CheckedGraph) -> Vec<(Place, String)> {
    if profile_gap(g) {
        return Vec::new();
    }
    let source = g
        .source
        .diagnostics
        .iter()
        .filter(|d| d.rule != SourceRule::Syntax)
        .map(|d| (&d.span, missing_hint(g, d)));
    let semantic = g
        .scope
        .diagnostics
        .iter()
        .chain(&g.levels.diagnostics)
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (&d.span, d.message.clone()));
    source
        .chain(semantic)
        .map(|(span, message)| (place(g, span), message))
        .collect()
}

fn missing_hint(g: &CheckedGraph, d: &super::source::SourceDiagnostic) -> String {
    let missing = g.source.edges.iter().find(|e| {
        e.resolution == EdgeResolution::Missing
            && e.span.bytes == d.span.bytes
            && *e.span.at.file == *d.span.at.file
    });
    match missing {
        Some(e) if d.rule == SourceRule::M4 => format!(
            "{}\n(talia: {}: {})",
            d.message,
            e.name,
            crate::tla_input::sources::NOT_FOUND_HINT
        ),
        _ => d.message.clone(),
    }
}

pub(crate) fn refuse_errors(g: &CheckedGraph) -> Result<(), Refusal> {
    match errors(g).into_iter().next() {
        Some((at, message)) => Err(Refusal::parser_check(at, &message)),
        None => Ok(()),
    }
}
