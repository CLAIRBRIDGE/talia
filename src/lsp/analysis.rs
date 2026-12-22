use super::*;

pub(super) fn source_from_document(document: &Document) -> SourceFile {
    SourceFile {
        index: Default::default(),
        uri: document.uri.clone(),
        key: document.path.to_string_lossy().into_owned(),
        text: document.text.clone(),
    }
}

pub(super) fn synthetic_diagnostic(file: &str, message: impl Into<String>) -> ast::Diagnostic {
    Span {
        file: file.into(),
        line: 1,
        column: 1,
        start: 0,
        end: 0,
        node: None,
    }
    .error(message)
}

pub(super) fn diagnostic_json(
    error: &ast::Diagnostic,
    source: &SourceFile,
    declarations: &[Decl],
    sources: &BTreeMap<String, SourceFile>,
) -> Diagnostic {
    Diagnostic {
        range: range_span(source, &error.span),
        severity: 1,
        source: "talia",
        message: error.message.clone(),
        related_information: related_information(error, declarations, sources),
    }
}

pub(super) fn related_information(
    error: &ast::Diagnostic,
    declarations: &[Decl],
    sources: &BTreeMap<String, SourceFile>,
) -> Vec<Related> {
    let Some(name) = error
        .message
        .strip_prefix("duplicate declaration ")
        .map(|value| value.split(';').next().unwrap().trim())
    else {
        return Vec::new();
    };
    let first = declarations.iter().find(|declaration| {
        sources
            .get(&declaration.span.file)
            .and_then(|source| declaration_token(declaration, source))
            .is_some_and(|token| token.text == name)
    });
    if first.is_none() {
        return related_location_from_message(error, name);
    }
    let first = first.unwrap();
    if first.span == error.span {
        return Vec::new();
    }
    let Some(source) = sources.get(&first.span.file) else {
        return Vec::new();
    };
    let token = declaration_token(first, source);
    let range = match token {
        Some(token) => range_offsets(source, token.start, token.end),
        None => range_span(source, &first.span),
    };
    vec![Related {
        location: RelatedLocation {
            uri: source.uri.clone(),
            range,
        },
        message: format!("{name} first declared here"),
    }]
}

pub(super) fn related_location_from_message(error: &ast::Diagnostic, name: &str) -> Vec<Related> {
    let Some(location) = error.message.split("first declared at ").nth(1) else {
        return Vec::new();
    };
    let mut parts = location.rsplitn(3, ':');
    let (Some(column), Some(line), Some(file)) = (parts.next(), parts.next(), parts.next()) else {
        return Vec::new();
    };
    let (Ok(column), Ok(line)) = (column.parse::<usize>(), line.parse::<usize>()) else {
        return Vec::new();
    };
    let Ok(text) = fs::read_to_string(file) else {
        return Vec::new();
    };
    let source = SourceFile {
        index: Default::default(),
        uri: path_to_uri(Path::new(file)),
        key: file.into(),
        text,
    };
    let index = TextIndex::new(&source.text);
    let line_index = line.saturating_sub(1);
    let authored_column = source
        .text
        .lines()
        .nth(line_index)
        .and_then(|line| line.find(name).map(|at| line[..at].encode_utf16().count()))
        .unwrap_or_else(|| column.saturating_sub(1));
    let start = index.offset(line_index, authored_column);
    let Some(start) = start else {
        return Vec::new();
    };
    let range = range_offsets(&source, start, start + name.encode_utf16().count());
    vec![Related {
        location: RelatedLocation {
            uri: source.uri,
            range,
        },
        message: format!("{name} first declared here"),
    }]
}
