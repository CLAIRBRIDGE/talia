use super::*;

pub(super) fn semantic_tokens_for_source(
    analysis: &Analysis,
    source: &SourceFile,
) -> SemanticTokens {
    let mut absolute_byte = 0;
    let mut encoded = Vec::new();
    let mut previous_line = 0usize;
    let mut previous_start = 0usize;
    for (line_number, line) in source.text.split_inclusive('\n').enumerate() {
        let bytes = line.as_bytes();
        let process_words = process_header_words(line);
        let mut byte = 0;
        while byte < bytes.len() {
            if bytes[byte] == b'\n' || bytes[byte] == b'\r' || bytes[byte].is_ascii_whitespace() {
                byte += 1;
                continue;
            }
            let (end, kind) = if bytes[byte] == b'#' {
                (line.trim_end_matches(['\r', '\n']).len(), 10u32)
            } else if bytes[byte] == b'"' {
                let mut end = byte + 1;
                while end < bytes.len() {
                    if bytes[end] == b'\\' {
                        end = (end + 2).min(bytes.len());
                    } else {
                        let closing = bytes[end] == b'"';
                        end += 1;
                        if closing {
                            break;
                        }
                    }
                }
                (end, 9u32)
            } else if bytes[byte].is_ascii_digit() {
                let mut end = byte + 1;
                while end < bytes.len() && bytes[end].is_ascii_digit() {
                    end += 1;
                }
                (end, 8u32)
            } else if bytes[byte].is_ascii_alphabetic() || bytes[byte] == b'_' {
                let mut end = byte + 1;
                while end < bytes.len()
                    && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_')
                {
                    end += 1;
                }
                let text = &line[byte..end];
                let start = source.index().units(absolute_byte + byte);
                let finish = source.index().units(absolute_byte + end);
                let token = Token {
                    text: text.into(),
                    start,
                    end: finish,
                };
                let kind = if LANGUAGE_KEYWORDS.contains(&text) || process_words.contains(&byte) {
                    0
                } else {
                    target_at(analysis, source, &token)
                        .or_else(|| global_target(analysis, &token))
                        .map_or(5, |target| semantic_target_kind(analysis, &target))
                };
                (end, kind)
            } else {
                let length = line[byte..].chars().next().unwrap().len_utf8();
                byte += length;
                continue;
            };
            let start =
                source.index().units(absolute_byte + byte) - source.index().units(absolute_byte);
            let length = source.index().units(absolute_byte + end)
                - source.index().units(absolute_byte + byte);
            let delta_line = line_number - previous_line;
            let delta_start = if delta_line == 0 {
                start - previous_start
            } else {
                start
            };
            encoded.extend([
                delta_line as u32,
                delta_start as u32,
                length as u32,
                kind,
                0,
            ]);
            previous_line = line_number;
            previous_start = start;
            byte = end;
        }
        absolute_byte += line.len();
    }
    SemanticTokens { data: encoded }
}

fn process_header_words(line: &str) -> Vec<usize> {
    let code = line.split('#').next().unwrap_or_default();
    let indent = code.len() - code.trim_start().len();
    let mut offset = indent;
    let mut rest = &code[indent..];
    if let Some(after) = rest.strip_prefix("pub ") {
        let trimmed = after.trim_start();
        offset += rest.len() - trimmed.len();
        rest = trimmed;
    }
    let Some(after) = rest.strip_prefix("process") else {
        return Vec::new();
    };
    if !after.starts_with([' ', '\t'])
        || !after
            .trim_start()
            .starts_with(|character: char| character.is_ascii_alphabetic() || character == '_')
    {
        return Vec::new();
    }
    let mut words = vec![offset];
    let mut depth = 0usize;
    let bytes = code.as_bytes();
    let mut index = offset + "process".len();
    while index < bytes.len() {
        match bytes[index] {
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth = depth.saturating_sub(1),
            b'{' if depth == 0 => break,
            byte if byte.is_ascii_alphabetic() || byte == b'_' => {
                let start = index;
                while index < bytes.len() && is_word(bytes[index]) {
                    index += 1;
                }
                if depth == 0 && matches!(&code[start..index], "tracks" | "start") {
                    words.push(start);
                }
                continue;
            }
            _ => {}
        }
        index += 1;
    }
    words
}

pub(super) fn semantic_target_kind(analysis: &Analysis, target: &Target) -> u32 {
    match target {
        Target::Constructor(..) => 3,
        Target::Field(..) => 6,
        Target::Let(..) => 5,
        Target::Symbol(symbol) => {
            let info = analysis.model.symbol(*symbol);
            if info.kind == SymbolKind::Local {
                return 4;
            }
            source_declaration(analysis, info).map_or(5, |declaration| match declaration.kind {
                DeclKind::Enum(_) | DeclKind::Record { .. } | DeclKind::Message(_) => 2,
                DeclKind::Param(_) => 4,
                DeclKind::Fn(..)
                | DeclKind::Action(..)
                | DeclKind::Branch(..)
                | DeclKind::Update(..) => 7,
                DeclKind::Property(..) => 6,
                DeclKind::Spec { .. } | DeclKind::Scenario { .. } => 1,
                _ => 5,
            })
        }
    }
}

pub(super) fn declaration_token(declaration: &Decl, source: &SourceFile) -> Option<Token> {
    if matches!(declaration.kind, DeclKind::Init(_) | DeclKind::Step(_)) {
        return Some(Token {
            text: declaration.name.clone(),
            start: declaration.span.start,
            end: declaration.span.end,
        });
    }
    let authored_file = declaration
        .name_span
        .file
        .split_once('[')
        .map_or(declaration.name_span.file.as_str(), |(authored, _)| {
            authored
        });
    if (authored_file == source.key
        || source.key.ends_with(&format!("/{authored_file}"))
        || source.key.ends_with(&format!("\\{authored_file}")))
        && declaration.name_span.end <= source.text.len()
    {
        let start = source.index().byte(declaration.name_span.start);
        let end = source.index().byte(declaration.name_span.end);
        return Some(Token {
            text: source.text[start..end].into(),
            start: declaration.name_span.start,
            end: declaration.name_span.end,
        });
    }
    let start = source.index().byte(declaration.span.end);
    let bytes = source.text.as_bytes();
    let start = (start..bytes.len()).find(|offset| is_word(bytes[*offset]))?;
    let end = (start..bytes.len())
        .find(|offset| !is_word(bytes[*offset]))
        .unwrap_or(bytes.len());
    Some(Token {
        text: source.text[start..end].into(),
        start: source.index().units(start),
        end: source.index().units(end),
    })
}

pub(super) fn declaration_detail(declaration: &Decl) -> &'static str {
    match &declaration.kind {
        DeclKind::Enum(_) => "enum",
        DeclKind::Record { .. } | DeclKind::Message(_) => "record",
        DeclKind::Param(_) => "parameter",
        DeclKind::Const(..) => "constant",
        DeclKind::Derived(_) => "derived value",
        DeclKind::State { .. } => "state",
        DeclKind::Init(_) => "initializer",
        DeclKind::Fn(..) => "function",
        DeclKind::Action(..) => "action",
        DeclKind::Branch(..) => "branch",
        DeclKind::Update(..) => "update",
        DeclKind::Step(_) => "step",
        DeclKind::Property(kind, _) => match kind.as_str() {
            "invariant" => "invariant",
            "temporal" => "temporal property",
            _ => "reachability property",
        },
        DeclKind::Assume(_) => "assumption",
        DeclKind::Spec { .. } => "specification",
        DeclKind::Scenario { .. } => "scenario",
    }
}

pub(super) fn symbol_kind(declaration: &Decl) -> u8 {
    match declaration.kind {
        DeclKind::Enum(_) | DeclKind::Record { .. } | DeclKind::Message(_) => 10,
        DeclKind::Fn(..) => 12,
        DeclKind::Const(..) | DeclKind::Derived(_) => 14,
        DeclKind::State { .. } | DeclKind::Param(_) => 13,
        DeclKind::Property(..) => 7,
        DeclKind::Spec { .. } => 3,
        DeclKind::Scenario { .. } => 19,
        _ => 6,
    }
}
