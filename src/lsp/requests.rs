use super::*;

impl<W: Write> Server<W> {
    pub(super) fn hover(&self, message: &Value) -> Option<Hover> {
        let (uri, line, character) = request_position(message)?;
        let document = self.documents.get(uri)?;
        let direct_source = source_from_document(document);
        let token = token_at(&direct_source.text, line, character)?;
        if let Some(description) = operator_hover(&token.text) {
            return Some(Hover {
                contents: MarkupContent {
                    kind: "markdown",
                    value: format!("```talia\n{description}\n```"),
                },
                range: range_offsets(&direct_source, token.start, token.end),
            });
        }
        let analysis = self.analyze(uri)?;
        let source = analysis.sources.values().find(|source| source.uri == uri)?;
        let target =
            target_at(&analysis, source, &token).or_else(|| global_target(&analysis, &token))?;
        let description = hover_text(&analysis, &target)?;
        Some(Hover {
            contents: MarkupContent {
                kind: "markdown",
                value: format!("```talia\n{description}\n```"),
            },
            range: range_offsets(source, token.start, token.end),
        })
    }

    pub(super) fn definition(&self, message: &Value) -> Option<Location> {
        let (uri, line, character) = request_position(message)?;
        let analysis = self.analyze(uri)?;
        let source = analysis.sources.values().find(|source| source.uri == uri)?;
        let token = token_at(&source.text, line, character)?;
        let target =
            target_at(&analysis, source, &token).or_else(|| global_target(&analysis, &token))?;
        if let Target::Let(_, start, end, _) = &target {
            return Some(Location {
                uri: source.uri.clone(),
                range: range_offsets(source, *start, *end),
            });
        }
        let (target_source, target_token) = definition_token(&analysis, &target)?;
        Some(Location {
            uri: target_source.uri.clone(),
            range: range_offsets(target_source, target_token.start, target_token.end),
        })
    }

    pub(super) fn document_symbols(&self, message: &Value) -> Option<Vec<DocumentSymbol>> {
        let uri = document_uri(message)?;
        let document = self.documents.get(uri)?;
        let key = document.path.to_string_lossy();
        let declarations = document
            .parsed
            .get_or_init(|| parser::parse(&key, &document.text))
            .as_ref()
            .ok()?;
        let source = source_from_document(document);
        let symbols = declarations
            .iter()
            .filter_map(|declaration| {
                let token = declaration_token(declaration, &source)?;
                let detail = declaration_detail(declaration);
                let range = range_offsets(&source, token.start, token.end);
                Some(DocumentSymbol {
                    name: declaration.name.clone(),
                    detail: detail.into(),
                    kind: symbol_kind(declaration),
                    selection_range: range.clone(),
                    range,
                })
            })
            .collect::<Vec<_>>();
        Some(symbols)
    }

    pub(super) fn semantic_tokens(&self, message: &Value) -> Option<SemanticTokens> {
        let uri = document_uri(message)?;
        let analysis = self.analyze(uri)?;
        let source = analysis.sources.values().find(|source| source.uri == uri)?;
        Some(semantic_tokens_for_source(&analysis, source))
    }

    pub(super) fn code_actions(&self, message: &Value) -> Vec<CodeAction> {
        let Some(uri) = document_uri(message) else {
            return Vec::new();
        };
        let Ok((project, sources)) = self.resolve_project(uri) else {
            return Vec::new();
        };
        let Ok(renamed) = super::names_rename::project(&project) else {
            return Vec::new();
        };
        let mut changes = BTreeMap::new();
        for (key, text) in renamed {
            let Some(source) = sources.get(&key) else {
                continue;
            };
            changes.insert(
                source.uri.clone(),
                vec![TextEdit {
                    range: range_offsets(source, 0, byte_to_utf16(&source.text, source.text.len())),
                    new_text: text,
                }],
            );
        }
        if changes.is_empty() {
            Vec::new()
        } else {
            vec![CodeAction {
                title: "Rename across the project to match Talia naming rules",
                kind: "quickfix",
                edit: WorkspaceEdit { changes },
            }]
        }
    }
}
