use super::*;

impl<W: Write> Server<W> {
    pub(super) fn formatting(&self, message: &Value) -> Option<Vec<TextEdit>> {
        let document = self.documents.get(document_uri(message)?)?;
        let name = document.path.display().to_string();
        let formatted = crate::format::format_checked(&name, &document.text).ok()?;
        if formatted == document.text {
            return Some(Vec::new());
        }
        let text = &document.text;
        let last_line = text.rfind('\n').map_or(0, |at| at + 1);
        let end = Position {
            line: text.matches('\n').count(),
            character: text[last_line..].encode_utf16().count(),
        };
        Some(vec![TextEdit {
            range: Range {
                start: Position {
                    line: 0,
                    character: 0,
                },
                end,
            },
            new_text: formatted,
        }])
    }
}
