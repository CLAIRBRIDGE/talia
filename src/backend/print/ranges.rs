use super::*;

impl Printer<'_> {
    pub(super) fn ranges(&self) -> Vec<(String, ast::Span)> {
        if !self.module.apalache {
            return Vec::new();
        }
        let literal = |id: &Id| {
            matches!(
                self.module.expressions[id.0].kind,
                Kind::Literal(Literal::Int(_))
            )
        };
        let mut ranges = Vec::new();
        for (index, node) in self.module.expressions.iter().enumerate() {
            let Kind::Binary(Binary::Range, low, high) = &node.kind else {
                continue;
            };
            if literal(low) && literal(high) {
                continue;
            }
            let mut text = self.render(self.expr(Id(index)));
            text.retain(|character| !character.is_whitespace());
            let text = text
                .strip_prefix('(')
                .and_then(|text| text.strip_suffix(')'))
                .map(str::to_string)
                .unwrap_or(text);
            if !ranges.iter().any(|(known, place): &(String, ast::Span)| {
                known == &text
                    && (place.line, place.column) == (node.origin.line, node.origin.column)
            }) {
                ranges.push((text, node.origin.clone()));
            }
        }
        ranges
    }
}
