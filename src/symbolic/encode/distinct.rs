use super::*;

pub(super) struct FirstItems {
    bindings: Vec<(String, String)>,
    pub(super) conditions: Vec<String>,
}

impl FirstItems {
    pub(super) fn wrap(&self, body: &str) -> String {
        let_chain(&self.bindings, body)
    }

    pub(super) fn count(&self) -> String {
        let terms = self
            .conditions
            .iter()
            .filter(|condition| *condition != "false")
            .map(|condition| format!("(ite {condition} 1 0)"))
            .collect::<Vec<_>>();
        match terms.as_slice() {
            [] => "0".into(),
            [term] => term.clone(),
            _ => format!("(+ {})", terms.join(" ")),
        }
    }
}

fn scalar_literal(text: &str) -> bool {
    let digits = text
        .strip_prefix("(- ")
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or(text);
    (!digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()))
        || text == "true"
        || text == "false"
        || (is_atom(text) && (text.starts_with("E_") || text.starts_with("R_")))
}

impl Encoder<'_> {
    pub(super) fn first_items(
        &self,
        name: &str,
        element: &ValueType,
        items: &[(String, String)],
    ) -> Result<FirstItems, String> {
        let mut first: BTreeMap<&str, usize> = BTreeMap::new();
        let mut any: Vec<Vec<&str>> = Vec::new();
        for (index, (value, condition)) in items.iter().enumerate() {
            let slot = *first.entry(value.as_str()).or_insert(index);
            any.resize(any.len().max(slot + 1), Vec::new());
            any[slot].push(condition.as_str());
        }
        if first.keys().all(|text| scalar_literal(text)) {
            let conditions = (0..items.len())
                .map(|index| match any.get(index) {
                    Some(conditions) if !conditions.is_empty() => {
                        or(&conditions.iter().map(|c| c.to_string()).collect::<Vec<_>>())
                    }
                    _ => "false".into(),
                })
                .collect();
            return Ok(FirstItems {
                bindings: Vec::new(),
                conditions,
            });
        }
        let empty = format!(
            "((as const (Array {} Bool)) false)",
            self.cached_sort(element)?
        );
        let mut bindings = vec![(format!("{name}_seen_0"), empty)];
        let mut conditions = Vec::new();
        for (index, (value, condition)) in items.iter().enumerate() {
            let seen = format!("{name}_seen_{index}");
            conditions.push(format!("(and {condition} (not (select {seen} {value})))"));
            bindings.push((
                format!("{name}_seen_{}", index + 1),
                format!("(store {seen} {value} (or (select {seen} {value}) {condition}))"),
            ));
        }
        Ok(FirstItems {
            bindings,
            conditions,
        })
    }
}

impl Encoder<'_> {
    pub(super) fn repeated_key_sites(
        &mut self,
        earlier: &[(String, Span)],
        key: &str,
        span: &Span,
        active: &str,
    ) {
        for (first, place) in earlier {
            if first != key && scalar_literal(first) && scalar_literal(key) {
                continue;
            }
            self.errors.push(ErrorSite {
                condition: and(&[active.into(), format!("(= {first} {key})")]),
                span: span.clone(),
                message: crate::check::repeated_key_message(
                    &crate::artifact::diagnostic_text(&place.file),
                    place.line,
                    place.column,
                ),
            });
        }
    }
}
