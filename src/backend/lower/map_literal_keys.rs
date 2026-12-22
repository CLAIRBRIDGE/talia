use super::*;

impl Lowering<'_> {
    pub(super) fn map_literal(&mut self, entries: Vec<(CoreExprId, CoreExprId)>) -> TlaId {
        let checks = self.repeated_key_checks(&entries);
        if checks.iter().all(Vec::is_empty) {
            let entries = entries
                .into_iter()
                .map(|(key, value)| (self.expression(key), self.expression(value)))
                .collect();
            return self.node(tla::Kind::FunctionLiteral(entries));
        }
        let saved = self.origin.clone();
        let mut bindings = vec![];
        let mut names: Vec<Option<SymbolId>> = vec![None; entries.len()];
        for (j, earlier) in checks.iter().enumerate() {
            let read = earlier.iter().map(|(i, _)| *i);
            for index in read.chain((!earlier.is_empty()).then_some(j)) {
                if names[index].is_none() {
                    let key = entries[index].0;
                    let symbol = self.fresh(self.source.expression(key).ty.clone());
                    let value = self.expression(key);
                    bindings.push((symbol, value));
                    names[index] = Some(symbol);
                }
            }
        }
        bindings.sort_by_key(|(symbol, _)| names.iter().position(|name| *name == Some(*symbol)));
        let mut lowered = vec![];
        for (j, (key, value)) in entries.iter().copied().enumerate() {
            let mut key_text = match names[j] {
                Some(symbol) => self.name(symbol),
                None => self.expression(key),
            };
            let mut conditions = vec![];
            for &(i, restore) in &checks[j] {
                self.origin = self.source.expression(key).origin.clone();
                let first = self.source.expression(entries[i].0).origin.clone();
                let left = self.name(names[i].unwrap());
                let differ = self.node(tla::Kind::Binary(tla::Binary::NotEqual, left, key_text));
                let message = self.message(&crate::check::repeated_key_message(
                    &diagnostic_text(&first.file),
                    first.line,
                    first.column,
                ));
                let message = self.fact_text(restore, "distinct-keys", message);
                conditions.push(self.assertion(differ, message));
            }
            if !conditions.is_empty() {
                let condition = match conditions.as_slice() {
                    [one] => *one,
                    _ => self.node(tla::Kind::And(conditions)),
                };
                key_text = self.if_then_else(condition, key_text, key_text);
            }
            let value = self.expression(value);
            lowered.push((key_text, value));
        }
        self.origin = saved;
        let literal = self.node(tla::Kind::FunctionLiteral(lowered));
        self.node(tla::Kind::Let {
            bindings,
            value: literal,
        })
    }

    fn repeated_key_checks(
        &mut self,
        entries: &[(CoreExprId, CoreExprId)],
    ) -> Vec<Vec<(usize, bool)>> {
        let mut checks = vec![];
        for (j, (key, _)) in entries.iter().enumerate() {
            let mut earlier = vec![];
            for (i, (first, _)) in entries.iter().enumerate().take(j) {
                if self
                    .key_proofs
                    .closed_keys_differ(self.source, *first, *key)
                {
                    continue;
                }
                let restore = if self.paths_differ(&[*first], &[*key]) {
                    let saved = std::mem::replace(
                        &mut self.origin,
                        self.source.expression(*key).origin.clone(),
                    );
                    let restore = self.removed("distinct-keys", tla::FactClass::Local);
                    self.origin = saved;
                    if !restore {
                        continue;
                    }
                    true
                } else {
                    false
                };
                earlier.push((i, restore));
            }
            checks.push(earlier);
        }
        checks
    }
}
