use super::*;

pub(super) const ASSERT_KEY: &str = "assert:";

pub(super) fn assert_key(name: &str) -> String {
    format!("{ASSERT_KEY}{name}")
}

pub(super) fn action_asserts(declarations: &[Decl]) -> Vec<String> {
    fn visit(statements: &[Stmt], output: &mut Vec<String>) {
        for statement in statements {
            match &statement.kind {
                StmtKind::Assert { name, .. } => output.push(name.clone()),
                StmtKind::Choose { body, .. } | StmtKind::Inline(body) => visit(body, output),
                _ => {}
            }
        }
    }
    let mut output = Vec::new();
    for declaration in declarations {
        if let DeclKind::Action(_, statements)
        | DeclKind::Update(_, statements)
        | DeclKind::Branch(_, statements) = &declaration.kind
        {
            visit(statements, &mut output);
        }
    }
    output
}

impl NameTable {
    pub(super) fn record_asserts(&mut self, declarations: &[Decl]) {
        for name in action_asserts(declarations) {
            self.assertions.entry(name.clone()).or_insert(name);
        }
    }

    pub(super) fn assert_labels(&self) -> Vec<(String, String)> {
        self.assertions
            .iter()
            .map(|(generated, label)| (generated.clone(), label.clone()))
            .collect()
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn assert_instances(&self, generated: &str) -> Option<Vec<(&str, bool)>> {
        let label = self.assertions.get(generated)?;
        let mut parts = label.split('.').collect::<Vec<_>>();
        parts.pop();
        let instances = parts
            .into_iter()
            .map(|part| match part.strip_suffix("[]") {
                Some(name) => (name, true),
                None => (part, false),
            })
            .collect::<Vec<_>>();
        instances
            .iter()
            .any(|(_, indexed)| *indexed)
            .then_some(instances)
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn assert_label(&self, generated: &str, indexes: &[String]) -> Option<String> {
        let label = self.assertions.get(generated)?;
        let mut parts = label.split("[]");
        let mut text = parts.next().unwrap_or_default().to_string();
        for (part, index) in parts.zip(indexes) {
            text.push_str(&format!("[{index}]{part}"));
        }
        Some(text)
    }
}

impl Rewriter<'_> {
    pub(super) fn assert_name(&self, name: &mut String) {
        if let Some(symbol) = self.environment.globals.get(&assert_key(name))
            && let Some(generated) = symbol.generated.strip_prefix(ASSERT_KEY)
        {
            *name = generated.to_string();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_label_of_an_assert_gives_its_names() {
        let mut names = NameTable::default();
        for (generated, label) in [
            ("ok", "ok"),
            ("a__ok", "a.ok"),
            ("cs__ok", "cs[].ok"),
            ("os__b__ok", "os[].b.ok"),
            ("os__bs__ok", "os[].bs[].ok"),
        ] {
            names.assertions.insert(generated.into(), label.into());
        }
        assert_eq!(names.assert_instances("ok"), None);
        assert_eq!(names.assert_instances("a__ok"), None);
        assert_eq!(names.assert_instances("cs__ok"), Some(vec![("cs", true)]));
        assert_eq!(
            names.assert_instances("os__b__ok"),
            Some(vec![("os", true), ("b", false)])
        );
        let indexes = ["1".to_string(), "0".to_string()];
        assert_eq!(
            names.assert_label("cs__ok", &indexes[..1]).as_deref(),
            Some("cs[1].ok")
        );
        assert_eq!(
            names.assert_label("os__bs__ok", &indexes).as_deref(),
            Some("os[1].bs[0].ok")
        );
        assert_eq!(names.assert_label("other", &indexes), None);
    }
}
