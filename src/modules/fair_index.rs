use super::*;

const FREE: &str = "an index of a fair line with no call must be a free name";

impl Rewriter<'_> {
    pub(super) fn fair_indices(
        &self,
        target: &Expr,
        path: &InstancePath,
        parameters: &[String],
    ) -> Result<()> {
        let mut seen = BTreeSet::new();
        let mut fault = None;
        for (_, index) in &path.indices {
            let reason = match &index.unparenthesized().kind {
                ExprKind::Name(name) if self.has_value(name) => {
                    Some(format!("{FREE} ({name} is a declared name)"))
                }
                ExprKind::Name(name) if !seen.insert(name.as_str()) => Some(format!(
                    "the name {name} stands for two indexes, but each free name of a fair line with no call means each index on its own"
                )),
                ExprKind::Name(_) => None,
                _ => Some(format!(
                    "{FREE} ({} is a value)",
                    crate::structure::expression_text(index)
                )),
            };
            if let Some(reason) = reason
                && fault.is_none()
            {
                fault = Some((index.span.clone(), reason));
            }
        }
        let Some((span, reason)) = fault else {
            return Ok(());
        };
        let (written, names) = self.each_index(path);
        let meaning = match names.as_slice() {
            [one] => format!("the free name {one} means each index"),
            many => format!(
                "the free names {} mean each combination of indexes",
                many.join(" and ")
            ),
        };
        Err(span.error(format!(
            "fair {}: {reason}; write {}, or fair {written}, where {meaning}",
            crate::structure::expression_text(target),
            self.call_form(path, parameters)
        )))
    }

    fn call_form(&self, path: &InstancePath, parameters: &[String]) -> String {
        let texts = path
            .indices
            .iter()
            .map(|(_, index)| crate::structure::expression_text(index))
            .collect::<Vec<_>>();
        let mut open = Vec::new();
        for (_, index) in &path.indices {
            if let ExprKind::Name(name) = &index.unparenthesized().kind
                && !self.has_value(name)
                && !open.contains(name)
            {
                open.push(name.clone());
            }
        }
        open.extend(parameters.iter().cloned());
        let call = format!(
            "fair {}({})",
            written_path(path, &texts),
            parameters.join(", ")
        );
        match texts.as_slice() {
            _ if !open.is_empty() => format!(
                "{call} with a value for {} for the fairness of one instance",
                open.join(" and ")
            ),
            [one] => format!("{call} for the fairness of the one index {one}"),
            many => format!(
                "{call} for the fairness of the one combination of indexes {}",
                many.join(" and ")
            ),
        }
    }

    fn has_value(&self, name: &str) -> bool {
        name.contains('.')
            || self.locals.contains(name)
            || self.values.contains_key(name)
            || self.environment.globals.contains_key(name)
            || self.environment.instances.contains_key(name)
            || self.environment.namespaces.contains_key(name)
    }

    fn each_index(&self, path: &InstancePath) -> (String, Vec<String>) {
        let mut taken = BTreeSet::new();
        let mut names = Vec::new();
        for (_, index) in &path.indices {
            let kept = match &index.unparenthesized().kind {
                ExprKind::Name(name) if !self.has_value(name) && taken.insert(name.clone()) => {
                    Some(name.clone())
                }
                _ => None,
            };
            names.push(kept);
        }
        let mut fresh = ["i", "j", "k", "m", "p", "q"]
            .into_iter()
            .map(str::to_string)
            .chain((1..).map(|count| format!("index{count}")));
        let names = names
            .into_iter()
            .map(|kept| {
                kept.unwrap_or_else(|| {
                    fresh
                        .find(|name| !self.has_value(name) && taken.insert(name.clone()))
                        .expect("an endless supply of names")
                })
            })
            .collect::<Vec<_>>();
        (written_path(path, &names), names)
    }
}

fn written_path(path: &InstancePath, indices: &[String]) -> String {
    let mut written = path.instance.clone();
    for depth in 0..=path.members.len() {
        for ((at, _), index) in path.indices.iter().zip(indices) {
            if *at == depth {
                written.push_str(&format!("[{index}]"));
            }
        }
        if let Some(member) = path.members.get(depth) {
            written.push_str(&format!(".{member}"));
        }
    }
    written
}
