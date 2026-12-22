use std::collections::HashMap;

#[derive(Clone, Default)]
pub(super) struct PendingDeclarations {
    list: Vec<(String, String)>,
    sorts: HashMap<String, Vec<String>>,
}

impl PendingDeclarations {
    pub(super) fn push(&mut self, declaration: (String, String)) {
        self.sorts
            .entry(declaration.0.clone())
            .or_default()
            .push(declaration.1.clone());
        self.list.push(declaration);
    }

    pub(super) fn extend(&mut self, declarations: impl IntoIterator<Item = (String, String)>) {
        for declaration in declarations {
            self.push(declaration);
        }
    }

    pub(super) fn len(&self) -> usize {
        self.list.len()
    }

    pub(super) fn split_off(&mut self, at: usize) -> Vec<(String, String)> {
        let tail = self.list.split_off(at);
        for (name, _) in tail.iter().rev() {
            let sorts = self.sorts.get_mut(name).expect("indexed pending name");
            sorts.pop();
            if sorts.is_empty() {
                self.sorts.remove(name);
            }
        }
        tail
    }

    pub(super) fn tail(&self, at: usize) -> &[(String, String)] {
        &self.list[at..]
    }

    pub(super) fn take(&mut self) -> Vec<(String, String)> {
        self.sorts.clear();
        std::mem::take(&mut self.list)
    }

    pub(super) fn sort(&self, name: &str) -> Option<&str> {
        self.sorts.get(name)?.last().map(String::as_str)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn index_follows_the_list() {
        let mut pending = PendingDeclarations::default();
        pending.push(("a".into(), "Int".into()));
        pending.push(("b".into(), "Bool".into()));
        pending.push(("a".into(), "Real".into()));
        assert_eq!(pending.sort("a"), Some("Real"));
        let tail = pending.split_off(2);
        assert_eq!(tail, vec![("a".to_string(), "Real".to_string())]);
        assert_eq!(pending.sort("a"), Some("Int"));
        assert_eq!(pending.split_off(1).len(), 1);
        assert_eq!(pending.sort("b"), None);
        assert_eq!(pending.take(), vec![("a".to_string(), "Int".to_string())]);
        assert_eq!(pending.sort("a"), None);
        assert_eq!(pending.len(), 0);
    }
}
