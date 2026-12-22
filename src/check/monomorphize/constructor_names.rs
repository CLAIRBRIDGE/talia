use super::*;
use std::rc::Rc;

#[derive(Clone, Default)]
pub(super) struct ConstructorNames {
    entries: Rc<BTreeMap<(String, String), String>>,
    by_name: Rc<BTreeMap<String, BTreeSet<String>>>,
    preferred: Option<BTreeSet<String>>,
    aliases: BTreeMap<(String, String), String>,
    unique_cache: std::cell::RefCell<BTreeMap<(String, String), Option<(String, String)>>>,
}
impl ConstructorNames {
    pub(super) fn new() -> Self {
        Self::default()
    }
    pub(super) fn insert(&mut self, key: (String, String), value: String) {
        self.unique_cache.get_mut().clear();
        if self.preferred.is_some() {
            self.aliases.insert(key, value);
        } else {
            Rc::make_mut(&mut self.by_name)
                .entry(key.1.clone())
                .or_default()
                .insert(key.0.clone());
            Rc::make_mut(&mut self.entries).insert(key, value);
        }
    }
    pub(super) fn filtered(&self, preferred: &BTreeSet<String>) -> Self {
        Self {
            preferred: Some(preferred.clone()),
            entries: self.entries.clone(),
            by_name: self.by_name.clone(),
            aliases: self.aliases.clone(),
            unique_cache: Default::default(),
        }
    }
    fn allowed(&self, key: &(String, String)) -> bool {
        let Some(preferred) = &self.preferred else {
            return true;
        };
        if key.0.starts_with('P') {
            return preferred.contains(&key.0);
        }
        if key.0.starts_with("Fn") && key.1.starts_with("talia__option__") {
            return preferred.iter().any(|value| key.0.contains(value));
        }
        true
    }
    pub(super) fn get(&self, key: &(String, String)) -> Option<&String> {
        self.aliases
            .get(key)
            .or_else(|| self.allowed(key).then(|| self.entries.get(key)).flatten())
    }
    pub(super) fn unique(&self, prefix: &str, name: &str) -> Option<&String> {
        let query = (prefix.to_owned(), name.to_owned());
        if let Some(key) = self.unique_cache.borrow().get(&query) {
            return key.as_ref().and_then(|key| self.get(key));
        }
        let key = self.unique_key(prefix, name);
        self.unique_cache.borrow_mut().insert(query, key.clone());
        key.as_ref().and_then(|key| self.get(key))
    }
    fn unique_key(&self, prefix: &str, name: &str) -> Option<(String, String)> {
        let mut result = None;
        for key in self.by_name.get(name).into_iter().flatten() {
            let key = (key.clone(), name.to_owned());
            if key.0.starts_with(prefix) && self.get(&key).is_some() {
                if result.is_some() {
                    return None;
                }
                result = Some(key);
            }
        }
        for key in self.aliases.keys() {
            if key.1 == name && key.0.starts_with(prefix) && !self.entries.contains_key(key) {
                if result.is_some() {
                    return None;
                }
                result = Some(key.clone());
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn cost_filtered_constructor_lookup_reuses_unique_candidate() {
        let mut names = ConstructorNames::new();
        for i in 0..20_000 {
            names.insert((format!("P{i:05}"), "Ctor".into()), format!("Ctor{i}"));
        }
        let mut filtered = names.filtered(&BTreeSet::from(["P19999".into()]));
        for _ in 0..20_000 {
            assert_eq!(
                filtered.unique("P", "Ctor").map(String::as_str),
                Some("Ctor19999")
            );
        }
        filtered.insert(("P19999".into(), "Ctor".into()), "Replacement".into());
        assert_eq!(
            filtered.unique("P", "Ctor").map(String::as_str),
            Some("Replacement")
        );
        assert!(names.unique("P", "Ctor").is_none());
    }
}
