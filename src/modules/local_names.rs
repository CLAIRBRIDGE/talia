use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct LocalNames {
    names: BTreeSet<String>,
    inserted: Vec<String>,
}

impl LocalNames {
    pub(super) fn contains(&self, name: &str) -> bool {
        self.names.contains(name)
    }
    pub(super) fn binds_authored(&self, name: &str) -> bool {
        self.names.iter().any(|local| {
            local == name || super::generated_names::authored_local(local) == Some(name)
        })
    }
    pub(super) fn insert(&mut self, name: String) {
        if self.names.insert(name.clone()) {
            self.inserted.push(name);
        }
    }
    pub(super) fn extend(&mut self, names: impl IntoIterator<Item = String>) {
        for name in names {
            self.insert(name);
        }
    }
    pub(super) fn checkpoint(&self) -> usize {
        self.inserted.len()
    }
    pub(super) fn restore(&mut self, checkpoint: usize) {
        while self.inserted.len() > checkpoint {
            self.names
                .remove(&self.inserted.pop().expect("scope insertion"));
        }
    }
}

impl FromIterator<String> for LocalNames {
    fn from_iter<T: IntoIterator<Item = String>>(names: T) -> Self {
        let mut result = Self::default();
        result.extend(names);
        result
    }
}
