use std::{
    collections::BTreeMap,
    hash::{Hash, Hasher},
    rc::Rc,
};

pub(super) struct ScopeMap<V>(Option<Rc<Node<V>>>);
impl<V> Clone for ScopeMap<V> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}
impl<V> Default for ScopeMap<V> {
    fn default() -> Self {
        Self(None)
    }
}
struct Node<V> {
    hash: u64,
    kind: Kind<V>,
}
enum Kind<V> {
    Leaf(BTreeMap<String, Rc<V>>),
    Branch {
        bit: u32,
        left: Rc<Node<V>>,
        right: Rc<Node<V>>,
    },
}
fn hash(value: &str) -> u64 {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}
impl<V> ScopeMap<V> {
    pub(super) fn new() -> Self {
        Self::default()
    }
    pub(super) fn get(&self, key: &str) -> Option<&V> {
        let mut node = self.0.as_deref()?;
        let hash = hash(key);
        loop {
            match &node.kind {
                Kind::Leaf(values) => return values.get(key).map(Rc::as_ref),
                Kind::Branch { bit, left, right } => {
                    node = if hash & (1 << bit) == 0 { left } else { right }
                }
            }
        }
    }
    pub(super) fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }
    pub(super) fn iter(&self) -> std::vec::IntoIter<(&String, &V)> {
        let mut stack = self.0.iter().map(Rc::as_ref).collect::<Vec<_>>();
        let mut values = Vec::new();
        while let Some(node) = stack.pop() {
            match &node.kind {
                Kind::Leaf(items) => values.extend(items.iter().map(|(k, v)| (k, v.as_ref()))),
                Kind::Branch { left, right, .. } => {
                    stack.push(left);
                    stack.push(right);
                }
            }
        }
        values.sort_unstable_by(|a, b| a.0.cmp(b.0));
        values.into_iter()
    }
}
impl<V: Clone> ScopeMap<V> {
    pub(super) fn insert(&mut self, key: String, value: V) -> Option<V> {
        let previous = self.get(&key).cloned();
        let leaf = Rc::new(Node {
            hash: hash(&key),
            kind: Kind::Leaf(BTreeMap::from([(key, Rc::new(value))])),
        });
        self.0 = Some(match self.0.take() {
            None => leaf,
            Some(root) => insert(root, leaf),
        });
        previous
    }
    pub(super) fn extend(&mut self, other: Self) {
        for (key, value) in &other {
            self.insert(key.clone(), value.clone());
        }
    }
}
fn insert<V>(node: Rc<Node<V>>, leaf: Rc<Node<V>>) -> Rc<Node<V>> {
    let differing = (node.hash != leaf.hash).then(|| 63 - (node.hash ^ leaf.hash).leading_zeros());
    let own = match &node.kind {
        Kind::Branch { bit, .. } => Some(*bit),
        _ => None,
    };
    if differing > own {
        let bit = differing.unwrap();
        let hash = node.hash;
        let (left, right) = if leaf.hash & (1 << bit) == 0 {
            (leaf, node)
        } else {
            (node, leaf)
        };
        return Rc::new(Node {
            hash,
            kind: Kind::Branch { bit, left, right },
        });
    }
    let kind = match &node.kind {
        Kind::Leaf(values) => {
            let Kind::Leaf(incoming) = &leaf.kind else {
                unreachable!()
            };
            let mut values = values.clone();
            values.extend(incoming.iter().map(|(k, v)| (k.clone(), v.clone())));
            Kind::Leaf(values)
        }
        Kind::Branch { bit, left, right } => {
            let (left, right) = if leaf.hash & (1 << bit) == 0 {
                (insert(left.clone(), leaf), right.clone())
            } else {
                (left.clone(), insert(right.clone(), leaf))
            };
            Kind::Branch {
                bit: *bit,
                left,
                right,
            }
        }
    };
    Rc::new(Node {
        hash: node.hash,
        kind,
    })
}
impl<V> std::ops::Index<&str> for ScopeMap<V> {
    type Output = V;
    fn index(&self, key: &str) -> &V {
        self.get(key).expect("scope binding")
    }
}
impl<'a, V> IntoIterator for &'a ScopeMap<V> {
    type Item = (&'a String, &'a V);
    type IntoIter = std::vec::IntoIter<Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<V: Clone> FromIterator<(String, V)> for ScopeMap<V> {
    fn from_iter<T: IntoIterator<Item = (String, V)>>(items: T) -> Self {
        let mut map = Self::new();
        for (key, value) in items {
            map.insert(key, value);
        }
        map
    }
}

impl<V: Clone> IntoIterator for ScopeMap<V> {
    type Item = (String, V);
    type IntoIter = std::vec::IntoIter<Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect::<Vec<_>>()
            .into_iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn cost_scope_snapshots_keep_shadowed_values_and_sorted_iteration() {
        let mut map = ScopeMap::new();
        let mut snapshots = Vec::new();
        for i in 0..20_000 {
            map.insert(format!("name_{i:05}"), i);
            snapshots.push(map.clone());
        }
        for (i, snapshot) in snapshots.iter().enumerate() {
            assert_eq!(snapshot.get(&format!("name_{i:05}")), Some(&i));
            assert!(!snapshot.contains_key(&format!("name_{:05}", i + 1)));
        }
        let previous = map.clone();
        assert_eq!(map.insert("name_00000".into(), 99), Some(0));
        assert_eq!(previous["name_00000"], 0);
        assert_eq!(
            map.iter().map(|(key, _)| key.clone()).collect::<Vec<_>>(),
            (0..20_000)
                .map(|i| format!("name_{i:05}"))
                .collect::<Vec<_>>()
        );
    }
}
