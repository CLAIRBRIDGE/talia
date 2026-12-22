use std::{
    collections::BTreeSet,
    hash::{Hash, Hasher},
    rc::Rc,
};

#[derive(Clone, Default)]
pub(super) struct FactSet(Option<Rc<Node>>);
struct Node {
    hash: u64,
    kind: Kind,
}
enum Kind {
    Leaf(BTreeSet<String>),
    Branch {
        bit: u32,
        left: Rc<Node>,
        right: Rc<Node>,
    },
}
impl Node {
    fn bit(&self) -> Option<u32> {
        match self.kind {
            Kind::Leaf(_) => None,
            Kind::Branch { bit, .. } => Some(bit),
        }
    }
}
fn hash(value: &str) -> u64 {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}
impl FactSet {
    pub(super) fn singleton(value: String) -> Self {
        Self(Some(Rc::new(Node {
            hash: hash(&value),
            kind: Kind::Leaf(BTreeSet::from([value])),
        })))
    }
    pub(super) fn contains(&self, value: &str) -> bool {
        let Some(mut node) = self.0.as_deref() else {
            return false;
        };
        let hash = hash(value);
        loop {
            match &node.kind {
                Kind::Leaf(keys) => return keys.contains(value),
                Kind::Branch { bit, left, right } => {
                    node = if hash & (1 << bit) == 0 { left } else { right }
                }
            }
        }
    }
    pub(super) fn extend(&mut self, other: Self) {
        self.0 = union(self.0.take(), other.0);
    }
}
fn union(a: Option<Rc<Node>>, b: Option<Rc<Node>>) -> Option<Rc<Node>> {
    let (a, b) = match (a, b) {
        (None, b) => return b,
        (a, None) => return a,
        (Some(a), Some(b)) => (a, b),
    };
    if Rc::ptr_eq(&a, &b) {
        return Some(a);
    }
    let differing = (a.hash != b.hash).then(|| 63 - (a.hash ^ b.hash).leading_zeros());
    let bit = a.bit().into_iter().chain(b.bit()).chain(differing).max();
    let Some(bit) = bit else {
        let (Kind::Leaf(a_keys), Kind::Leaf(b_keys)) = (&a.kind, &b.kind) else {
            unreachable!();
        };
        let mut keys = a_keys.clone();
        keys.extend(b_keys.iter().cloned());
        return Some(Rc::new(Node {
            hash: a.hash,
            kind: Kind::Leaf(keys),
        }));
    };
    let split = |node: &Rc<Node>| match &node.kind {
        Kind::Branch {
            bit: own,
            left,
            right,
        } if *own == bit => (Some(left.clone()), Some(right.clone())),
        _ if node.hash & (1 << bit) == 0 => (Some(node.clone()), None),
        _ => (None, Some(node.clone())),
    };
    let (al, ar) = split(&a);
    let (bl, br) = split(&b);
    Some(Rc::new(Node {
        hash: a.hash,
        kind: Kind::Branch {
            bit,
            left: union(al, bl).expect("nonempty left partition"),
            right: union(ar, br).expect("nonempty right partition"),
        },
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn cost_narrowing_prefixes_share_facts_without_losing_scope() {
        let mut facts = FactSet::default();
        let mut prefixes = Vec::new();
        for i in 0..20_000 {
            facts.extend(FactSet::singleton(format!("option_{i}")));
            prefixes.push(facts.clone());
        }
        for (i, prefix) in prefixes.iter().enumerate() {
            assert!(prefix.contains(&format!("option_{i}")));
            assert!(prefix.contains("option_0"));
            assert!(!prefix.contains(&format!("option_{}", i + 1)));
        }
        let mut duplicate = facts.clone();
        duplicate.extend(facts);
        assert!(duplicate.contains("option_19999"));
    }
}
