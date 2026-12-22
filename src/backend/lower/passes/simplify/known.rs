use super::SymbolId;
use std::cell::RefCell;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
struct Root(u32);

const EMPTY: Root = Root(0);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Leaf {
        key: u64,
        value: u64,
    },
    Branch {
        prefix: u64,
        bit: u64,
        left: Root,
        right: Root,
    },
}

fn prefix_of(key: u64, bit: u64) -> u64 {
    key & !(bit.wrapping_shl(1).wrapping_sub(1))
}

fn branching_bit(first: u64, second: u64) -> u64 {
    1 << (63 - (first ^ second).leading_zeros())
}

#[derive(Default)]
struct Tries {
    nodes: Vec<Node>,
    unique: HashMap<Node, Root>,
    texts: Vec<String>,
    text_ids: HashMap<String, u64>,
    rigid: HashMap<Root, Root>,
}

impl Tries {
    fn node(&self, root: Root) -> Option<Node> {
        (root != EMPTY).then(|| self.nodes[root.0 as usize - 1])
    }

    fn make(&mut self, node: Node) -> Root {
        if let Some(root) = self.unique.get(&node) {
            return *root;
        }
        self.nodes.push(node);
        let root = Root(u32::try_from(self.nodes.len()).expect("fewer than 2^32 trie nodes"));
        self.unique.insert(node, root);
        root
    }

    fn leaf(&mut self, key: u64, value: u64) -> Root {
        self.make(Node::Leaf { key, value })
    }

    fn branch(&mut self, prefix: u64, bit: u64, left: Root, right: Root) -> Root {
        if left == EMPTY {
            return right;
        }
        if right == EMPTY {
            return left;
        }
        self.make(Node::Branch {
            prefix,
            bit,
            left,
            right,
        })
    }

    fn join(&mut self, first_key: u64, first: Root, second_key: u64, second: Root) -> Root {
        let bit = branching_bit(first_key, second_key);
        let prefix = prefix_of(first_key, bit);
        if first_key & bit == 0 {
            self.branch(prefix, bit, first, second)
        } else {
            self.branch(prefix, bit, second, first)
        }
    }

    fn get(&self, mut root: Root, key: u64) -> Option<u64> {
        loop {
            match self.node(root)? {
                Node::Leaf { key: found, value } => return (found == key).then_some(value),
                Node::Branch {
                    prefix,
                    bit,
                    left,
                    right,
                } => {
                    if prefix_of(key, bit) != prefix {
                        return None;
                    }
                    root = if key & bit == 0 { left } else { right };
                }
            }
        }
    }

    fn insert(&mut self, root: Root, key: u64, value: u64) -> Root {
        match self.node(root) {
            None => self.leaf(key, value),
            Some(Node::Leaf { key: found, .. }) if found == key => self.leaf(key, value),
            Some(Node::Leaf { key: found, .. }) => {
                let leaf = self.leaf(key, value);
                self.join(key, leaf, found, root)
            }
            Some(Node::Branch {
                prefix,
                bit,
                left,
                right,
            }) => {
                if prefix_of(key, bit) != prefix {
                    let leaf = self.leaf(key, value);
                    return self.join(key, leaf, prefix, root);
                }
                if key & bit == 0 {
                    let left = self.insert(left, key, value);
                    self.branch(prefix, bit, left, right)
                } else {
                    let right = self.insert(right, key, value);
                    self.branch(prefix, bit, left, right)
                }
            }
        }
    }

    fn remove(&mut self, root: Root, key: u64) -> Root {
        match self.node(root) {
            None => EMPTY,
            Some(Node::Leaf { key: found, .. }) => {
                if found == key {
                    EMPTY
                } else {
                    root
                }
            }
            Some(Node::Branch {
                prefix,
                bit,
                left,
                right,
            }) => {
                if prefix_of(key, bit) != prefix {
                    return root;
                }
                if key & bit == 0 {
                    let left = self.remove(left, key);
                    self.branch(prefix, bit, left, right)
                } else {
                    let right = self.remove(right, key);
                    self.branch(prefix, bit, left, right)
                }
            }
        }
    }

    fn retain_rigid(&mut self, root: Root) -> Root {
        if let Some(found) = self.rigid.get(&root) {
            return *found;
        }
        let result = match self.node(root) {
            None => EMPTY,
            Some(Node::Leaf { value, .. }) => {
                if value & 1 == 1 {
                    root
                } else {
                    EMPTY
                }
            }
            Some(Node::Branch {
                prefix,
                bit,
                left,
                right,
            }) => {
                let left = self.retain_rigid(left);
                let right = self.retain_rigid(right);
                self.branch(prefix, bit, left, right)
            }
        };
        self.rigid.insert(root, result);
        result
    }

    fn intern(&mut self, text: String) -> u64 {
        if let Some(id) = self.text_ids.get(&text) {
            return *id;
        }
        let id = self.texts.len() as u64;
        self.texts.push(text.clone());
        self.text_ids.insert(text, id);
        id
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub(super) struct Known {
    tags: Root,
    proved: Root,
    nonempty: Root,
    rigid: Root,
    aliases: Root,
    lets: Root,
}

#[derive(Default)]
pub(super) struct Facts(RefCell<Tries>);

fn flag(rigid: bool) -> u64 {
    u64::from(rigid)
}

impl Facts {
    fn text_id(&self, text: &str) -> Option<u64> {
        self.0.borrow().text_ids.get(text).copied()
    }

    fn get_text(&self, root: Root, text: &str) -> Option<u64> {
        let key = self.text_id(text)?;
        self.0.borrow().get(root, key)
    }

    fn insert_text(&self, root: Root, text: String, value: u64) -> Root {
        let mut tries = self.0.borrow_mut();
        let key = tries.intern(text);
        tries.insert(root, key, value)
    }

    pub(super) fn tag(&self, known: &Known, text: &str) -> Option<String> {
        let value = self.get_text(known.tags, text)?;
        Some(self.0.borrow().texts[(value >> 1) as usize].clone())
    }

    pub(super) fn set_tag(&self, known: &mut Known, text: String, tag: String, rigid: bool) {
        let tag = self.0.borrow_mut().intern(tag);
        known.tags = self.insert_text(known.tags, text, (tag << 1) | flag(rigid));
    }

    pub(super) fn remove_tag(&self, known: &mut Known, text: &str) {
        if let Some(key) = self.text_id(text) {
            known.tags = self.0.borrow_mut().remove(known.tags, key);
        }
    }

    pub(super) fn is_proved(&self, known: &Known, text: &str) -> bool {
        self.get_text(known.proved, text).is_some()
    }

    pub(super) fn prove(&self, known: &mut Known, text: String, rigid: bool) {
        known.proved = self.insert_text(known.proved, text, flag(rigid));
    }

    pub(super) fn is_nonempty(&self, known: &Known, text: &str) -> bool {
        self.get_text(known.nonempty, text).is_some()
    }

    pub(super) fn set_nonempty(&self, known: &mut Known, text: String, rigid: bool) {
        known.nonempty = self.insert_text(known.nonempty, text, flag(rigid));
    }

    pub(super) fn is_rigid(&self, known: &Known, name: SymbolId) -> bool {
        self.0.borrow().get(known.rigid, name.0 as u64).is_some()
    }

    pub(super) fn set_rigid(&self, known: &mut Known, name: SymbolId) {
        known.rigid = self.0.borrow_mut().insert(known.rigid, name.0 as u64, 0);
    }

    pub(super) fn has_aliases(&self, known: &Known) -> bool {
        known.aliases != EMPTY
    }

    pub(super) fn alias(&self, known: &Known, name: SymbolId) -> Option<usize> {
        let value = self.0.borrow().get(known.aliases, name.0 as u64)?;
        Some(value as usize)
    }

    pub(super) fn set_alias(&self, known: &mut Known, name: SymbolId, value: usize) {
        known.aliases = self
            .0
            .borrow_mut()
            .insert(known.aliases, name.0 as u64, value as u64);
    }

    pub(super) fn let_value(&self, known: &Known, name: SymbolId) -> Option<usize> {
        let value = self.0.borrow().get(known.lets, name.0 as u64)?;
        Some(value as usize)
    }

    pub(super) fn set_let(&self, known: &mut Known, name: SymbolId, value: usize) {
        known.lets = self
            .0
            .borrow_mut()
            .insert(known.lets, name.0 as u64, value as u64);
    }

    pub(super) fn keep_lets_of(&self, known: &mut Known, other: &Known) {
        known.lets = other.lets;
    }

    pub(super) fn across_a_prime(&self, known: &Known) -> Known {
        let mut tries = self.0.borrow_mut();
        Known {
            tags: tries.retain_rigid(known.tags),
            proved: tries.retain_rigid(known.proved),
            nonempty: tries.retain_rigid(known.nonempty),
            ..*known
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn equal_entries_have_one_root_whatever_the_order() {
        let mut tries = Tries::default();
        let keys = [0u64, 1, 2, 3, 7, 8, 64, 1 << 40, u64::MAX, 5, 6, 1 << 63];
        let mut seen: Vec<(BTreeMap<u64, u64>, Root)> = vec![];
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..400 {
            let mut map = BTreeMap::new();
            let mut root = EMPTY;
            for _ in 0..12 {
                seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                let key = keys[(seed >> 33) as usize % keys.len()];
                let value = (seed >> 13) % 4;
                if (seed >> 7).is_multiple_of(5) {
                    map.remove(&key);
                    root = tries.remove(root, key);
                } else {
                    map.insert(key, value);
                    root = tries.insert(root, key, value);
                }
                for key in keys {
                    assert_eq!(tries.get(root, key), map.get(&key).copied());
                }
            }
            let rigid: BTreeMap<u64, u64> = map
                .iter()
                .filter(|(_, value)| *value & 1 == 1)
                .map(|(key, value)| (*key, *value))
                .collect();
            let filtered = tries.retain_rigid(root);
            for (entries, root) in [(map, root), (rigid, filtered)] {
                for (other, other_root) in &seen {
                    assert_eq!(*other == entries, *other_root == root);
                }
                seen.push((entries, root));
            }
        }
    }
}
