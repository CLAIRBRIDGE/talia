use super::*;
use std::{
    ops::{Deref, Index, IndexMut},
    sync::{Arc, Mutex},
};

pub(super) type SharedNodes<T> = Arc<Mutex<Nodes<T>>>;

pub(super) struct Nodes<T> {
    leaves: BTreeMap<T, usize>,
    branches: BTreeMap<(usize, usize), usize>,
    next: usize,
    #[cfg(test)]
    pub(super) visits: usize,
}
impl<T> Default for Nodes<T> {
    fn default() -> Self {
        Self {
            leaves: BTreeMap::new(),
            branches: BTreeMap::new(),
            next: 0,
            #[cfg(test)]
            visits: 0,
        }
    }
}
impl<T: Clone + Ord> Nodes<T> {
    fn leaf(&mut self, value: &T) -> usize {
        #[cfg(test)]
        {
            self.visits += 1;
        }
        if let Some(id) = self.leaves.get(value) {
            return *id;
        }
        self.next += 1;
        self.leaves.insert(value.clone(), self.next);
        self.next
    }
    fn branch(&mut self, left: usize, right: usize) -> usize {
        #[cfg(test)]
        {
            self.visits += 1;
        }
        if let Some(id) = self.branches.get(&(left, right)) {
            return *id;
        }
        self.next += 1;
        self.branches.insert((left, right), self.next);
        self.next
    }
}

#[derive(Clone)]
pub(super) struct Slots<T> {
    values: Vec<T>,
    tree: Vec<usize>,
    dirty: BTreeSet<usize>,
    nodes: SharedNodes<T>,
}
impl<T: Clone + Ord> Slots<T> {
    pub(super) fn new(values: Vec<T>) -> Self {
        Self::with_nodes(values, Default::default())
    }
    pub(super) fn with_nodes(values: Vec<T>, nodes: SharedNodes<T>) -> Self {
        let width = values.len().max(1).next_power_of_two();
        let mut tree = vec![0; width * 2];
        {
            let mut nodes = nodes.lock().unwrap();
            for (index, value) in values.iter().enumerate() {
                tree[width + index] = nodes.leaf(value);
            }
            for index in (1..width).rev() {
                tree[index] = nodes.branch(tree[index * 2], tree[index * 2 + 1]);
            }
        }
        Self {
            values,
            tree,
            dirty: BTreeSet::new(),
            nodes,
        }
    }
    pub(super) fn identity(&mut self) -> usize {
        if !self.dirty.is_empty() {
            let mut nodes = self.nodes.lock().unwrap();
            for slot in std::mem::take(&mut self.dirty) {
                let mut index = self.tree.len() / 2 + slot;
                self.tree[index] = nodes.leaf(&self.values[slot]);
                while index > 1 {
                    index /= 2;
                    self.tree[index] = nodes.branch(self.tree[index * 2], self.tree[index * 2 + 1]);
                }
            }
        }
        self.tree[1]
    }
}
impl<T> Deref for Slots<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.values
    }
}
impl<T> Index<usize> for Slots<T> {
    type Output = T;
    fn index(&self, index: usize) -> &T {
        &self.values[index]
    }
}
impl<T> IndexMut<usize> for Slots<T> {
    fn index_mut(&mut self, index: usize) -> &mut T {
        self.dirty.insert(index);
        &mut self.values[index]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn audit18_context_identity_visits_only_changed_slots() {
        let mut context = Slots::new(vec![None::<usize>; 4096]);
        let original = context.identity();
        let before = context.nodes.lock().unwrap().visits;
        for _ in 0..24 * 4096 {
            assert_eq!(context.identity(), original);
        }
        assert_eq!(context.nodes.lock().unwrap().visits, before);
        context[123] = Some(9);
        let changed = context.identity();
        assert_ne!(changed, original);
        assert_eq!(context.nodes.lock().unwrap().visits - before, 13);
        let mut fork = context.clone();
        context[123] = None;
        assert_eq!(context.identity(), original);
        assert_eq!(fork.identity(), changed);
        fork[123] = None;
        assert_eq!(fork.identity(), original);
    }
}
