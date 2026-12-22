use super::*;

pub(super) struct TruthValues<'a> {
    indices: HashMap<Value<'a>, usize>,
    index_count: usize,
    atom_count: usize,
    values: Vec<bool>,
}

impl<'a> TruthValues<'a> {
    pub(super) fn new(elements: usize, indices: &[Option<Value<'a>>], atom_count: usize) -> Self {
        Self {
            indices: indices
                .iter()
                .enumerate()
                .filter_map(|(id, index)| (*index).map(|index| (index, id)))
                .collect(),
            index_count: indices.len(),
            atom_count,
            values: vec![false; elements * indices.len() * atom_count],
        }
    }

    pub(super) fn stride(&self) -> usize {
        self.index_count * self.atom_count
    }

    pub(super) fn raw_mut(&mut self) -> &mut [bool] {
        &mut self.values
    }

    pub(super) fn slot(&self, element: u32, index: &Option<Value<'a>>, atom: usize) -> usize {
        let index = index.as_ref().map_or(0, |index| self.indices[index]);
        (element as usize * self.index_count + index) * self.atom_count + atom
    }

    pub(super) fn set(
        &mut self,
        element: u32,
        index: &Option<Value<'a>>,
        atom: usize,
        value: bool,
    ) {
        let slot = self.slot(element, index, atom);
        self.values[slot] = value;
    }

    pub(super) fn get(&self, element: u32, index: &Option<Value<'a>>, atom: usize) -> bool {
        self.values[self.slot(element, index, atom)]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independent_atom_rows_and_symmetry_indices_do_not_alias() {
        let indices = vec![Some(Value::Int(7)), Some(Value::Int(2))];
        let mut values = TruthValues::new(3, &indices, 2);
        values.set(1, &indices[0], 0, true);
        values.set(2, &indices[1], 1, true);
        for element in 0..3 {
            for (index_id, index) in indices.iter().enumerate() {
                for atom in 0..2 {
                    let expected = (element, index_id, atom) == (1, 0, 0)
                        || (element, index_id, atom) == (2, 1, 1);
                    assert_eq!(values.get(element, index, atom), expected);
                }
            }
        }
        let mut plain = TruthValues::new(2, &[None], 2);
        plain.set(0, &None, 1, true);
        assert!(plain.get(0, &None, 1));
        assert!(!plain.get(1, &None, 1));
        assert!(!plain.get(0, &None, 0));
    }
}
