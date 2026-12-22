use super::*;

#[test]
fn dense_sparse_and_symmetry_product_ids_preserve_identity() {
    let mut dense = ProductIds::new(false, 3, 2);
    let mut sparse = ProductIds::new(false, usize::MAX, 2);
    for state in 0..3 {
        for automaton in 0..2 {
            let key = ProductVertex {
                state,
                automaton,
                index: None,
            };
            assert_eq!(dense.get(&key), None);
            assert_eq!(sparse.get(&key), None);
            let id = state * 2 + automaton;
            dense.insert(&key, id);
            sparse.insert(&key, id);
        }
    }
    for state in 0..3 {
        for automaton in 0..2 {
            let key = ProductVertex {
                state,
                automaton,
                index: None,
            };
            assert_eq!(dense.get(&key), sparse.get(&key));
            assert_eq!(dense.get(&key), Some(state * 2 + automaton));
        }
    }
    let mut indexed = ProductIds::new(true, 1, 1);
    for index in 0..2 {
        let key = ProductVertex {
            state: 0,
            automaton: 0,
            index: Some(Value::Int(index)),
        };
        indexed.insert(&key, index as u32);
    }
    for index in 0..2 {
        let key = ProductVertex {
            state: 0,
            automaton: 0,
            index: Some(Value::Int(index)),
        };
        assert_eq!(indexed.get(&key), Some(index as u32));
    }
}
