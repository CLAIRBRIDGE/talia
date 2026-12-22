use super::symmetry::SetSpec;
use super::symmetry_differential_tests::{Gen, check, same_keys, set};
use super::*;

#[test]
fn a_large_enum_reaches_the_sorted_order() {
    let states = check(&[set(3, 300, &[0, 1, 2, 3, 4])], 600, 0xA7_3000);
    assert_eq!(states, 600);
}

fn partitions(n: usize, largest: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    (1..=largest.min(n))
        .rev()
        .flat_map(|part| {
            partitions(n - part, part).into_iter().map(move |mut rest| {
                rest.insert(0, part);
                rest
            })
        })
        .collect()
}

#[test]
fn every_tie_shape_at_seven() {
    let sets = [set(0, 8, &[0, 1, 2, 3, 4, 5, 6])];
    let pruned = SymmetryGroup::from_sets(&[SetSpec {
        owner: SymbolId(0),
        variants: 8,
        members: (0..7).collect(),
    }]);
    let full = pruned.clone().with_prune(false);
    let arena = ValueArena::default();
    let mut rng = SimulationRng::new(0xA7_7000);
    let shapes = partitions(7, 7);
    assert_eq!(shapes.len(), 15);
    let mut states = 0;
    for shape in &shapes {
        for decoration in 0..3 {
            for shuffle in 0..3 {
                let mut order: Vec<usize> = (0..7).collect();
                for index in (1..7).rev() {
                    order.swap(index, rng.next(index + 1));
                }
                let mut values = [0i64; 7];
                let mut at = 0;
                for (level, part) in shape.iter().enumerate() {
                    for _ in 0..*part {
                        values[order[at]] = level as i64;
                        at += 1;
                    }
                }
                let mut generator = Gen {
                    arena: &arena,
                    rng: &mut rng,
                    sets: &sets,
                    spread: 2,
                };
                let array = generator.map(
                    (0..7)
                        .map(|e| (Value::Enum(SymbolId(0), e), Value::Int(values[e])))
                        .collect(),
                );
                let mut state = vec![array];
                match decoration {
                    0 => {}
                    1 => state.push(generator.ring(&sets[0])),
                    _ => state.push(generator.option(&sets[0])),
                }
                let label = format!("shape {shape:?} decoration {decoration} shuffle {shuffle}");
                same_keys(&pruned, &full, &State(state), &mut rng, &label, true);
                states += 1;
            }
        }
    }
    assert_eq!(states, 135);
}
