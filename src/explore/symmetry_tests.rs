use super::*;
use crate::{backend, check, parser};

type Permutation = BTreeMap<(SymbolId, usize), usize>;

fn rebuilt<'a>(value: &Value<'a>, permutation: &Permutation) -> Value<'a> {
    let arena = value.storage_arena();
    let all = |values: &[Value<'a>]| -> Vec<Value<'a>> {
        values.iter().map(|v| rebuilt(v, permutation)).collect()
    };
    match value {
        Value::Enum(owner, variant) => Value::Enum(
            *owner,
            permutation
                .get(&(*owner, *variant))
                .copied()
                .unwrap_or(*variant),
        ),
        Value::Record(owner, fields) => Value::Record(*owner, arena.unwrap().values(all(fields))),
        Value::Message(owner, constructor, fields) => {
            Value::Message(*owner, *constructor, arena.unwrap().values(all(fields)))
        }
        Value::Tuple(values) => Value::Tuple(arena.unwrap().values(all(values))),
        Value::Set(values) => Value::Set(
            values
                .iter()
                .map(|v| rebuilt(v, permutation))
                .collect_set(arena.unwrap()),
        ),
        Value::List(values) => Value::List(arena.unwrap().values(all(values))),
        Value::Map(values) => Value::Map(
            values
                .iter()
                .map(|(k, v)| (rebuilt(k, permutation), rebuilt(v, permutation)))
                .collect_map(arena.unwrap()),
        ),
        Value::Int(_) | Value::Bool(_) | Value::String(_) | Value::Function(_) => *value,
    }
}

fn canonical_by_rebuild(group: &SymmetryGroup, state: &State<'_>) -> EncodedState {
    group
        .permutations
        .iter()
        .map(|p| EncodedState::encode(&State(state.0.iter().map(|v| rebuilt(v, p)).collect())))
        .min()
        .unwrap()
}

fn pool<'a>(state: &State<'a>, output: &mut Vec<Value<'a>>) {
    for value in &state.0 {
        output.push(*value);
        match value {
            Value::Set(members) => output.extend(members.iter().copied()),
            Value::Map(map) => output.extend(map.keys().copied()),
            _ => {}
        }
    }
}

fn check_against_rebuild(source: &str, spec: &str, scenario: &str, levels: usize, limit: usize) {
    let checked = check::check(parser::parse("model.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| {
            job.spec == spec
                && job.scenario == scenario
                && job
                    .symmetry
                    .as_ref()
                    .is_some_and(|symmetry| symmetry.applied)
        })
        .unwrap();
    let group = SymmetryGroup::from_job(&explorer, job, false).unwrap();
    let identity = &group.permutations[group.identity_index];
    assert!(identity.iter().all(|((_, from), to)| from == to));
    let mut level = explorer.initial_states(scenario).unwrap();
    let mut seen = HashSet::default();
    let (mut checked_states, mut smaller_than_concrete, mut values) = (0, 0, Vec::new());
    for _ in 0..levels {
        let mut next = Vec::new();
        for state in &level {
            if checked_states == limit || !seen.insert(EncodedState::encode(state)) {
                continue;
            }
            values.clear();
            pool(state, &mut values);
            for permutation in &group.permutations {
                for value in &state.0 {
                    let fast = SymmetryGroup::permute_value(value, permutation);
                    let full = rebuilt(value, permutation);
                    assert_eq!(fast, full);
                    let (mut a, mut b) = (Vec::new(), Vec::new());
                    symmetry::encode::encode_permuted(value, permutation, &mut a);
                    encoding::encode_value(&full, &mut b);
                    assert_eq!(a, b, "{value:?}");
                }
                for pair in values.windows(2) {
                    let order = rebuilt(&pair[0], permutation).cmp(&rebuilt(&pair[1], permutation));
                    let fast = symmetry::encode::cmp_permuted(&pair[0], &pair[1], permutation);
                    assert_eq!(fast, order, "{:?} {:?}", pair[0], pair[1]);
                }
            }
            let concrete = EncodedState::encode(state);
            let canonical = group.canonical_from(state, &concrete);
            assert_eq!(canonical, canonical_by_rebuild(&group, state));
            assert!(!canonical.shares_block(&concrete));
            smaller_than_concrete += usize::from(canonical < concrete);
            checked_states += 1;
            for transition in explorer.successors(scenario, state).unwrap() {
                next.push(transition.successor);
            }
        }
        level = next;
    }
    assert!(checked_states > 50, "{checked_states}");
    assert!(smaller_than_concrete > 0);
}

#[test]
fn canonical_key_equals_the_full_rebuild_on_maps_keyed_by_the_symmetric_set() {
    let source = include_str!("../../examples/public/ports/KeyValueStore/model.tal");
    check_against_rebuild(source, "safety_symmetric", "safety_large", 4, 2_000);
}

fn random_value<'a>(arena: &'a ValueArena, rng: &mut SimulationRng, depth: usize) -> Value<'a> {
    let kind = rng.next(if depth == 0 { 4 } else { 11 });
    let items = |rng: &mut SimulationRng| -> Vec<Value<'a>> {
        (0..rng.next(4))
            .map(|_| random_value(arena, rng, depth - 1))
            .collect()
    };
    match kind {
        0 => Value::Int(rng.next(3) as i64),
        1 => Value::Bool(rng.next(2) == 0),
        2 => Value::Enum(SymbolId(0), rng.next(3)),
        3 => Value::Enum(SymbolId(1), rng.next(2)),
        4 => Value::Record(SymbolId(5), arena.values(items(rng))),
        5 => {
            let name = arena.string(["M", "N"][rng.next(2)]);
            Value::Message(SymbolId(6), name, arena.values(items(rng)))
        }
        6 => Value::Tuple(arena.values(items(rng))),
        7 => Value::List(arena.values(items(rng))),
        8 | 9 => Value::Set(ValueSet::new(arena, items(rng))),
        _ => {
            let keys = items(rng);
            let pairs: Vec<_> = keys
                .into_iter()
                .map(|key| (key, random_value(arena, rng, depth - 1)))
                .collect();
            Value::Map(ValueMap::new(arena, pairs))
        }
    }
}

#[test]
fn encoding_and_order_of_permuted_values_equal_the_rebuilt_values() {
    let arena = ValueArena::default();
    let mut rng = SimulationRng::new(0x5ec_10c);
    let mut arrangements = Vec::new();
    symmetry::permutations(vec![0, 1, 2], 0, &mut arrangements);
    let permutations: Vec<Permutation> = arrangements
        .iter()
        .map(|to| (0..3).map(|from| ((SymbolId(0), from), to[from])).collect())
        .collect();
    let values: Vec<_> = (0..3_000)
        .map(|_| random_value(&arena, &mut rng, 3))
        .collect();
    for permutation in &permutations {
        for value in &values {
            let full = rebuilt(value, permutation);
            assert_eq!(SymmetryGroup::permute_value(value, permutation), full);
            let (mut fast, mut expected) = (Vec::new(), Vec::new());
            symmetry::encode::encode_permuted(value, permutation, &mut fast);
            encoding::encode_value(&full, &mut expected);
            assert_eq!(fast, expected, "{value:?}");
        }
        let pairs = values
            .windows(2)
            .map(|pair| (pair[0], pair[1]))
            .chain(values.iter().map(|v| (*v, rebuilt(v, &permutations[1]))));
        for (left, right) in pairs {
            let expected = rebuilt(&left, permutation).cmp(&rebuilt(&right, permutation));
            let fast = symmetry::encode::cmp_permuted(&left, &right, permutation);
            assert_eq!(fast, expected, "{left:?} {right:?}");
        }
    }
}
