use super::symmetry::SetSpec;
use super::*;

#[derive(Clone)]
pub(super) struct Set {
    owner: SymbolId,
    variants: usize,
    members: Vec<usize>,
}

pub(super) struct Gen<'a, 'r> {
    pub(super) arena: &'a ValueArena,
    pub(super) rng: &'r mut SimulationRng,
    pub(super) sets: &'r [Set],
    pub(super) spread: usize,
}

impl<'a> Gen<'a, '_> {
    fn chance(&mut self, percent: usize) -> bool {
        self.rng.next(100) < percent
    }

    fn int(&mut self) -> Value<'a> {
        Value::Int(self.rng.next(self.spread + 1) as i64)
    }

    fn set(&mut self) -> Set {
        self.sets[self.rng.next(self.sets.len())].clone()
    }

    fn element(&mut self, set: &Set) -> Value<'a> {
        let outside = (0..set.variants)
            .filter(|variant| !set.members.contains(variant))
            .collect::<Vec<_>>();
        let variant = if !outside.is_empty() && self.chance(10) {
            outside[self.rng.next(outside.len())]
        } else {
            set.members[self.rng.next(set.members.len())]
        };
        Value::Enum(set.owner, variant)
    }

    pub(super) fn option(&mut self, set: &Set) -> Value<'a> {
        if self.chance(30) {
            Value::Message(
                SymbolId(51),
                self.arena.string("None"),
                self.arena.values(vec![]),
            )
        } else {
            let item = self.element(set);
            Value::Message(
                SymbolId(51),
                self.arena.string("Some"),
                self.arena.values(vec![item]),
            )
        }
    }

    pub(super) fn map(&mut self, pairs: Vec<(Value<'a>, Value<'a>)>) -> Value<'a> {
        Value::Map(ValueMap::new(self.arena, pairs))
    }

    fn members(&self, set: &Set) -> Vec<Value<'a>> {
        set.members
            .iter()
            .map(|m| Value::Enum(set.owner, *m))
            .collect()
    }

    pub(super) fn ring(&mut self, set: &Set) -> Value<'a> {
        let mut order = set.members.clone();
        for index in (1..order.len()).rev() {
            order.swap(index, self.rng.next(index + 1));
        }
        let pairs = (0..order.len())
            .map(|i| {
                let next = order[(i + 1) % order.len()];
                (
                    Value::Enum(set.owner, order[i]),
                    Value::Enum(set.owner, next),
                )
            })
            .collect();
        self.map(pairs)
    }

    fn wide(&mut self, set: &Set, kind: usize) -> Value<'a> {
        let outside = (0..set.variants).find(|v| !set.members.contains(v));
        match (kind, self.rng.next(3), outside) {
            (19, 0, _) => Value::Int(self.rng.next(600) as i64 - 300),
            (19, 1, _) => Value::String(self.arena.string(&"xy".repeat(self.rng.next(4)))),
            (19, _, _) => {
                let items = (0..self.rng.next(4))
                    .map(|_| Value::Int(self.rng.next(300) as i64))
                    .collect();
                Value::List(self.arena.values(items))
            }
            (_, 0, _) | (_, _, None) => Value::Enum(SymbolId(62), self.rng.next(3)),
            (_, _, Some(sentinel)) => Value::Enum(set.owner, sentinel),
        }
    }

    pub(super) fn variable(&mut self, kind: usize, equal: bool) -> Value<'a> {
        let set = self.set();
        let all = self.members(&set);
        match kind {
            0..=2 => {
                let fixed = self.int();
                let pairs = all
                    .iter()
                    .map(|key| {
                        let item = match (kind, equal) {
                            (_, true) => fixed,
                            (0, _) => self.int(),
                            (1, _) => Value::Bool(self.chance(50)),
                            _ => {
                                let fields = vec![self.int(), self.int()];
                                Value::Record(SymbolId(52), self.arena.values(fields))
                            }
                        };
                        (*key, item)
                    })
                    .collect();
                self.map(pairs)
            }
            3 | 4 => {
                let mut pairs = vec![];
                for a in &all {
                    for b in &all {
                        if kind == 3 || self.chance(40) {
                            let key = Value::Tuple(self.arena.values(vec![*a, *b]));
                            let item = if kind == 3 {
                                Value::Bool(equal || self.chance(80))
                            } else {
                                self.int()
                            };
                            pairs.push((key, item));
                        }
                    }
                }
                self.map(pairs)
            }
            5 => self.ring(&set),
            6 => {
                let pairs = all.iter().map(|key| (*key, self.element(&set))).collect();
                self.map(pairs)
            }
            7 => Value::Set(ValueSet::new(
                self.arena,
                all.iter()
                    .copied()
                    .filter(|_| self.rng.next(2) == 0)
                    .collect::<Vec<_>>(),
            )),
            8 => {
                let items = (0..self.rng.next(4)).map(|_| self.element(&set)).collect();
                Value::List(self.arena.values(items))
            }
            9 => {
                let items = vec![self.element(&set), self.element(&set), self.int()];
                Value::Tuple(self.arena.values(items))
            }
            10 => {
                let fields = vec![self.element(&set), self.int(), self.option(&set)];
                Value::Record(SymbolId(50), self.arena.values(fields))
            }
            11 => self.option(&set),
            12 => {
                let mut pairs = vec![];
                for key in &all {
                    if self.chance(20) {
                        continue;
                    }
                    let mut inner = vec![];
                    for i in 0..self.rng.next(3) {
                        inner.push((Value::Int(i as i64), self.option(&set)));
                    }
                    pairs.push((*key, self.map(inner)));
                }
                self.map(pairs)
            }
            13 => {
                let members = (0..self.rng.next(4))
                    .map(|_| {
                        let fields = vec![self.element(&set), self.element(&set), self.int()];
                        Value::Record(SymbolId(53), self.arena.values(fields))
                    })
                    .collect::<Vec<_>>();
                Value::Set(ValueSet::new(self.arena, members))
            }
            14 => {
                let pairs = (0..self.rng.next(4))
                    .map(|_| (self.option(&set), self.int()))
                    .collect();
                self.map(pairs)
            }
            15 => {
                let other = self.set();
                let pairs = all
                    .iter()
                    .map(|key| {
                        let members = self
                            .members(&other)
                            .into_iter()
                            .filter(|_| self.chance(50))
                            .collect::<Vec<_>>();
                        (*key, Value::Set(ValueSet::new(self.arena, members)))
                    })
                    .collect();
                self.map(pairs)
            }
            16 => {
                let mut pairs = vec![];
                for key in &all {
                    if self.chance(60) {
                        pairs.push((*key, self.int()));
                    }
                }
                self.map(pairs)
            }
            17 => {
                let pairs = all
                    .iter()
                    .map(|key| {
                        (
                            Value::Tuple(self.arena.values(vec![*key, self.int()])),
                            Value::Bool(self.chance(50)),
                        )
                    })
                    .collect();
                self.map(pairs)
            }
            18 => {
                let pairs = (0..self.rng.next(4))
                    .map(|i| (Value::Int(i as i64), self.element(&set)))
                    .collect();
                self.map(pairs)
            }
            19 | 20 => {
                let fixed = self.wide(&set, kind);
                let mut pairs = vec![];
                for key in &all {
                    let item = if equal { fixed } else { self.wide(&set, kind) };
                    pairs.push((*key, item));
                }
                self.map(pairs)
            }
            21 => {
                let pairs = (0..self.rng.next(4))
                    .map(|i| (Value::Int(i as i64), self.int()))
                    .collect();
                self.map(pairs)
            }
            22 => {
                let mut pairs = vec![];
                for key in &all {
                    for fixed in 0..3 {
                        if self.chance(50) {
                            let items = vec![*key, Value::Enum(SymbolId(60), fixed)];
                            pairs.push((Value::Tuple(self.arena.values(items)), self.int()));
                        }
                    }
                }
                self.map(pairs)
            }
            23 => {
                let pairs = (0..self.rng.next(4))
                    .map(|i| (Value::Enum(SymbolId(61), i), self.element(&set)))
                    .collect();
                self.map(pairs)
            }
            _ => match self.rng.next(3) {
                0 => self.int(),
                1 => Value::Bool(self.chance(50)),
                _ => Value::String(self.arena.string(["a", "b"][self.rng.next(2)])),
            },
        }
    }

    fn state(&mut self) -> State<'a> {
        let set = self.set();
        let values = match self.rng.next(9) {
            0 => vec![self.variable(0, true), self.variable(3, true), self.int()],
            1 => vec![
                self.variable(0, true),
                self.variable(1, true),
                self.ring(&set),
            ],
            2 => vec![self.variable(0, true), self.ring(&set), self.ring(&set)],
            3 => vec![
                self.variable(0, true),
                self.option(&set),
                self.variable(0, false),
            ],
            4 => vec![
                self.variable(21, false),
                self.variable(19, false),
                self.variable(20, false),
                self.ring(&set),
            ],
            _ => (0..2 + self.rng.next(5))
                .map(|_| {
                    let kind = self.rng.next(25);
                    let equal = self.chance(25);
                    self.variable(kind, equal)
                })
                .collect(),
        };
        State(values)
    }
}

pub(super) fn check(sets: &[Set], count: usize, seed: u64) -> usize {
    let specs = sets
        .iter()
        .map(|set| SetSpec {
            owner: set.owner,
            variants: set.variants,
            members: set.members.clone(),
        })
        .collect::<Vec<_>>();
    let pruned = SymmetryGroup::from_sets(&specs);
    let full = pruned.clone().with_prune(false);
    let arena = ValueArena::default();
    let mut rng = SimulationRng::new(seed);
    for round in 0..count {
        let spread = 1 + round % 3;
        let state = Gen {
            arena: &arena,
            rng: &mut rng,
            sets,
            spread,
        }
        .state();
        let label = format!("seed {seed} round {round}");
        same_keys(&pruned, &full, &state, &mut rng, &label, round % 4 == 0);
    }
    count
}

pub(super) fn same_keys<'a>(
    pruned: &SymmetryGroup,
    full: &SymmetryGroup,
    state: &State<'a>,
    rng: &mut SimulationRng,
    label: &str,
    transporter: bool,
) {
    let concrete = EncodedState::encode(state);
    let old = pruned.canonical_reference(state, &concrete);
    let new = pruned.canonical_from(state, &concrete);
    let unpruned = full.canonical_from(state, &concrete);
    assert_eq!(
        new.as_bytes(),
        old.as_bytes(),
        "pruned key, {label}: {state:?}"
    );
    assert_eq!(
        unpruned.as_bytes(),
        old.as_bytes(),
        "unpruned key, {label}: {state:?}"
    );
    let index = rng.next(pruned.permutations.len());
    let copy = SymmetryGroup::permute_state(state, &pruned.permutations[index]);
    assert_eq!(
        pruned.canonical(&copy).as_bytes(),
        old.as_bytes(),
        "renamed copy, {label}"
    );
    if transporter {
        for target in [&copy, state] {
            let encoded = EncodedState::encode(target);
            assert_eq!(
                pruned.transporter(state, target, &encoded),
                pruned.transporter_reference(state, target),
                "transporter, {label}: {state:?}"
            );
        }
    }
}

pub(super) fn set(owner: usize, variants: usize, members: &[usize]) -> Set {
    Set {
        owner: SymbolId(owner),
        variants,
        members: members.to_vec(),
    }
}

#[test]
fn one_set_of_two_to_seven_elements() {
    let mut states = 0;
    for (n, count) in [
        (2, 1500),
        (3, 1500),
        (4, 1500),
        (5, 1000),
        (6, 300),
        (7, 400),
    ] {
        let members = (0..n).collect::<Vec<_>>();
        states += check(&[set(0, 8, &members)], count, 0xA7_0000 + n as u64);
    }
    assert_eq!(states, 6_200);
}

#[test]
fn two_symmetric_sets() {
    let two_enums = [set(0, 6, &[0, 1, 2, 3]), set(1, 4, &[0, 1, 2])];
    let one_enum = [set(2, 8, &[0, 1, 2]), set(2, 8, &[4, 5, 6])];
    let states = check(&two_enums, 600, 0xA7_1000) + check(&one_enum, 900, 0xA7_2000);
    assert_eq!(states, 1_500);
}
