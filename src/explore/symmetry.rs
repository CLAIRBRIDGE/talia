use super::*;
#[cfg(test)]
use encoding::write_varint;

pub(super) mod dense;
#[cfg(test)]
pub(super) mod encode;
mod order;
mod prune;

static NEXT_GROUP_ID: AtomicU64 = AtomicU64::new(1);

fn vec_bytes<T>(v: &Vec<T>) -> usize {
    v.capacity().saturating_mul(std::mem::size_of::<T>())
}

pub(super) fn parked_work_bytes() -> usize {
    dense::WORK.with_borrow(dense::Work::owned_buffer_bytes)
}

type Permutation = BTreeMap<(SymbolId, usize), usize>;

#[derive(Clone, Debug)]
pub(in crate::explore) struct SymmetryGroup {
    pub(in crate::explore) permutations: Vec<Permutation>,
    pub(in crate::explore) identity_index: usize,
    pub(in crate::explore) id: u64,
    tables: dense::Tables,
    prune: bool,
    counts: Arc<Counts>,
}

#[derive(Debug, Default)]
struct Counts {
    keys: AtomicU64,
    candidates: AtomicU64,
}

pub(in crate::explore) struct SetSpec {
    pub owner: SymbolId,
    pub variants: usize,
    pub members: Vec<usize>,
}

impl SymmetryGroup {
    pub(super) fn owned_buffer_bytes(&self) -> usize {
        let table = self
            .permutations
            .capacity()
            .saturating_mul(std::mem::size_of::<Permutation>());
        self.permutations.iter().fold(
            table.saturating_add(self.tables.owned_buffer_bytes()),
            |sum, map| {
                sum.saturating_add(memory::btree_node_bytes::<(SymbolId, usize), usize>(
                    map.len(),
                ))
            },
        )
    }

    pub(super) fn shared_counter_bytes(&self) -> usize {
        memory::shared_allocation_bytes(
            std::mem::size_of::<Counts>(),
            std::mem::align_of::<Counts>(),
        )
    }

    pub(super) fn from_job<'a>(
        explorer: &Explorer<'a>,
        job: &Job,
        annotated_temporal: bool,
    ) -> Option<Self> {
        let symmetry = job
            .symmetry
            .as_ref()
            .filter(|symmetry| symmetry.applied || annotated_temporal)?;
        let mut sets = Vec::new();
        for set in &symmetry.sets {
            if set.constructors.len() < 2 {
                continue;
            }
            let owner = explorer
                .model
                .symbols
                .iter()
                .position(|symbol| symbol.source_name == set.enum_name)
                .map(SymbolId)
                .expect("resolved symmetric enum");
            let variants = match explorer.definitions[owner.0] {
                Some(DefinitionKind::Enum(variants)) => variants,
                _ => unreachable!("symmetric owner is an enum"),
            };
            let members = set
                .constructors
                .iter()
                .map(|constructor| {
                    variants
                        .iter()
                        .position(|variant| variant == constructor)
                        .expect("checked symmetric constructor")
                })
                .collect::<Vec<_>>();
            sets.push(SetSpec {
                owner,
                variants: variants.len(),
                members,
            });
        }
        let group = Self::from_sets(&sets);
        debug_assert_eq!(group.permutations.len() as u64, symmetry.group_size);
        Some(group)
    }

    pub(in crate::explore) fn from_sets(sets: &[SetSpec]) -> Self {
        let mut group = vec![BTreeMap::new()];
        for set in sets {
            let mut arrangements = Vec::new();
            permutations(set.members.clone(), 0, &mut arrangements);
            let mut product = Vec::with_capacity(group.len() * arrangements.len());
            for existing in &group {
                for arrangement in &arrangements {
                    let mut combined = existing.clone();
                    for (from, to) in set.members.iter().zip(arrangement) {
                        combined.insert((set.owner, *from), *to);
                    }
                    product.push(combined);
                }
            }
            group = product;
        }
        let identity_index = group
            .iter()
            .position(|permutation| permutation.iter().all(|((_, from), to)| from == to))
            .expect("symmetry group contains identity");
        Self {
            tables: dense::Tables::new(sets, &group),
            permutations: group,
            identity_index,
            id: NEXT_GROUP_ID.fetch_add(1, Ordering::Relaxed),
            prune: true,
            counts: Arc::default(),
        }
    }

    pub(super) fn with_prune(mut self, prune: bool) -> Self {
        self.prune = prune;
        self
    }

    pub(super) fn counts(&self) -> (u64, u64) {
        (
            self.counts.keys.load(Ordering::Relaxed),
            self.counts.candidates.load(Ordering::Relaxed),
        )
    }

    pub(super) fn permute_value<'a>(value: &Value<'a>, permutation: &Permutation) -> Value<'a> {
        Self::permuted(value, permutation).unwrap_or(*value)
    }

    fn permuted<'a>(value: &Value<'a>, permutation: &Permutation) -> Option<Value<'a>> {
        let arena = value.storage_arena();
        match value {
            Value::Enum(owner, variant) => permutation
                .get(&(*owner, *variant))
                .filter(|to| **to != *variant)
                .map(|to| Value::Enum(*owner, *to)),
            Value::Record(owner, fields) => Self::permuted_items(fields, permutation)
                .map(|items| Value::Record(*owner, arena.unwrap().values(items))),
            Value::Message(owner, constructor, fields) => Self::permuted_items(fields, permutation)
                .map(|items| Value::Message(*owner, *constructor, arena.unwrap().values(items))),
            Value::Tuple(values) => Self::permuted_items(values, permutation)
                .map(|items| Value::Tuple(arena.unwrap().values(items))),
            Value::Set(values) => Self::permuted_items(values.iter().as_slice(), permutation)
                .map(|items| Value::Set(items.into_iter().collect_set(arena.unwrap()))),
            Value::List(values) => Self::permuted_items(values, permutation)
                .map(|items| Value::List(arena.unwrap().values(items))),
            Value::Map(values) => {
                let keys = values.keys().as_slice();
                let items = values.values().as_slice();
                let new_keys = Self::permuted_items(keys, permutation);
                let new_items = Self::permuted_items(items, permutation);
                if new_keys.is_none() && new_items.is_none() {
                    return None;
                }
                let keys = new_keys.unwrap_or_else(|| keys.to_vec());
                let items = new_items.unwrap_or_else(|| items.to_vec());
                Some(Value::Map(
                    keys.into_iter().zip(items).collect_map(arena.unwrap()),
                ))
            }
            Value::Int(_) | Value::Bool(_) | Value::String(_) | Value::Function(_) => None,
        }
    }

    fn permuted_items<'a>(
        items: &[Value<'a>],
        permutation: &Permutation,
    ) -> Option<Vec<Value<'a>>> {
        let (first, changed) = items
            .iter()
            .enumerate()
            .find_map(|(index, item)| Some((index, Self::permuted(item, permutation)?)))?;
        let mut output = Vec::with_capacity(items.len());
        output.extend_from_slice(&items[..first]);
        output.push(changed);
        output.extend(
            items[first + 1..]
                .iter()
                .map(|item| Self::permute_value(item, permutation)),
        );
        Some(output)
    }

    pub(super) fn permute_state<'a>(state: &State<'a>, permutation: &Permutation) -> State<'a> {
        State(
            state
                .0
                .iter()
                .map(|value| Self::permute_value(value, permutation))
                .collect(),
        )
    }

    #[cfg(test)]
    pub(super) fn canonical<'a>(&self, state: &State<'a>) -> EncodedState {
        self.canonical_from(state, &EncodedState::encode(state))
    }

    pub(super) fn canonical_from<'a>(
        &self,
        state: &State<'a>,
        concrete: &EncodedState,
    ) -> EncodedState {
        let concrete = concrete.as_bytes();
        let (bytes, candidates) = dense::WORK.with(|work| {
            let work = &mut work.borrow_mut();
            if self.prune && self.permutations.len() > 2 {
                prune::canonical(&self.tables, self.identity_index, state, concrete, work)
            } else {
                self.tables
                    .least(self.identity_index, state, concrete, work)
            }
        });
        if crate::observe::engine_log_on() {
            self.counts.keys.fetch_add(1, Ordering::Relaxed);
            self.counts
                .candidates
                .fetch_add(candidates, Ordering::Relaxed);
        }
        EncodedState::from_bytes(bytes)
    }

    #[cfg(test)]
    pub(super) fn canonical_reference<'a>(
        &self,
        state: &State<'a>,
        concrete: &EncodedState,
    ) -> EncodedState {
        let mut best: Option<Vec<u8>> = None;
        let mut buffer = Vec::with_capacity(concrete.as_bytes().len());
        for (index, permutation) in self.permutations.iter().enumerate() {
            if index == self.identity_index {
                continue;
            }
            buffer.clear();
            write_varint(state.0.len() as u64, &mut buffer);
            for value in &state.0 {
                encode::encode_permuted(value, permutation, &mut buffer);
            }
            if buffer.as_slice() < best.as_deref().unwrap_or(concrete.as_bytes()) {
                best = Some(std::mem::replace(
                    &mut buffer,
                    best.take().unwrap_or_default(),
                ));
            }
        }
        EncodedState::from_bytes(best.unwrap_or_else(|| concrete.as_bytes().to_vec()))
    }

    pub(super) fn identity(&self) -> Permutation {
        self.permutations
            .iter()
            .find(|permutation| permutation.iter().all(|((_, from), to)| from == to))
            .cloned()
            .unwrap_or_default()
    }

    pub(super) fn transporter<'a>(
        &self,
        representative: &State<'a>,
        concrete: &State<'a>,
        encoded: &EncodedState,
    ) -> u16 {
        if self.identity_index == 0 && representative == concrete {
            return 0;
        }
        dense::WORK
            .with(|work| {
                let work = &mut work.borrow_mut();
                self.tables
                    .first_equal(representative, encoded.as_bytes(), work)
            })
            .and_then(|index| u16::try_from(index).ok())
            .expect("orbit-equivalent states have a symmetry transporter")
    }

    #[cfg(test)]
    pub(super) fn transporter_reference<'a>(
        &self,
        representative: &State<'a>,
        concrete: &State<'a>,
    ) -> u16 {
        self.permutations
            .iter()
            .position(|permutation| Self::permute_state(representative, permutation) == *concrete)
            .and_then(|index| u16::try_from(index).ok())
            .expect("orbit-equivalent states have a symmetry transporter")
    }

    pub(super) fn permutation(&self, id: u16) -> &Permutation {
        &self.permutations[usize::from(id)]
    }

    pub(super) fn inverse_value<'a>(value: &Value<'a>, permutation: &Permutation) -> Value<'a> {
        let inverse = permutation
            .iter()
            .map(|((owner, from), to)| ((*owner, *to), *from))
            .collect();
        Self::permute_value(value, &inverse)
    }

    pub(super) fn compose(&self, left: &Permutation, right: &Permutation) -> Permutation {
        let composed = left
            .keys()
            .chain(right.keys())
            .copied()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(|key @ (owner, from)| {
                let middle = right.get(&key).copied().unwrap_or(from);
                let to = left.get(&(owner, middle)).copied().unwrap_or(middle);
                (key, to)
            })
            .collect::<BTreeMap<_, _>>();
        self.permutations
            .iter()
            .find(|candidate| **candidate == composed)
            .cloned()
            .expect("symmetry permutations are closed under composition")
    }
}

pub(super) fn permutations(values: Vec<usize>, start: usize, output: &mut Vec<Vec<usize>>) {
    if start == values.len() {
        output.push(values);
        return;
    }
    for index in start..values.len() {
        let mut next = values.clone();
        next.swap(start, index);
        permutations(next, start + 1, output);
    }
}
