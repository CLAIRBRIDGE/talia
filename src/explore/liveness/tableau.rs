use super::*;

pub(super) fn tableau<'a>(
    store: &mut FormulaStore<'_, 'a>,
    root: FormulaId,
    deadline: Option<Instant>,
    memo: bool,
) -> Option<Automaton> {
    let mut initial_keys = expand(store, vec![root], BTreeSet::new(), BTreeSet::new());
    if memo {
        initial_keys = prune(
            initial_keys
                .into_iter()
                .map(|key| reduce(store, key))
                .collect(),
        );
    }
    let mut expansions: HashMap<BTreeSet<FormulaId>, Vec<TableauKey>> = HashMap::default();
    if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
        return None;
    }
    let mut ids = HashMap::default();
    let mut keys = Vec::new();
    let mut states = Vec::new();
    let mut queue = VecDeque::new();
    let add = |key: TableauKey,
               ids: &mut HashMap<TableauKey, u32>,
               keys: &mut Vec<TableauKey>,
               states: &mut Vec<AutomatonState>,
               queue: &mut VecDeque<u32>| {
        if let Some(id) = ids.get(&key) {
            return *id;
        }
        let id = u32::try_from(states.len()).expect("tableau state count exceeds u32");
        ids.insert(key.clone(), id);
        keys.push(key.clone());
        states.push(AutomatonState {
            old: key.old,
            successors: vec![],
        });
        queue.push_back(id);
        id
    };
    let mut initial = Vec::new();
    for key in initial_keys {
        initial.push(add(key, &mut ids, &mut keys, &mut states, &mut queue));
    }
    initial.sort_unstable();
    initial.dedup();
    while let Some(id) = queue.pop_front() {
        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            return None;
        }
        let successors = if memo {
            let next = keys[id as usize].next.clone();
            if let Some(cached) = expansions.get(&next) {
                cached.clone()
            } else {
                let pending = next.iter().copied().collect();
                let expanded = prune(
                    expand(store, pending, BTreeSet::new(), BTreeSet::new())
                        .into_iter()
                        .map(|key| reduce(store, key))
                        .collect(),
                );
                expansions.insert(next, expanded.clone());
                expanded
            }
        } else {
            let pending = keys[id as usize].next.iter().copied().collect();
            expand(store, pending, BTreeSet::new(), BTreeSet::new())
        };
        for key in successors {
            let successor = add(key, &mut ids, &mut keys, &mut states, &mut queue);
            states[id as usize].successors.push(successor);
        }
        states[id as usize].successors.sort_unstable();
        states[id as usize].successors.dedup();
    }
    let untils = store
        .formulas
        .iter()
        .enumerate()
        .filter_map(|(id, formula)| matches!(formula, Formula::Until(..)).then_some(id as u32))
        .collect();
    Some(Automaton {
        states,
        initial,
        untils,
    })
}

fn reduce(store: &FormulaStore<'_, '_>, key: TableauKey) -> TableauKey {
    let old = key
        .old
        .iter()
        .copied()
        .filter(|id| match store.formula(*id) {
            Formula::Literal(..) | Formula::Step(..) => true,
            Formula::Until(_, right) => !key.old.contains(right),
            _ => false,
        })
        .collect();
    TableauKey {
        old,
        next: key.next,
    }
}

fn prune(keys: Vec<TableauKey>) -> Vec<TableauKey> {
    let mut groups: HashMap<BTreeSet<FormulaId>, Vec<usize>> = HashMap::default();
    for (index, key) in keys.iter().enumerate() {
        groups.entry(key.next.clone()).or_default().push(index);
    }
    let mut covered = vec![false; keys.len()];
    for members in groups.values() {
        for &index in members {
            covered[index] = members.iter().any(|&other| {
                keys[other].old.len() < keys[index].old.len()
                    && keys[other].old.is_subset(&keys[index].old)
            });
        }
    }
    keys.into_iter()
        .zip(covered)
        .filter_map(|(key, covered)| (!covered).then_some(key))
        .collect()
}

pub(super) fn expand<'a>(
    store: &mut FormulaStore<'_, 'a>,
    mut pending: Vec<FormulaId>,
    mut old: BTreeSet<FormulaId>,
    mut next: BTreeSet<FormulaId>,
) -> Vec<TableauKey> {
    let Some(current) = pending.pop() else {
        return vec![TableauKey { old, next }];
    };
    if old.contains(&current) {
        return expand(store, pending, old, next);
    }
    match store.formula(current).clone() {
        Formula::False => vec![],
        Formula::True => {
            old.insert(current);
            expand(store, pending, old, next)
        }
        Formula::Literal(expression, positive) => {
            let contradiction = old.iter().any(|id| {
                matches!(store.formula(*id), Formula::Literal(other, other_positive) if other == &expression && *other_positive != positive)
            });
            if contradiction {
                vec![]
            } else {
                old.insert(current);
                expand(store, pending, old, next)
            }
        }
        Formula::Step(expression, inner, positive) => {
            let contradiction = old.iter().any(|id| {
                matches!(store.formula(*id), Formula::Step(other, other_inner, other_positive) if other == &expression && *other_inner == inner && *other_positive != positive)
            });
            if contradiction {
                vec![]
            } else {
                old.insert(current);
                expand(store, pending, old, next)
            }
        }
        Formula::And(left, right) => {
            old.insert(current);
            pending.push(left);
            pending.push(right);
            expand(store, pending, old, next)
        }
        Formula::Or(left, right) => {
            old.insert(current);
            let mut first = pending.clone();
            first.push(left);
            let mut second = pending;
            second.push(right);
            let mut output = expand(store, first, old.clone(), next.clone());
            output.extend(expand(store, second, old, next));
            output
        }
        Formula::Next(value) => {
            old.insert(current);
            next.insert(value);
            expand(store, pending, old, next)
        }
        Formula::Until(left, right) => {
            old.insert(current);
            let mut now = pending.clone();
            now.push(right);
            let mut later = pending;
            later.push(left);
            let next_current = store.intern(Formula::Next(current));
            later.push(next_current);
            let mut output = expand(store, now, old.clone(), next.clone());
            output.extend(expand(store, later, old, next));
            output
        }
        Formula::Release(left, right) => {
            old.insert(current);
            let mut now = pending.clone();
            now.push(right);
            now.push(left);
            let mut later = pending;
            later.push(right);
            let next_current = store.intern(Formula::Next(current));
            later.push(next_current);
            let mut output = expand(store, now, old.clone(), next.clone());
            output.extend(expand(store, later, old, next));
            output
        }
    }
}
