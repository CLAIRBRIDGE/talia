use super::*;

pub(super) fn prefix_answers(
    product: &Product<'_>,
    component: &[u32],
    responses: &[acceptance_conditions::Response],
    unanswered: &[usize],
) -> bool {
    let (_, path) = canonical_prefix(product, component);
    unanswered
        .iter()
        .all(|clause| !pending_after(&responses[*clause], false, &path))
}

fn canonical_prefix(product: &Product<'_>, component: &[u32]) -> (u32, Vec<(u32, u32)>) {
    let start = *component
        .iter()
        .min_by_key(|vertex| product.distances[**vertex as usize])
        .unwrap();
    let mut path = Vec::new();
    let mut current = start;
    while let Some((parent, edge)) = product.parents[current as usize] {
        path.push((parent, edge));
        current = parent;
    }
    path.reverse();
    (start, path)
}

fn monitor(
    response: &acceptance_conditions::Response,
    pending: bool,
    source: u32,
    edge: u32,
) -> bool {
    if response.answer[edge as usize] {
        false
    } else {
        pending || response.trigger[source as usize]
    }
}

fn pending_after(
    response: &acceptance_conditions::Response,
    mut pending: bool,
    path: &[(u32, u32)],
) -> bool {
    for (source, edge) in path {
        pending = monitor(response, pending, *source, *edge);
    }
    pending
}

pub(super) const CLEAR: u8 = 1;
const PENDING: u8 = 2;

pub(super) struct Reach {
    pub(super) states: Vec<u8>,
    parents: Vec<(u32, u32)>,
}

fn monitor_key(vertex: u32, pending: bool) -> usize {
    vertex as usize * 2 + pending as usize
}

pub(super) fn clear_reach(
    product: &Product<'_>,
    full: &[Vec<u32>],
    response: &acceptance_conditions::Response,
) -> Reach {
    let mut reach = Reach {
        states: vec![0u8; product.vertices.len()],
        parents: vec![(u32::MAX, u32::MAX); product.vertices.len() * 2],
    };
    let mut queue = VecDeque::new();
    for (vertex, distance) in product.distances.iter().enumerate() {
        if *distance == 0 {
            reach.states[vertex] |= CLEAR;
            queue.push_back((vertex as u32, false));
        }
    }
    while let Some((vertex, pending)) = queue.pop_front() {
        for edge in &full[vertex as usize] {
            let next = monitor(response, pending, vertex, *edge);
            let target = product.edges[*edge as usize].target;
            let bit = if next { PENDING } else { CLEAR };
            if reach.states[target as usize] & bit == 0 {
                reach.states[target as usize] |= bit;
                reach.parents[monitor_key(target, next)] =
                    (monitor_key(vertex, pending) as u32, *edge);
                queue.push_back((target, next));
            }
        }
    }
    reach
}

fn witness_prefix(reach: &Reach, component: &[u32]) -> Option<(u32, Vec<(u32, u32)>)> {
    let end = *component
        .iter()
        .find(|vertex| reach.states[**vertex as usize] & CLEAR != 0)?;
    let mut path = Vec::new();
    let mut node = monitor_key(end, false);
    while reach.parents[node].0 != u32::MAX {
        let (previous, edge) = reach.parents[node];
        path.push((previous / 2, edge));
        node = previous as usize;
    }
    path.reverse();
    Some((end, path))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn joined_prefix(
    product: &Product<'_>,
    full: &[Vec<u32>],
    component: &[u32],
    members: &HashSet<u32>,
    responses: &[acceptance_conditions::Response],
    unanswered: &[usize],
    reach: &[Option<Reach>],
    graph: &Graph<'_>,
) -> Result<Option<(u32, Vec<u32>)>, ()> {
    let mut bases = vec![canonical_prefix(product, component)];
    bases.extend(unanswered.iter().filter_map(|clause| {
        reach[*clause]
            .as_ref()
            .and_then(|reach| witness_prefix(reach, component))
    }));
    'bases: for (mut current, mut path) in bases {
        let mut pending: Vec<bool> = unanswered
            .iter()
            .map(|clause| pending_after(&responses[*clause], false, &path))
            .collect();
        for _ in 0..=2 * unanswered.len() {
            if timed_out(graph) {
                return Err(());
            }
            let Some(first) = pending.iter().position(|pending| *pending) else {
                if let Some((source, edge)) = path.first() {
                    let target = product.edges[*edge as usize].target;
                    if product.parents[target as usize] != Some((*source, *edge)) {
                        continue 'bases;
                    }
                }
                return Ok(Some((
                    current,
                    path.into_iter().map(|(_, edge)| edge).collect(),
                )));
            };
            let Some(segment) = clearing_path(
                product,
                full,
                members,
                &responses[unanswered[first]],
                current,
            ) else {
                continue 'bases;
            };
            for (state, clause) in pending.iter_mut().zip(unanswered) {
                *state = pending_after(&responses[*clause], *state, &segment);
            }
            if let Some((_, last)) = segment.last() {
                current = product.edges[*last as usize].target;
            }
            path.extend(segment);
        }
    }
    Ok(None)
}

fn clearing_path(
    product: &Product<'_>,
    full: &[Vec<u32>],
    members: &HashSet<u32>,
    response: &acceptance_conditions::Response,
    start: u32,
) -> Option<Vec<(u32, u32)>> {
    let key = |vertex: u32, pending: bool| vertex as usize * 2 + pending as usize;
    let mut parent = vec![(u32::MAX, u32::MAX); product.vertices.len() * 2];
    let mut seen = vec![false; product.vertices.len() * 2];
    seen[key(start, true)] = true;
    let mut queue = VecDeque::from([(start, true)]);
    while let Some((vertex, pending)) = queue.pop_front() {
        if !pending && members.contains(&vertex) {
            let mut edges = Vec::new();
            let mut node = key(vertex, pending);
            while node != key(start, true) {
                let (previous, edge) = parent[node];
                edges.push((previous / 2, edge));
                node = previous as usize;
            }
            edges.reverse();
            return Some(edges);
        }
        for edge in &full[vertex as usize] {
            let next = monitor(response, pending, vertex, *edge);
            let target = product.edges[*edge as usize].target;
            let slot = key(target, next);
            if !seen[slot] {
                seen[slot] = true;
                parent[slot] = (key(vertex, pending) as u32, *edge);
                queue.push_back((target, next));
            }
        }
    }
    None
}
