use super::*;

fn set(bits: &mut [u64], at: u32) {
    bits[at as usize / 64] |= 1 << (at % 64);
}

fn get(bits: &[u64], at: u32) -> bool {
    bits[at as usize / 64] & (1 << (at % 64)) != 0
}

pub(super) fn small_product<'a>(
    implicit: &Implicit<'_, 'a>,
    graph: &Graph<'a>,
    accepted: &[Vec<u32>],
) -> Result<(Product<'a>, usize), ()> {
    let words = implicit.count().div_ceil(64);
    let mut members = vec![0u64; words];
    for vertex in accepted.iter().flatten() {
        set(&mut members, *vertex);
    }
    let (path, discovered) = prefix_path(implicit, graph, &members)?;
    drop(members);
    let entry = path.last().expect("the search accepted a reached vertex").0;
    let component = accepted
        .iter()
        .find(|component| component.contains(&entry))
        .expect("the entry is a member of an accepted component");
    let mut others: Vec<u32> = component
        .iter()
        .copied()
        .filter(|vertex| *vertex != entry)
        .collect();
    others.sort_unstable();
    let prefix = path.len() - 1;
    let mut ids = HashMap::default();
    for (position, vertex) in std::iter::once(entry)
        .chain(others.iter().copied())
        .enumerate()
    {
        ids.insert(vertex, (prefix + position) as u32);
    }
    let vertex = |vertex: u32| ProductVertex {
        state: implicit.state(vertex),
        automaton: implicit.automaton_state(vertex),
        index: None,
    };
    let count = path.len() + others.len();
    let mut product = Product {
        vertices: Vec::with_capacity(count),
        adjacency: vec![Vec::new(); count],
        edges: Vec::new(),
        parents: Vec::with_capacity(count),
        distances: Vec::with_capacity(count),
    };
    for (position, (on_path, _)) in path.iter().enumerate() {
        product.vertices.push(vertex(*on_path));
        product.distances.push(position as u32);
        product.parents.push(
            position
                .checked_sub(1)
                .map(|parent| (parent as u32, parent as u32)),
        );
    }
    for (position, (_, system_edge)) in path.iter().enumerate().skip(1) {
        let source = position - 1;
        product.edges.push(ProductEdge {
            target: position as u32,
            system_edge: *system_edge,
        });
        product.adjacency[source].push(source as u32);
    }
    for other in &others {
        product.vertices.push(vertex(*other));
        product.distances.push(u32::MAX);
        product.parents.push(None);
    }
    let mut successors = Vec::new();
    for member in std::iter::once(entry).chain(others.iter().copied()) {
        if timed_out(graph) {
            return Err(());
        }
        let source = ids[&member] as usize;
        implicit.successors(member, &mut successors);
        for (target, system_edge) in &successors {
            if let Some(target) = ids.get(target) {
                let edge = u32::try_from(product.edges.len()).map_err(|_| ())?;
                product.edges.push(ProductEdge {
                    target: *target,
                    system_edge: *system_edge,
                });
                product.adjacency[source].push(edge);
            }
        }
    }
    Ok((product, discovered))
}

fn prefix_path(
    implicit: &Implicit<'_, '_>,
    graph: &Graph<'_>,
    members: &[u64],
) -> Result<(Vec<(u32, u32)>, usize), ()> {
    let mut seen = vec![0u64; members.len()];
    let mut order: Vec<(u32, u32, u32)> = Vec::new();
    let mut found = None;
    for vertex in implicit.initial() {
        if !get(&seen, vertex) {
            set(&mut seen, vertex);
            order.push((vertex, u32::MAX, u32::MAX));
            if get(members, vertex) {
                found = Some(order.len() - 1);
                break;
            }
        }
    }
    let mut head = 0;
    let mut successors = Vec::new();
    while found.is_none() && head < order.len() {
        if head % 4096 == 0 && timed_out(graph) {
            return Err(());
        }
        implicit.successors(order[head].0, &mut successors);
        for (target, system_edge) in &successors {
            if !get(&seen, *target) {
                set(&mut seen, *target);
                let parent = u32::try_from(head).map_err(|_| ())?;
                order.push((*target, parent, *system_edge));
                if get(members, *target) {
                    found = Some(order.len() - 1);
                    break;
                }
            }
        }
        head += 1;
    }
    let mut at = found.expect("an accepted vertex is reached from an initial vertex");
    let mut path = Vec::new();
    loop {
        let (vertex, parent, system_edge) = order[at];
        path.push((vertex, system_edge));
        if parent == u32::MAX {
            break;
        }
        at = parent as usize;
    }
    path.reverse();
    Ok((path, order.len()))
}
