use super::*;

pub(super) fn trim(product: &Product<'_>) -> Vec<bool> {
    let count = product.adjacency.len();
    let mut inside = vec![true; count];
    let mut incoming = vec![0u32; count];
    let mut outgoing = vec![0u32; count];
    let mut sources = vec![Vec::new(); count];
    for (vertex, edges) in product.adjacency.iter().enumerate() {
        for edge in edges {
            let target = product.edges[*edge as usize].target as usize;
            if target != vertex {
                outgoing[vertex] += 1;
                incoming[target] += 1;
                sources[target].push(vertex as u32);
            }
        }
    }
    let mut queue: Vec<u32> = (0..count as u32)
        .filter(|vertex| incoming[*vertex as usize] == 0 || outgoing[*vertex as usize] == 0)
        .collect();
    for vertex in &queue {
        inside[*vertex as usize] = false;
    }
    while let Some(vertex) = queue.pop() {
        for edge in &product.adjacency[vertex as usize] {
            let target = product.edges[*edge as usize].target as usize;
            if target != vertex as usize && inside[target] {
                incoming[target] -= 1;
                if incoming[target] == 0 {
                    inside[target] = false;
                    queue.push(target as u32);
                }
            }
        }
        for source in &sources[vertex as usize] {
            let source = *source as usize;
            if inside[source] {
                outgoing[source] -= 1;
                if outgoing[source] == 0 {
                    inside[source] = false;
                    queue.push(source as u32);
                }
            }
        }
    }
    inside
}
