use super::layers::Acyclic;
use super::{Graph, Item, Kind, LoopRoom};

pub(super) struct Plan {
    pub(super) items: Vec<Item>,
    pub(super) node_item: Vec<usize>,
    pub(super) chains: Vec<Vec<usize>>,
    pub(super) segs: Vec<Vec<(usize, usize)>>,
    pub(super) slots_n: usize,
    pub(super) after: Vec<bool>,
}

fn label_room(m: f64, after: bool) -> (f64, f64) {
    if after {
        (1.0, m - 1.0)
    } else {
        (m - 1.0, 1.0)
    }
}

pub(super) fn build(graph: &Graph, acyclic: &Acyclic, layer: &[usize], room: &LoopRoom) -> Plan {
    let n = graph.nodes.len();
    let edges = &graph.edges;
    let slots_n = 2 * layer.iter().copied().max().unwrap_or(0) + 1;
    let mut items: Vec<Item> = Vec::new();
    let mut node_item = vec![0usize; n];
    for i in 0..n {
        node_item[i] = items.len();
        let half = graph.nmin(i) / 2.0;
        let (lo, hi) = if graph.down {
            (half, half + room.across[i])
        } else {
            (half + room.across[i], half)
        };
        items.push(Item {
            kind: Kind::Node(i),
            slot: 2 * layer[i],
            major: graph.nmaj(i).max(room.along[i]),
            lo,
            hi,
            prev: Vec::new(),
            next: Vec::new(),
        });
    }
    let mut chains: Vec<Vec<usize>> = vec![Vec::new(); edges.len()];
    let after = vec![graph.down; edges.len()];
    for k in 0..edges.len() {
        if edges[k].from == edges[k].to {
            continue;
        }
        let (s, t) = acyclic.dag(edges, k);
        let (a, b) = (2 * layer[s], 2 * layer[t]);
        let gaps = (b - a) / 2;
        let label_slot = if graph.max_minor.is_some() {
            b - 1
        } else {
            a + 1 + 2 * ((gaps - 1) / 2)
        };
        let mut chain = vec![node_item[s]];
        for slot in a + 1..b {
            let e = &edges[k];
            let item = if slot == label_slot {
                let (lo, hi) = label_room(graph.lmin(e), after[k]);
                Item {
                    kind: Kind::Label(k),
                    slot,
                    major: graph.lmaj(e),
                    lo,
                    hi,
                    prev: Vec::new(),
                    next: Vec::new(),
                }
            } else {
                Item {
                    kind: Kind::Pass,
                    slot,
                    major: 0.0,
                    lo: 0.0,
                    hi: 0.0,
                    prev: Vec::new(),
                    next: Vec::new(),
                }
            };
            chain.push(items.len());
            items.push(item);
        }
        chain.push(node_item[t]);
        for w in chain.windows(2) {
            items[w[0]].next.push(w[1]);
            items[w[1]].prev.push(w[0]);
        }
        chains[k] = chain;
    }
    let mut segs: Vec<Vec<(usize, usize)>> = vec![Vec::new(); slots_n];
    for chain in &chains {
        for w in chain.windows(2) {
            segs[items[w[0]].slot].push((w[0], w[1]));
        }
    }
    Plan {
        items,
        node_item,
        chains,
        segs,
        slots_n,
        after,
    }
}
