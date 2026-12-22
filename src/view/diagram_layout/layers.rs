use super::{Edge, Graph};

pub(super) struct Acyclic {
    pub(super) rank: Vec<usize>,
    pub(super) by_rank: Vec<usize>,
    pub(super) reversed: Vec<bool>,
}

impl Acyclic {
    pub(super) fn dag(&self, edges: &[Edge], k: usize) -> (usize, usize) {
        let e = &edges[k];
        if self.reversed[k] {
            (e.to, e.from)
        } else {
            (e.from, e.to)
        }
    }
}

fn dfs(u: usize, out: &[Vec<usize>], edges: &[Edge], state: &mut [u8], reversed: &mut [bool]) {
    state[u] = 1;
    for &k in &out[u] {
        let v = edges[k].to;
        match state[v] {
            0 => dfs(v, out, edges, state, reversed),
            1 => reversed[k] = true,
            _ => {}
        }
    }
    state[u] = 2;
}

pub(super) fn remove_cycles(graph: &Graph) -> Acyclic {
    let n = graph.nodes.len();
    let nodes = &graph.nodes;
    let edges = &graph.edges;
    let rank: Vec<usize> = {
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|&i| (!nodes[i].border, !nodes[i].any, !nodes[i].initial, i));
        let mut r = vec![0; n];
        for (k, &i) in order.iter().enumerate() {
            r[i] = k;
        }
        r
    };
    let mut out_edges: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (k, e) in edges.iter().enumerate() {
        if e.from != e.to {
            out_edges[e.from].push(k);
        }
    }
    for list in out_edges.iter_mut() {
        list.sort_by_key(|&k| rank[edges[k].to]);
    }
    let mut reversed = vec![false; edges.len()];
    let mut state = vec![0u8; n];
    let mut by_rank: Vec<usize> = (0..n).collect();
    by_rank.sort_by_key(|&i| rank[i]);
    for &u in &by_rank {
        if state[u] == 0 {
            dfs(u, &out_edges, edges, &mut state, &mut reversed);
        }
    }
    Acyclic {
        rank,
        by_rank,
        reversed,
    }
}

pub(super) fn assign(graph: &Graph, acyclic: &Acyclic, loop_room: &[f64]) -> Vec<usize> {
    let n = graph.nodes.len();
    let edges = &graph.edges;
    let mut layer = vec![0usize; n];
    let mut indeg = vec![0usize; n];
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
    for k in 0..edges.len() {
        if edges[k].from != edges[k].to {
            let (s, t) = acyclic.dag(edges, k);
            succ[s].push(t);
            indeg[t] += 1;
        }
    }
    let mut incoming = vec![0.0f64; n];
    for k in 0..edges.len() {
        if edges[k].from != edges[k].to {
            incoming[acyclic.dag(edges, k).1] += graph.lmin(&edges[k]) + graph.dummy_sep;
        }
    }
    let mut node_used: Vec<f64> = Vec::new();
    let mut gap_used: Vec<f64> = Vec::new();
    let mut ready: Vec<usize> = acyclic
        .by_rank
        .iter()
        .copied()
        .filter(|&i| indeg[i] == 0)
        .collect();
    let first = |i: usize| {
        (
            !graph.nodes[i].border,
            if graph.max_minor.is_some() {
                !graph.nodes[i].initial
            } else {
                false
            },
            acyclic.rank[i],
        )
    };
    while let Some(pos) = (0..ready.len()).min_by_key(|&j| first(ready[j])) {
        let u = ready.remove(pos);
        if let Some(w) = graph.max_minor.filter(|_| !graph.nodes[u].border) {
            let own = graph.nmin(u) + loop_room[u] + graph.node_sep;
            let fits = |l: usize, node_used: &Vec<f64>, gap_used: &Vec<f64>| {
                let nu = node_used.get(l).copied().unwrap_or(0.0);
                let gu = gap_used.get(l).copied().unwrap_or(0.0);
                (nu == 0.0 || nu + own <= w)
                    && (gu == 0.0 || incoming[u] == 0.0 || gu + incoming[u] <= w)
            };
            let mut l = layer[u];
            while !fits(l, &node_used, &gap_used) && l < layer[u] + n {
                l += 1;
            }
            layer[u] = l;
            if node_used.len() <= l {
                node_used.resize(l + 1, 0.0);
                gap_used.resize(l + 1, 0.0);
            }
            node_used[l] += own;
            gap_used[l] += incoming[u];
        }
        for &v in &succ[u] {
            layer[v] = layer[v].max(layer[u] + 1);
            indeg[v] -= 1;
            if indeg[v] == 0 {
                ready.push(v);
            }
        }
    }
    layer
}
