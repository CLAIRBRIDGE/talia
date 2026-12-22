use super::items::Plan;
use super::layers::Acyclic;
use super::order::Chosen;
use super::{BEND, CURVE, Graph, Kind, LOOP, MIN_GAP, PAD, SLOT_SEP};

type EdgeGeometry = (f64, f64, Vec<(f64, f64)>);

pub(super) struct Numbers {
    pub(super) node_box: Vec<(f64, f64)>,
    pub(super) label: Vec<(f64, f64)>,
    pub(super) dx: f64,
    pub(super) dy: f64,
}

pub(super) fn numbers(
    graph: &Graph,
    acyclic: &Acyclic,
    plan: &Plan,
    chosen: &Chosen,
    c: &[f64],
) -> Numbers {
    let n = graph.nodes.len();
    let edges = &graph.edges;
    let items = &plan.items;
    let node_item = &plan.node_item;
    let chains = &plan.chains;
    let slots = &chosen.slots;
    let slots_n = plan.slots_n;
    let mut port_out = vec![0.0f64; edges.len()];
    let mut port_in = vec![0.0f64; edges.len()];
    for (i, &id) in node_item.iter().enumerate() {
        for (outgoing, ports) in [(true, &mut port_out), (false, &mut port_in)] {
            let mut ks: Vec<(f64, usize)> = chains
                .iter()
                .enumerate()
                .filter(|(_, ch)| {
                    !ch.is_empty()
                        && if outgoing {
                            ch[0] == id
                        } else {
                            ch[ch.len() - 1] == id
                        }
                })
                .map(|(k, ch)| {
                    let nb = if outgoing { ch[1] } else { ch[ch.len() - 2] };
                    (c[nb], k)
                })
                .collect();
            ks.sort_by(|a, b| a.0.total_cmp(&b.0));
            let span = graph.nmin(i) * 0.6;
            let m = ks.len();
            for (j, &(_, k)) in ks.iter().enumerate() {
                ports[k] = if m == 1 {
                    c[id]
                } else {
                    c[id] - span / 2.0 + span * j as f64 / (m - 1) as f64
                };
            }
        }
    }

    let bend = bends(plan, c, &port_out, &port_in);
    let mut start = vec![0.0f64; slots_n];
    let mut width = vec![0.0f64; slots_n];
    let mut at = 0.0;
    for s in 0..slots_n {
        let widest = slots[s]
            .iter()
            .map(|&id| {
                if s % 2 == 1 {
                    items[id].major + 2.0 * CURVE.max(BEND * bend[id])
                } else {
                    items[id].major
                }
            })
            .fold(0.0, f64::max);
        width[s] = if s % 2 == 1 {
            widest.max(MIN_GAP)
        } else {
            widest
        };
        start[s] = at;
        at += width[s] + SLOT_SEP;
    }

    let xy = |major: f64, minor: f64| {
        if graph.down {
            (minor, major)
        } else {
            (major, minor)
        }
    };
    let mut node_box = vec![(0.0, 0.0); n];
    for i in 0..n {
        let id = node_item[i];
        let s = items[id].slot;
        let cmaj = start[s] + width[s] / 2.0;
        let (x, y) = xy(cmaj - graph.nmaj(i) / 2.0, c[id] - graph.nmin(i) / 2.0);
        node_box[i] = (x, y);
    }

    let mut out_edges_geom: Vec<EdgeGeometry> = Vec::with_capacity(edges.len());
    for (k, e) in edges.iter().enumerate() {
        if e.from == e.to {
            let (x, y) = node_box[e.from];
            let (w, h) = (graph.nodes[e.from].w, graph.nodes[e.from].h);
            let (pts, lx, ly) = if graph.down {
                let sy = y + h / 2.0;
                (
                    vec![
                        (x + w, sy - 10.0),
                        (x + w + LOOP, sy - 26.0),
                        (x + w + LOOP, sy + 26.0),
                        (x + w + 1.0, sy + 10.0),
                    ],
                    x + w + LOOP * 0.8 + 8.0,
                    sy - e.lh / 2.0,
                )
            } else {
                let sx = x + w / 2.0;
                (
                    vec![
                        (sx - 12.0, y),
                        (sx - 28.0, y - LOOP),
                        (sx + 28.0, y - LOOP),
                        (sx + 12.0, y - 1.0),
                    ],
                    sx - e.lw / 2.0,
                    y - LOOP * 0.75 - 6.0 - e.lh,
                )
            };
            out_edges_geom.push((lx, ly, pts));
            continue;
        }
        let chain = &chains[k];
        let (s, t) = acyclic.dag(edges, k);
        let s_slot = items[node_item[s]].slot;
        let t_slot = items[node_item[t]].slot;
        let mut p: Vec<(f64, f64)> = vec![(
            start[s_slot] + width[s_slot] / 2.0 + graph.nmaj(s) / 2.0 + 2.0,
            port_out[k],
        )];
        let mut label = (0.0, 0.0);
        for &id in &chain[1..chain.len() - 1] {
            let it = &items[id];
            let m = c[id];
            let mid = start[it.slot] + width[it.slot] / 2.0;
            match it.kind {
                Kind::Label(_) => {
                    p.push((mid - it.major / 2.0, m));
                    p.push((mid + it.major / 2.0, m));
                }
                _ if it.slot.is_multiple_of(2) => {
                    p.push((start[it.slot], m));
                    p.push((start[it.slot] + width[it.slot], m));
                }
                _ => p.push((mid, m)),
            }
            if let Kind::Label(_) = it.kind {
                let (along, across) = if graph.down {
                    (e.lh, e.lw)
                } else {
                    (e.lw, e.lh)
                };
                let first = if plan.after[k] {
                    m + it.hi - across
                } else {
                    m - it.lo
                };
                label = xy(mid - along / 2.0, first);
            }
        }
        p.push((
            start[t_slot] + width[t_slot] / 2.0 - graph.nmaj(t) / 2.0 - 2.0,
            port_in[k],
        ));
        if acyclic.reversed[k] {
            p.reverse();
        }
        let mut pts = vec![xy(p[0].0, p[0].1)];
        for w in p.windows(2) {
            let (a, b) = (w[0], w[1]);
            let half = (b.0 - a.0) / 2.0;
            pts.push(xy(a.0 + half, a.1));
            pts.push(xy(b.0 - half, b.1));
            pts.push(xy(b.0, b.1));
        }
        out_edges_geom.push((label.0, label.1, pts));
    }

    let (mut minx, mut miny) = (f64::MAX, f64::MAX);
    let mut grow = |x0: f64, y0: f64, _x1: f64, _y1: f64| {
        minx = minx.min(x0);
        miny = miny.min(y0);
    };
    for (i, &(x, y)) in node_box.iter().enumerate() {
        grow(
            x - 5.0,
            y - 5.0,
            x + graph.nodes[i].w + 5.0,
            y + graph.nodes[i].h + 5.0,
        );
    }
    for (k, (lx, ly, pts)) in out_edges_geom.iter().enumerate() {
        grow(*lx, *ly, lx + edges[k].lw, ly + edges[k].lh);
        for &(x, y) in pts {
            grow(x, y, x, y);
        }
    }
    let (dx, dy) = (PAD - minx, PAD - miny);
    Numbers {
        node_box,
        label: out_edges_geom
            .iter()
            .map(|(lx, ly, _)| (*lx, *ly))
            .collect(),
        dx,
        dy,
    }
}

fn bends(plan: &Plan, c: &[f64], port_out: &[f64], port_in: &[f64]) -> Vec<f64> {
    let mut bend = vec![0.0f64; plan.items.len()];
    for (k, chain) in plan.chains.iter().enumerate() {
        let last = chain.len().saturating_sub(1);
        for j in 1..last {
            let id = chain[j];
            if plan.items[id].slot.is_multiple_of(2) {
                continue;
            }
            let before = if j == 1 { port_out[k] } else { c[chain[j - 1]] };
            let after = if j + 1 == last {
                port_in[k]
            } else {
                c[chain[j + 1]]
            };
            bend[id] = (c[id] - before).abs().max((c[id] - after).abs());
        }
    }
    bend
}
