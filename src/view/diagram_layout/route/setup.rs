use std::collections::BTreeMap;

use super::super::{Graph, Kind, Laid, geometry, lay_graph, layers, parse};
use super::fit::tenths;
use super::{Arr, LIFT, MARGIN, NEAR, Node, RItem, RKind, Ret, Work};

impl Work {
    pub(super) fn new(input: &str) -> Option<Work> {
        let mut graph = parse(input);
        if graph.nodes.is_empty() {
            return None;
        }
        let knobs = graph.knobs;
        grow_states(&mut graph);
        let (port, lane, track) = (knobs.port, knobs.lane.max(NEAR), knobs.track.max(NEAR));
        let down = graph.down;
        let full = layers::remove_cycles(&graph);
        let nn = graph.nodes.len();
        let returns: Vec<usize> = (0..graph.edges.len())
            .filter(|&k| graph.edges[k].from != graph.edges[k].to && full.reversed[k])
            .collect();
        let mut rout = vec![0i64; nn];
        for &r in &returns {
            rout[graph.edges[r].from] += 1;
        }
        for (i, &out) in rout.iter().enumerate() {
            let looped = down && graph.edges.iter().any(|e| e.from == i && e.to == i);
            let need = (out + i64::from(looped) + 1) * lane;
            let node = &mut graph.nodes[i];
            let along = if down { &mut node.h } else { &mut node.w };
            if out > 0 && tenths(*along) < need {
                *along = need as f64 / 10.0;
            }
        }
        let reserve: Vec<i64> = rout.iter().map(|r| r * lane).collect();
        let mut g2 = graph.clone();
        g2.node_sep = g2.node_sep.max((lane + 1) as f64 / 10.0);
        g2.dummy_sep = g2.dummy_sep.max((lane + 1) as f64 / 10.0);
        for (i, node) in g2.nodes.iter_mut().enumerate() {
            let grow = (2 * reserve[i]) as f64;
            if down {
                node.w = (tenths(node.w) as f64 + grow) / 10.0;
            } else {
                node.h = (tenths(node.h) as f64 + grow) / 10.0;
            }
        }
        let forward: Vec<usize> = (0..graph.edges.len())
            .filter(|k| !returns.contains(k))
            .collect();
        g2.edges = forward.iter().map(|&k| graph.edges[k].clone()).collect();
        let laid = lay_graph(g2)?;
        let g = &laid.graph;
        let (mut items, slots) = items_of(&laid);
        let mut band_empty = 0;
        let mut node_item = vec![0usize; nn];
        let mut node_slot = vec![0usize; nn];
        for (id, it) in items.iter().enumerate() {
            if let RKind::Node(i) = it.kind {
                node_item[i] = id;
                node_slot[i] = it.slot;
            }
        }
        let dot_node = (0..nn).find(|&i| g.nodes[i].dot);
        let mut nodes: Vec<Node> = (0..nn)
            .map(|i| {
                let it = &items[node_item[i]];
                Node {
                    majsize: tenths(g.nmaj(i)),
                    lo: it.lo + reserve[i],
                    hi: it.hi - reserve[i],
                    c: it.c,
                    border: g.nodes[i].border,
                    lp: None,
                    maj0: 0,
                    maj1: 0,
                }
            })
            .collect();
        let loops: Vec<usize> = (0..g.edges.len())
            .filter(|&k| g.edges[k].from == g.edges[k].to)
            .collect();
        for &k in &loops {
            nodes[g.edges[k].from].lp = Some(k);
        }
        let mut ext: Vec<(i64, i64)> = items
            .iter()
            .map(|it| {
                let (mut lo, mut hi) = (it.lo, it.hi);
                if let RKind::Node(i) = it.kind
                    && let Some(k) = nodes[i].lp
                {
                    let e = &g.edges[k];
                    if down {
                        hi += 288.max(2 * lane + LIFT) + 80 + tenths(e.lw);
                    } else {
                        lo -= 330 + tenths(e.lh);
                    }
                }
                (lo, hi)
            })
            .collect();
        let shift = compress(&ext, tenths(g.node_sep));
        for (id, &d) in shift.iter().enumerate() {
            let it = &mut items[id];
            (it.c, it.lo, it.hi, it.l0) = (it.c - d, it.lo - d, it.hi - d, it.l0 - d);
            ext[id] = (ext[id].0 - d, ext[id].1 - d);
        }
        for (i, n) in nodes.iter_mut().enumerate() {
            let d = shift[node_item[i]];
            (n.c, n.lo, n.hi) = (n.c - d, n.lo - d, n.hi - d);
        }
        let movable: Vec<bool> = items
            .iter()
            .map(|it| match it.kind {
                RKind::Node(i) => nodes[i].border,
                _ => true,
            })
            .collect();
        let low = ext.iter().map(|e| e.0).min().unwrap_or(0) - 2 * lane;
        let high = ext.iter().map(|e| e.1).max().unwrap_or(0) + 2 * lane;
        let mut band = vec![(0i64, 0i64); items.len()];
        for lst in &slots {
            for (j, &i) in lst.iter().enumerate() {
                if !movable[i] {
                    continue;
                }
                let (lo, hi) = ext[i];
                let (mut l, mut u) = (low - lo, high - hi);
                if j > 0 {
                    let q = lst[j - 1];
                    l = if movable[q] {
                        (ext[q].1 + lo).div_euclid(2) + (lane - lane.div_euclid(2)) - lo
                    } else {
                        ext[q].1 + lane - lo
                    };
                }
                if j + 1 < lst.len() {
                    let q = lst[j + 1];
                    u = if movable[q] {
                        (ext[q].0 + hi).div_euclid(2) - lane.div_euclid(2) - hi
                    } else {
                        ext[q].0 - lane - hi
                    };
                }
                if l > u {
                    band_empty += 1;
                    l = 0;
                    u = 0;
                }
                band[i] = (l, u);
            }
        }
        let mut arrows: BTreeMap<usize, Arr> = BTreeMap::new();
        for (k, ch) in laid.plan.chains.iter().enumerate() {
            if ch.len() < 2 {
                continue;
            }
            let (RKind::Node(left), RKind::Node(right)) =
                (items[ch[0]].kind, items[ch[ch.len() - 1]].kind)
            else {
                continue;
            };
            arrows.insert(
                k,
                Arr {
                    chain: ch.clone(),
                    left,
                    right,
                    border: nodes[left].border,
                    lv1: Vec::new(),
                    ch1: 0,
                    lv: Vec::new(),
                    changes: 0,
                    room: Vec::new(),
                    least: 0,
                    lead: false,
                    free: 0,
                    doglegs: BTreeMap::new(),
                },
            );
        }
        let initials: Vec<usize> = (0..nn)
            .filter(|&i| !g.nodes[i].border && !g.nodes[i].dot && g.nodes[i].initial)
            .collect();
        let page_start = dot_node.is_none() && initials.len() == 1;
        let edges_n = graph.edges.len();
        Some(Work {
            graph,
            laid,
            forward,
            reversed: full.reversed,
            returns,
            knobs,
            port,
            lane,
            track,
            down,
            items,
            slots,
            node_slot,
            dot_node,
            initials,
            page_start,
            nodes,
            loops,
            ext,
            band,
            arrows,
            rets: Vec::new(),
            nlanes: 0,
            portpos: BTreeMap::new(),
            strip: BTreeMap::new(),
            slot_of: BTreeMap::new(),
            minor_side_order: BTreeMap::new(),
            track_of: BTreeMap::new(),
            ntracks: BTreeMap::new(),
            a_of: Vec::new(),
            extra_slot: Vec::new(),
            extra_ch: BTreeMap::new(),
            lane_base: 0,
            free_base: 0,
            b_of: Vec::new(),
            b_first: 0,
            out_arrows: vec![None; edges_n],
            band_empty,
            rings: 0,
            label_squeezed: 0,
            unrepaired: 0,
            repair_rounds: 0,
        })
    }

    pub(super) fn levels_first(&mut self) {
        let mut arrows = std::mem::take(&mut self.arrows);
        for a in arrows.values_mut() {
            let s0 = if a.border {
                self.iv(a.chain[0])
            } else {
                self.end_interval(a.left)
            };
            let (lv1, ch1, _) = self.levels_of(a, s0, self.end_interval(a.right));
            a.lv1 = lv1;
            a.ch1 = ch1;
        }
        self.arrows = arrows;
    }

    pub(super) fn return_lanes(&mut self) {
        let down = self.down;
        let lowest: Vec<usize> = self
            .slots
            .iter()
            .filter_map(|lst| lst.last())
            .filter_map(|&i| match self.items[i].kind {
                RKind::Node(n) => Some(n),
                _ => None,
            })
            .collect();
        let mut rets: Vec<Ret> = self
            .returns
            .iter()
            .map(|&r| {
                let e = &self.graph.edges[r];
                let straight =
                    lowest.contains(&e.from) && !(down && self.nodes[e.from].lp.is_some());
                let (ss, st) = (self.node_slot[e.from] as i64, self.node_slot[e.to] as i64);
                Ret {
                    orig: r,
                    src: e.from,
                    tgt: e.to,
                    cs: 2 * (ss - 1) + i64::from(straight),
                    ct: 2 * (st - 1),
                    chs: ss - 1,
                    cht: st - 1,
                    size: self.lsize(e.lw, e.lh),
                    straight,
                    lane: 0,
                    y: 0,
                    strip: 0,
                    port: 0,
                    xu: 0,
                    xd: 0,
                }
            })
            .collect();
        let mut order_r: Vec<usize> = (0..rets.len()).collect();
        order_r.sort_by_key(|&i| (rets[i].cs - rets[i].ct, rets[i].ct, rets[i].orig));
        for (n_placed, &i) in order_r.iter().enumerate() {
            let mut ln = 1;
            for &j in &order_r[..n_placed] {
                let (q, r) = (&rets[j], &rets[i]);
                if !(q.cs < r.ct || r.cs < q.ct) {
                    ln = ln.max(q.lane + 1);
                }
            }
            rets[i].lane = ln;
        }
        self.nlanes = rets.iter().map(|r| r.lane).max().unwrap_or(0);
        self.rets = rets;
    }
}

fn items_of(laid: &Laid) -> (Vec<RItem>, Vec<Vec<usize>>) {
    let g = &laid.graph;
    let num = geometry::numbers(g, &laid.acyclic, &laid.plan, &laid.chosen, &laid.c);
    let (dmin, minor_of) = if g.down {
        (num.dx, true)
    } else {
        (num.dy, false)
    };
    let mut items = Vec::with_capacity(laid.plan.items.len());
    for (id, it) in laid.plan.items.iter().enumerate() {
        let m = laid.c.get(id).copied().unwrap_or(0.0);
        let item = match it.kind {
            Kind::Node(i) => {
                let (x, y) = num.node_box.get(i).copied().unwrap_or((0.0, 0.0));
                let lo = tenths(if minor_of { x } else { y } + dmin);
                let size = tenths(g.nmin(i));
                RItem {
                    slot: it.slot,
                    c: lo + size.div_euclid(2),
                    lo,
                    hi: lo + size,
                    l0: 0,
                    kind: RKind::Node(i),
                }
            }
            Kind::Pass => {
                let c = tenths(m + dmin);
                RItem {
                    slot: it.slot,
                    c,
                    lo: c,
                    hi: c,
                    l0: 0,
                    kind: RKind::Pass,
                }
            }
            Kind::Label(k) => {
                let c = tenths(m + dmin);
                let (lx, ly) = num.label.get(k).copied().unwrap_or((0.0, 0.0));
                let l0 = tenths(if minor_of { lx } else { ly } + dmin);
                let e = &g.edges[k];
                let lmin = tenths(if g.down { e.lw } else { e.lh });
                RItem {
                    slot: it.slot,
                    c,
                    lo: c.min(l0),
                    hi: c.max(l0 + lmin),
                    l0,
                    kind: RKind::Label(k),
                }
            }
        };
        items.push(item);
    }
    let mut slots: Vec<Vec<usize>> = vec![Vec::new(); laid.plan.slots_n];
    for (id, it) in items.iter().enumerate() {
        if let Some(s) = slots.get_mut(it.slot) {
            s.push(id);
        }
    }
    for s in &mut slots {
        s.sort_by_key(|&i| (items[i].c, i));
    }
    (items, slots)
}

fn compress(ext: &[(i64, i64)], room: i64) -> Vec<i64> {
    let mut order: Vec<usize> = (0..ext.len()).collect();
    order.sort_by_key(|&i| (ext[i].0, i));
    let mut shift = vec![0i64; ext.len()];
    let (mut covered, mut total) = (i64::MIN, 0i64);
    for i in order {
        if covered != i64::MIN && ext[i].0 - covered > room {
            total += ext[i].0 - covered - room;
        }
        shift[i] = total;
        covered = covered.max(ext[i].1);
    }
    shift
}

fn grow_states(graph: &mut Graph) {
    let port = graph.knobs.port;
    let down = graph.down;
    let state = |n: &super::super::Node| !n.border && !n.dot;
    let initials: Vec<usize> = (0..graph.nodes.len())
        .filter(|&i| state(&graph.nodes[i]) && graph.nodes[i].initial)
        .collect();
    let start = if graph.nodes.iter().any(|n| n.dot) || initials.len() != 1 {
        None
    } else {
        initials.first().copied()
    };
    for i in 0..graph.nodes.len() {
        let out = graph.edges.iter().filter(|e| e.from == i).count() as i64;
        let into =
            graph.edges.iter().filter(|e| e.to == i).count() as i64 + i64::from(start == Some(i));
        let need = if graph.nodes[i].dot {
            if out < 2 {
                continue;
            }
            (2 * port).max((out - 1) * port + 2 * MARGIN)
        } else if graph.nodes[i].border {
            continue;
        } else {
            (out.max(into) + 1) * port
        };
        let node = &mut graph.nodes[i];
        let across = if down { &mut node.w } else { &mut node.h };
        if tenths(*across) < need {
            *across = need as f64 / 10.0;
        }
    }
}
