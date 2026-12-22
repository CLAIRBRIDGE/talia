use super::items::Plan;
use super::{EXACT_MAX, Graph, Item, Kind};

pub(super) struct Chosen {
    pub(super) slots: Vec<Vec<usize>>,
    pub(super) crossings: usize,
    pub(super) exact: bool,
}

fn crossings(segs: &[(usize, usize)], pos: &[f64]) -> usize {
    let mut c = 0;
    for i in 0..segs.len() {
        for j in i + 1..segs.len() {
            let (a, b) = segs[i];
            let (x, y) = segs[j];
            if (pos[a] - pos[x]) * (pos[b] - pos[y]) < 0.0 {
                c += 1;
            }
        }
    }
    c
}

fn total(segs: &[Vec<(usize, usize)>], pos: &[f64]) -> usize {
    segs.iter().map(|s| crossings(s, pos)).sum::<usize>()
}

fn permutations(k: usize) -> Vec<Vec<usize>> {
    fn go(rest: &mut Vec<usize>, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if rest.is_empty() {
            out.push(cur.clone());
            return;
        }
        for i in 0..rest.len() {
            let v = rest.remove(i);
            cur.push(v);
            go(rest, cur, out);
            cur.pop();
            rest.insert(i, v);
        }
    }
    let mut out = Vec::new();
    go(&mut (0..k).collect(), &mut Vec::new(), &mut out);
    out
}

fn optimise(plan: &Plan, s: usize, slots: &mut [Vec<usize>], pos: &mut [f64]) {
    let items = &plan.items;
    let segs = &plan.segs;
    let list = slots[s].clone();
    let k = list.len();
    if k < 2 {
        return;
    }
    let near: Vec<&Vec<(usize, usize)>> = [s.checked_sub(1).map(|p| &segs[p]), Some(&segs[s])]
        .into_iter()
        .flatten()
        .collect();
    if k <= EXACT_MAX {
        let mut best: Option<(usize, usize, Vec<usize>)> = None;
        for perm in permutations(k) {
            for (j, &p) in perm.iter().enumerate() {
                pos[list[p]] = j as f64;
            }
            let c: usize = near.iter().map(|sg| crossings(sg, pos)).sum();
            let moved: usize = perm.iter().enumerate().map(|(j, &p)| j.abs_diff(p)).sum();
            if best
                .as_ref()
                .is_none_or(|(bc, bm, _)| (c, moved) < (*bc, *bm))
            {
                best = Some((c, moved, perm));
            }
        }
        let perm = best.map(|b| b.2).unwrap_or_default();
        let ordered: Vec<usize> = perm.iter().map(|&p| list[p]).collect();
        for (j, &id) in ordered.iter().enumerate() {
            pos[id] = j as f64;
        }
        slots[s] = ordered;
    } else {
        let bary = |id: usize, pos: &[f64]| {
            let nb: Vec<usize> = items[id]
                .prev
                .iter()
                .chain(items[id].next.iter())
                .copied()
                .collect();
            if nb.is_empty() {
                pos[id]
            } else {
                nb.iter().map(|&q| pos[q]).sum::<f64>() / nb.len() as f64
            }
        };
        let keys: Vec<f64> = list.iter().map(|&id| bary(id, pos)).collect();
        let mut idx: Vec<usize> = (0..k).collect();
        idx.sort_by(|&a, &b| keys[a].total_cmp(&keys[b]).then(a.cmp(&b)));
        let ordered: Vec<usize> = idx.iter().map(|&j| list[j]).collect();
        for (j, &id) in ordered.iter().enumerate() {
            pos[id] = j as f64;
        }
        slots[s] = ordered;
    }
}

struct Search<'a> {
    start: &'a [Vec<usize>],
    perms: &'a [Vec<Vec<usize>>],
    segs: &'a [Vec<(usize, usize)>],
    pos: Vec<f64>,
    choice: Vec<usize>,
    best: ((usize, usize), Vec<usize>),
    work: usize,
}

const WORK: usize = 400_000;

fn go(st: &mut Search, s: usize, cost: (usize, usize)) {
    if s == st.start.len() {
        if cost < st.best.0 {
            st.best = (cost, st.choice.clone());
        }
        return;
    }
    let list = &st.start[s];
    let mut kids: Vec<((usize, usize), usize)> = Vec::with_capacity(st.perms[s].len());
    for (pi, perm) in st.perms[s].iter().enumerate() {
        st.work += 1;
        for (j, &p) in perm.iter().enumerate() {
            st.pos[list[p]] = j as f64;
        }
        let c = if s > 0 {
            crossings(&st.segs[s - 1], &st.pos)
        } else {
            0
        };
        let m: usize = perm.iter().enumerate().map(|(j, &p)| j.abs_diff(p)).sum();
        kids.push(((cost.0 + c, cost.1 + m), pi));
    }
    kids.sort();
    for (k, pi) in kids {
        if k >= st.best.0 || st.work > WORK {
            break;
        }
        for (j, &p) in st.perms[s][pi].iter().enumerate() {
            st.pos[list[p]] = j as f64;
        }
        st.choice[s] = pi;
        go(st, s + 1, k);
    }
}

pub(super) fn choose(graph: &Graph, rank: &[usize], plan: &Plan) -> Chosen {
    let n = graph.nodes.len();
    let items = &plan.items;
    let segs = &plan.segs;
    let slots_n = plan.slots_n;
    let tie = |it: &Item| match it.kind {
        Kind::Node(i) => rank[i] as f64,
        Kind::Pass | Kind::Label(_) => n as f64,
    };
    let mut slots: Vec<Vec<usize>> = vec![Vec::new(); slots_n];
    for (id, it) in items.iter().enumerate() {
        slots[it.slot].push(id);
    }
    let mut pos = vec![0.0f64; items.len()];
    slots[0].sort_by(|&a, &b| tie(&items[a]).total_cmp(&tie(&items[b])));
    for (j, &id) in slots[0].iter().enumerate() {
        pos[id] = j as f64;
    }
    for list in slots.iter_mut().skip(1) {
        let bary = |id: usize| {
            let p = &items[id].prev;
            if p.is_empty() {
                f64::MAX
            } else {
                p.iter().map(|&q| pos[q]).sum::<f64>() / p.len() as f64
            }
        };
        list.sort_by(|&a, &b| {
            bary(a)
                .total_cmp(&bary(b))
                .then(tie(&items[a]).total_cmp(&tie(&items[b])))
        });
        for (j, &id) in list.iter().enumerate() {
            pos[id] = j as f64;
        }
    }
    let start = slots.clone();
    let mut best = (total(segs, &pos), slots.clone(), pos.clone());
    for _ in 0..8 {
        for s in 0..slots_n {
            optimise(plan, s, &mut slots, &mut pos);
        }
        for s in (0..slots_n).rev() {
            optimise(plan, s, &mut slots, &mut pos);
        }
        let t = total(segs, &pos);
        if t < best.0 {
            best = (t, slots.clone(), pos.clone());
        } else {
            break;
        }
    }
    let moved_of = |s: usize, list: &[usize]| -> usize {
        list.iter()
            .enumerate()
            .map(|(j, id)| j.abs_diff(start[s].iter().position(|x| x == id).unwrap_or(j)))
            .sum()
    };
    let sweep_moved: usize = (0..slots_n).map(|s| moved_of(s, &best.1[s])).sum();
    let mut exact = false;
    let mut final_slots = best.1.clone();
    let mut final_cost = (best.0, sweep_moved);
    if start.iter().all(|l| l.len() <= EXACT_MAX) {
        let perms: Vec<Vec<Vec<usize>>> = start.iter().map(|l| permutations(l.len())).collect();
        let mut st = Search {
            start: &start,
            perms: &perms,
            segs,
            pos: pos.clone(),
            choice: vec![0; slots_n],
            best: (final_cost, Vec::new()),
            work: 0,
        };
        go(&mut st, 0, (0, 0));
        exact = st.work <= WORK;
        if !st.best.1.is_empty() {
            final_cost = st.best.0;
            final_slots = (0..slots_n)
                .map(|s| {
                    perms[s][st.best.1[s]]
                        .iter()
                        .map(|&p| start[s][p])
                        .collect()
                })
                .collect();
        }
    }
    Chosen {
        slots: final_slots,
        crossings: final_cost.0,
        exact,
    }
}
