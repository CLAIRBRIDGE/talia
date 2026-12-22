use super::items::Plan;
use super::{Graph, HELD, Item, Kind};

fn gap(graph: &Graph, a: &Item, b: &Item) -> f64 {
    let both = matches!(a.kind, Kind::Node(_)) && matches!(b.kind, Kind::Node(_));
    a.hi + b.lo
        + if both {
            graph.node_sep
        } else {
            graph.dummy_sep
        }
}

fn project(desired: &[f64], gaps: &[f64]) -> Vec<f64> {
    let mut off = vec![0.0; desired.len()];
    for i in 1..desired.len() {
        off[i] = off[i - 1] + gaps[i - 1];
    }
    let mut blocks: Vec<(f64, usize)> = Vec::new();
    for i in 0..desired.len() {
        blocks.push((desired[i] - off[i], 1));
        while blocks.len() > 1 {
            let (s2, n2) = blocks[blocks.len() - 1];
            let (s1, n1) = blocks[blocks.len() - 2];
            if s1 / n1 as f64 > s2 / n2 as f64 {
                blocks.pop();
                let last = blocks.len() - 1;
                blocks[last] = (s1 + s2, n1 + n2);
            } else {
                break;
            }
        }
    }
    let mut out = Vec::with_capacity(desired.len());
    for (s, k) in blocks {
        for _ in 0..k {
            out.push(s / k as f64);
        }
    }
    out.iter().zip(off.iter()).map(|(y, o)| y + o).collect()
}

fn fit(graph: &Graph, items: &[Item], list: &[usize], side: i8, c: &[f64]) -> (Vec<f64>, Vec<f64>) {
    let wanted: Vec<f64> = list
        .iter()
        .map(|&id| {
            let it = &items[id];
            let nb: Vec<usize> = match side {
                -1 => it.prev.clone(),
                1 => it.next.clone(),
                _ => it.prev.iter().chain(it.next.iter()).copied().collect(),
            };
            if nb.is_empty() {
                c[id]
            } else {
                nb.iter().map(|&q| c[q]).sum::<f64>() / nb.len() as f64
            }
        })
        .collect();
    let gaps: Vec<f64> = list
        .windows(2)
        .map(|w| gap(graph, &items[w[0]], &items[w[1]]))
        .collect();
    let mut desired = wanted.clone();
    if let Some(w) = graph.max_minor {
        let mut off = vec![0.0; list.len()];
        for j in 1..list.len() {
            off[j] = off[j - 1] + gaps[j - 1];
        }
        let first_lo = items[list[0]].lo;
        let last = list.len() - 1;
        let tail = off[last] + items[list[last]].hi;
        for j in 0..list.len() {
            let lo_b = first_lo + off[j];
            let hi_b = w - (tail - off[j]);
            desired[j] = desired[j].min(hi_b).max(lo_b);
        }
    }
    let placed = project(&desired, &gaps);
    (wanted, placed)
}

fn place_slot(
    graph: &Graph,
    items: &[Item],
    slots: &[Vec<usize>],
    s: usize,
    side: i8,
    c: &mut [f64],
) {
    let list = &slots[s];
    if list.is_empty() {
        return;
    }
    let (_, placed) = fit(graph, items, list, side, c);
    for (j, &id) in list.iter().enumerate() {
        c[id] = placed[j];
    }
}

pub(super) fn place(graph: &Graph, plan: &Plan, slots: &[Vec<usize>]) -> Vec<f64> {
    let items = &plan.items;
    let chains = &plan.chains;
    let slots_n = plan.slots_n;
    let mut c = vec![0.0f64; items.len()];
    for list in slots {
        let mut y = 0.0;
        for (j, &id) in list.iter().enumerate() {
            if j > 0 {
                y += gap(graph, &items[list[j - 1]], &items[id]);
            }
            c[id] = y;
        }
    }
    for round in 0..16 {
        if round % 2 == 0 {
            for s in 1..slots_n {
                place_slot(graph, items, slots, s, -1, &mut c);
            }
        } else {
            for s in (0..slots_n.saturating_sub(1)).rev() {
                place_slot(graph, items, slots, s, 1, &mut c);
            }
        }
    }
    for s in 0..slots_n {
        place_slot(graph, items, slots, s, 0, &mut c);
    }

    let mut position = vec![0usize; items.len()];
    for list in slots {
        for (j, &id) in list.iter().enumerate() {
            position[id] = j;
        }
    }
    let mut long: Vec<usize> = (0..chains.len()).filter(|&k| chains[k].len() > 3).collect();
    long.sort_by_key(|&k| std::cmp::Reverse(chains[k].len()));
    for _ in 0..4 {
        for &k in &long {
            let chain = &chains[k];
            let mut line: Vec<f64> = chain.iter().map(|&id| c[id]).collect();
            line.sort_by(|a, b| a.total_cmp(b));
            let target = line[line.len() / 2];
            for &id in &chain[1..chain.len() - 1] {
                let list = &slots[items[id].slot];
                let j = position[id];
                let mut lo = f64::NEG_INFINITY;
                let mut hi = f64::INFINITY;
                if j > 0 {
                    lo = c[list[j - 1]] + gap(graph, &items[list[j - 1]], &items[id]);
                } else if graph.max_minor.is_some() {
                    lo = items[id].lo;
                }
                if j + 1 < list.len() {
                    hi = c[list[j + 1]] - gap(graph, &items[id], &items[list[j + 1]]);
                } else if let Some(w) = graph.max_minor {
                    hi = w - items[id].hi;
                }
                if lo <= hi {
                    c[id] = target.clamp(lo, hi);
                }
            }
        }
    }
    c
}

pub(super) fn label_sides(graph: &Graph, plan: &mut Plan, slots: &[Vec<usize>], c: &[f64]) -> bool {
    let misfit = |items: &[Item], list: &[usize]| {
        let (wanted, placed) = fit(graph, items, list, 0, c);
        wanted
            .iter()
            .zip(&placed)
            .map(|(w, p)| (p - w) * (p - w))
            .sum::<f64>()
    };
    let mut moved = false;
    for list in slots {
        let labels: Vec<(usize, usize)> = list
            .iter()
            .filter_map(|&id| match plan.items[id].kind {
                Kind::Label(k) => Some((id, k)),
                _ => None,
            })
            .collect();
        if labels.is_empty() {
            continue;
        }
        let mut best = misfit(&plan.items, list);
        for _ in 0..labels.len() {
            let mut better = false;
            for &(id, k) in &labels {
                let it = &mut plan.items[id];
                std::mem::swap(&mut it.lo, &mut it.hi);
                let cost = misfit(&plan.items, list);
                if cost < best - HELD {
                    best = cost;
                    plan.after[k] = !plan.after[k];
                    better = true;
                    moved = true;
                } else {
                    let it = &mut plan.items[id];
                    std::mem::swap(&mut it.lo, &mut it.hi);
                }
            }
            if !better {
                break;
            }
        }
    }
    moved
}
