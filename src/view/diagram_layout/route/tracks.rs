use std::collections::{BTreeMap, BTreeSet};

use super::{Arr, Ident, NEAR, ROUNDS, Work};

pub(super) type Piece = (i64, bool, Option<(usize, i64)>);

#[derive(Clone)]
pub(super) struct Shape {
    pub(super) key: (i64, i64),
    pub(super) ident: Ident,
    pub(super) pieces: Vec<Piece>,
}

fn span(j: &Shape) -> (i64, i64) {
    let lo = j.pieces.iter().map(|p| p.0).min().unwrap_or(0);
    let hi = j.pieces.iter().map(|p| p.0).max().unwrap_or(0);
    (lo, hi)
}

pub(super) fn halves(j: &Shape, k: &Shape) -> bool {
    match (j.ident, k.ident) {
        (Ident::A(a, p), Ident::B(b, q)) | (Ident::B(b, q), Ident::A(a, p)) => (a, p) == (b, q),
        _ => false,
    }
}

pub(super) fn near_pairs<'a>(
    j: &'a Shape,
    k: &'a Shape,
) -> impl Iterator<Item = (Piece, Piece)> + 'a {
    j.pieces
        .iter()
        .filter(|p| p.1)
        .flat_map(move |&pj| k.pieces.iter().filter(|p| !p.1).map(move |&pk| (pj, pk)))
}

pub(super) fn close_pairs(js: &[Shape], gap: i64) -> Vec<(usize, usize)> {
    let spans: Vec<(i64, i64)> = js.iter().map(span).collect();
    let mut by_lo: Vec<usize> = (0..js.len()).collect();
    by_lo.sort_by_key(|&i| (spans[i].0, i));
    let mut out = Vec::new();
    for (a, &x) in by_lo.iter().enumerate() {
        for &y in &by_lo[a + 1..] {
            if spans[y].0 >= spans[x].1 + gap {
                break;
            }
            out.push((x.min(y), x.max(y)));
        }
    }
    out
}

pub(super) fn in_track_order(pairs: Vec<(usize, usize)>, order: &[usize]) -> Vec<(usize, usize)> {
    let mut pos = vec![0usize; order.len()];
    for (t, &x) in order.iter().enumerate() {
        pos[x] = t;
    }
    let mut out: Vec<(usize, usize)> = pairs
        .into_iter()
        .map(|(x, y)| (pos[x].min(pos[y]), pos[x].max(pos[y])))
        .collect();
    out.sort_unstable();
    out
}

fn cost(j: &Shape, k: &Shape, lane: i64) -> i64 {
    let (sj, sk) = (span(j), span(k));
    let mut c = j
        .pieces
        .iter()
        .filter(|p| p.1 && sk.0 < p.0 && p.0 < sk.1)
        .count() as i64;
    c += k
        .pieces
        .iter()
        .filter(|p| !p.1 && sj.0 < p.0 && p.0 < sj.1)
        .count() as i64;
    c *= lane;
    for (pj, pk) in near_pairs(j, k) {
        let d = (pj.0 - pk.0).abs();
        if d < NEAR {
            c += 100 * lane;
        }
        if d < lane {
            c += 10 * (lane - d);
        }
    }
    c
}

#[cfg(feature = "test-hooks")]
fn assign_every_pair(js: &[Shape], lane: i64) -> (Vec<usize>, usize) {
    let n = js.len();
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indeg = vec![0usize; n];
    let mut into: Vec<Vec<(usize, i64)>> = vec![Vec::new(); n];
    for x in 0..n {
        for y in x + 1..n {
            let (cx, cy) = (cost(&js[x], &js[y], lane), cost(&js[y], &js[x], lane));
            if cx < cy {
                succ[x].push(y);
                indeg[y] += 1;
                into[y].push((x, cy - cx));
            } else if cy < cx {
                succ[y].push(x);
                indeg[x] += 1;
                into[x].push((y, cx - cy));
            }
        }
    }
    let mut left = vec![true; n];
    let mut order = Vec::with_capacity(n);
    let mut rings = 0;
    for _ in 0..n {
        let ready: Vec<usize> = (0..n).filter(|&x| left[x] && indeg[x] == 0).collect();
        let pick = if ready.is_empty() {
            rings += 1;
            (0..n).filter(|&q| left[q]).min_by_key(|&q| {
                let w: i64 = into[q]
                    .iter()
                    .filter(|(p, _)| left[*p])
                    .map(|(_, w)| w)
                    .sum();
                (w, js[q].key, q)
            })
        } else {
            ready.into_iter().min_by_key(|&q| (js[q].key, q))
        };
        let Some(x) = pick else { break };
        left[x] = false;
        order.push(x);
        for &y in &succ[x] {
            indeg[y] = indeg[y].saturating_sub(1);
        }
    }
    (order, rings)
}

#[cfg(feature = "test-hooks")]
fn check_skipped_pairs(js: &[Shape]) {
    let close: BTreeSet<(usize, usize)> = close_pairs(js, NEAR).into_iter().collect();
    for x in 0..js.len() {
        for y in x + 1..js.len() {
            if !close.contains(&(x, y)) {
                let near = near_pairs(&js[x], &js[y])
                    .chain(near_pairs(&js[y], &js[x]))
                    .any(|(p, q)| (p.0 - q.0).abs() < NEAR);
                assert!(
                    !near,
                    "the repair skipped a pair of jogs with runs nearer than NEAR"
                );
            }
        }
    }
}

fn assign(js: &[Shape], lane: i64) -> (Vec<usize>, usize) {
    let result = assign_close_pairs(js, lane);
    #[cfg(feature = "test-hooks")]
    {
        assert_eq!(
            result,
            assign_every_pair(js, lane),
            "the track order of the close pairs differs from every pair's"
        );
        check_skipped_pairs(js);
    }
    result
}

fn assign_close_pairs(js: &[Shape], lane: i64) -> (Vec<usize>, usize) {
    let n = js.len();
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indeg = vec![0usize; n];
    let mut into: Vec<Vec<(usize, i64)>> = vec![Vec::new(); n];
    for (x, y) in close_pairs(js, NEAR.max(lane)) {
        let (cx, cy) = (cost(&js[x], &js[y], lane), cost(&js[y], &js[x], lane));
        if cx < cy {
            succ[x].push(y);
            indeg[y] += 1;
            into[y].push((x, cy - cx));
        } else if cy < cx {
            succ[y].push(x);
            indeg[x] += 1;
            into[x].push((y, cx - cy));
        }
    }
    let mut left = vec![true; n];
    let mut order = Vec::with_capacity(n);
    let mut rings = 0;
    let mut ready: BTreeSet<((i64, i64), usize)> = (0..n)
        .filter(|&x| indeg[x] == 0)
        .map(|x| (js[x].key, x))
        .collect();
    for _ in 0..n {
        let pick = match ready.pop_first() {
            Some((_, x)) => Some(x),
            None => {
                rings += 1;
                (0..n).filter(|&q| left[q]).min_by_key(|&q| {
                    let w: i64 = into[q]
                        .iter()
                        .filter(|(p, _)| left[*p])
                        .map(|(_, w)| w)
                        .sum();
                    (w, js[q].key, q)
                })
            }
        };
        let Some(x) = pick else { break };
        left[x] = false;
        order.push(x);
        for &y in &succ[x] {
            if indeg[y] > 0 {
                indeg[y] -= 1;
                if indeg[y] == 0 && left[y] {
                    ready.insert((js[y].key, y));
                }
            }
        }
    }
    (order, rings)
}

fn move_run(
    arrows: &mut BTreeMap<usize, Arr>,
    lane: i64,
    mover: Option<(usize, i64)>,
    away: i64,
) -> bool {
    let Some((k, pos)) = mover else { return false };
    let Some(a) = arrows.get_mut(&k) else {
        return false;
    };
    if pos < 0 {
        return false;
    }
    let pos = pos as usize;
    let Some(&(f, l, lo, hi)) = a.room.get(pos) else {
        return false;
    };
    if hi == lo {
        return false;
    }
    let cur = a.lv[pos];
    let mut options: Vec<i64> = [away - lane, away + lane]
        .into_iter()
        .filter(|&v| lo <= v && v <= hi)
        .collect();
    if options.is_empty() {
        let v = if (lo - away).abs() > (hi - away).abs() {
            lo
        } else {
            hi
        };
        if (v - away).abs() < NEAR {
            return false;
        }
        options.push(v);
    }
    let Some(v) = options.into_iter().min_by_key(|&x| ((x - cur).abs(), x)) else {
        return false;
    };
    for i in f..=l {
        a.lv[i] = v;
    }
    true
}

impl Work {
    fn shapes(&self) -> BTreeMap<i64, Vec<Shape>> {
        let mut out: BTreeMap<i64, Vec<Shape>> = BTreeMap::new();
        for (&k, a) in &self.arrows {
            let (ch, lv) = (&a.chain, &a.lv);
            for i in 0..ch.len() - 1 {
                if lv[i] != lv[i + 1] {
                    let (aa, bb) = (lv[i], lv[i + 1]);
                    out.entry(self.items[ch[i]].slot as i64)
                        .or_default()
                        .push(Shape {
                            key: if bb < aa { (0, aa) } else { (1, -aa) },
                            ident: Ident::A(k, i as i64),
                            pieces: vec![
                                (aa, false, Some((k, i as i64))),
                                (bb, true, Some((k, i as i64 + 1))),
                            ],
                        });
                }
            }
            if a.lead {
                out.entry(self.items[ch[0]].slot as i64 - 1)
                    .or_default()
                    .push(Shape {
                        key: (1, -a.free),
                        ident: Ident::A(k, -1),
                        pieces: vec![(a.free, false, None), (lv[0], true, Some((k, 0)))],
                    });
            }
        }
        if let Some((c, p)) = self.start_channel() {
            out.entry(c).or_default().push(Shape {
                key: (9, 0),
                ident: Ident::S,
                pieces: vec![(p, true, None)],
            });
        }
        for (i, r) in self.rets.iter().enumerate() {
            if !r.straight {
                out.entry(r.chs).or_default().push(Shape {
                    key: (2, r.lane as i64),
                    ident: Ident::D(i),
                    pieces: vec![(r.y, false, None), (r.strip, true, None)],
                });
            }
            out.entry(r.cht).or_default().push(Shape {
                key: (3, -(r.lane as i64)),
                ident: Ident::U(i),
                pieces: vec![(r.y, true, None), (r.port, true, None)],
            });
        }
        out
    }

    pub(super) fn tracks(&mut self) {
        let lane = self.lane;
        let mut jogs = BTreeMap::new();
        let mut orders: BTreeMap<i64, (Vec<usize>, usize)> = BTreeMap::new();
        for rnd in 0..=ROUNDS {
            jogs = self.shapes();
            orders = jogs.iter().map(|(&s, js)| (s, assign(js, lane))).collect();
            if rnd == ROUNDS {
                break;
            }
            let mut moved = false;
            for (s, js) in &jogs {
                let order = &orders[s].0;
                for (i, j) in in_track_order(close_pairs(js, NEAR), order) {
                    {
                        let (jj, kk) = (&js[order[i]], &js[order[j]]);
                        for (pj, pk) in near_pairs(jj, kk) {
                            if (pj.0 - pk.0).abs() < NEAR {
                                let arrows = &mut self.arrows;
                                let done = move_run(arrows, lane, pj.2, pk.0)
                                    || move_run(arrows, lane, pk.2, pj.0)
                                    || near_pairs(kk, jj).any(|(qk, qj)| {
                                        move_run(arrows, lane, qk.2, qj.0)
                                            || move_run(arrows, lane, qj.2, qk.0)
                                    });
                                if done {
                                    moved = true;
                                }
                            }
                        }
                    }
                }
            }
            if !moved {
                break;
            }
            self.repair_rounds = rnd + 1;
        }
        self.dogleg(&mut jogs, &mut orders);
        for (&s, js) in &jogs {
            let (order, rings) = &orders[&s];
            self.rings += rings;
            for (i, j) in in_track_order(close_pairs(js, NEAR), order) {
                if !halves(&js[order[i]], &js[order[j]])
                    && near_pairs(&js[order[i]], &js[order[j]])
                        .any(|(pj, pk)| (pj.0 - pk.0).abs() < NEAR)
                {
                    self.unrepaired += 1;
                }
            }
            for (t, &x) in order.iter().enumerate() {
                self.track_of.insert(js[x].ident, (s, t));
            }
            self.ntracks.insert(s, js.len() as i64);
        }
    }
}
