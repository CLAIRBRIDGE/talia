use super::{
    Arrow, DOT, DOT_REACH, End, Ident, LIFT, LOOP_ALONG, LOOP_FAR, PAD, Routed, Side, What, Work,
};

impl Work {
    pub(super) fn return_labels(&mut self) {
        for ri in 0..self.rets.len() {
            let r = &self.rets[ri];
            let (la, lc) = r.size;
            if la <= 0 || lc <= 0 {
                continue;
            }
            let (lo, hi) = (r.xu + self.lane, r.xd - self.lane);
            let mut cuts: Vec<i64> = self
                .rets
                .iter()
                .enumerate()
                .filter(|(qi, q)| *qi != ri && q.lane >= r.lane)
                .flat_map(|(_, q)| [q.xu, q.xd])
                .filter(|&x| lo < x && x < hi)
                .collect();
            cuts.sort_unstable();
            let mut free = Vec::new();
            let mut a0 = lo;
            for x in cuts {
                free.push((a0, x - self.lane));
                a0 = x + self.lane;
            }
            free.push((a0, hi));
            let mid = (r.xu + r.xd).div_euclid(2);
            let mut best: Option<i64> = None;
            for (f0, f1) in free {
                if f1 - f0 >= la {
                    let cx = mid
                        .max(f0 + la.div_euclid(2))
                        .min(f1 - (la - la.div_euclid(2)));
                    if best.is_none_or(|b| (cx - mid).abs() < (b - mid).abs()) {
                        best = Some(cx);
                    }
                }
            }
            let best = best.unwrap_or_else(|| {
                self.label_squeezed += 1;
                mid
            });
            if let Some(a) = self.out_arrows[r.orig].as_mut() {
                a.label = Some([
                    best - la.div_euclid(2),
                    r.y - LIFT - lc,
                    best - la.div_euclid(2) + la,
                    r.y - LIFT,
                ]);
            }
        }
    }

    pub(super) fn draw_loops(&mut self) {
        for &k in &self.loops {
            let e = &self.laid.graph.edges[k];
            let node = e.from;
            let n = &self.nodes[node];
            let (la, lc) = self.lsize(e.lw, e.lh);
            let mid = (n.maj0 + n.maj1).div_euclid(2);
            let po = self.portpos.get(&What::Loop(k, 0)).copied().unwrap_or(n.c);
            let pi = self.portpos.get(&What::Loop(k, 1)).copied().unwrap_or(n.c);
            let (pts, label, sides_) = if self.down {
                let far = self
                    .strip
                    .get(&What::Loop(k, 0))
                    .copied()
                    .unwrap_or(n.hi + 2 * self.lane);
                (
                    vec![
                        (po, n.hi),
                        (po, far),
                        (n.maj0 - LOOP_ALONG, far),
                        (n.maj0 - LOOP_ALONG, pi),
                        (n.maj0, pi),
                    ],
                    (la > 0 && lc > 0).then(|| {
                        [
                            mid - la.div_euclid(2),
                            far + LIFT,
                            mid - la.div_euclid(2) + la,
                            far + LIFT + lc,
                        ]
                    }),
                    (Side::MnrP, Side::MajM),
                )
            } else {
                let far = self
                    .strip
                    .get(&What::Loop(k, 1))
                    .copied()
                    .unwrap_or(n.lo - LOOP_FAR);
                (
                    vec![
                        (n.maj1, po),
                        (n.maj1 + LOOP_ALONG, po),
                        (n.maj1 + LOOP_ALONG, far),
                        (pi, far),
                        (pi, n.lo),
                    ],
                    (la > 0 && lc > 0).then(|| {
                        [
                            mid - la.div_euclid(2),
                            far - LIFT - lc,
                            mid - la.div_euclid(2) + la,
                            far - LIFT,
                        ]
                    }),
                    (Side::MajP, Side::MnrM),
                )
            };
            self.out_arrows[self.forward[k]] = Some(Arrow {
                points: pts,
                out: End {
                    side: sides_.0,
                    state: node,
                    slot: self.slot_of.get(&What::Loop(k, 0)).copied().unwrap_or(0),
                },
                into: End {
                    side: sides_.1,
                    state: node,
                    slot: self.slot_of.get(&What::Loop(k, 1)).copied().unwrap_or(0),
                },
                tracks: Vec::new(),
                label,
                back: false,
                lane: 0,
                self_loop: true,
                changes: 0,
                least: 0,
            });
        }
    }

    pub(super) fn finish(self) -> Routed {
        let start_at = self.page_start.then(|| {
            let n = &self.nodes[self.initials[0]];
            let p = self.portpos.get(&What::Start).copied().unwrap_or(n.c);
            let at = match (self.start_channel(), self.track_of.get(&Ident::S)) {
                (Some(_), Some(&(c, t))) => self.track_maj(c, t),
                _ => n.maj0 - DOT_REACH,
            };
            (at, p, n.maj0)
        });
        let down = self.down;
        let mut out_arrows = self.out_arrows;
        let nodes = self.nodes;
        let xy = |p: (i64, i64)| if down { (p.1, p.0) } else { p };
        let box_xy = |b: [i64; 4]| if down { [b[1], b[0], b[3], b[2]] } else { b };
        for a in out_arrows.iter_mut().flatten() {
            let mut out: Vec<(i64, i64)> = Vec::with_capacity(a.points.len());
            for p in a.points.iter().map(|&p| xy(p)) {
                if out.last() == Some(&p) {
                    continue;
                }
                let n = out.len();
                if n >= 2
                    && ((out[n - 2].0 == out[n - 1].0 && out[n - 1].0 == p.0)
                        || (out[n - 2].1 == out[n - 1].1 && out[n - 1].1 == p.1))
                {
                    out[n - 1] = p;
                } else {
                    out.push(p);
                }
            }
            a.points = out;
            a.label = a.label.map(box_xy);
        }
        let mut boxes: Vec<[i64; 4]> = nodes
            .iter()
            .map(|n| box_xy([n.maj0, n.lo, n.maj1, n.hi]))
            .collect();
        let mut dot = None;
        let mut start = None;
        if let Some((at, p, maj0)) = start_at {
            dot = Some(xy((at, p)));
            start = Some(vec![xy((at + DOT / 2 + 20, p)), xy((maj0, p))]);
        }
        if let Some(d) = self.dot_node {
            let n = &nodes[d];
            dot = Some(xy(((n.maj0 + n.maj1).div_euclid(2), n.c)));
        }
        for a in out_arrows.iter().flatten() {
            if a.out.side == Side::Frame
                && let (Some(b), Some(&(x, y))) = (boxes.get_mut(a.out.state), a.points.first())
            {
                *b = [x, y, x, y];
            }
        }
        let mut content: Vec<(i64, i64)> = Vec::new();
        for b in &boxes {
            content.push((b[0], b[1]));
            content.push((b[2], b[3]));
        }
        for a in out_arrows.iter().flatten() {
            content.extend(&a.points);
            if let Some(b) = a.label {
                content.push((b[0], b[1]));
                content.push((b[2], b[3]));
            }
        }
        if let Some((x, y)) = dot {
            content.push((x - DOT / 2, y - DOT / 2));
            content.push((x + DOT / 2, y + DOT / 2));
        }
        if let Some(s) = &start {
            content.extend(s);
        }
        let minx = content.iter().map(|p| p.0).min().unwrap_or(PAD);
        let miny = content.iter().map(|p| p.1).min().unwrap_or(PAD);
        let (sx, sy) = ((PAD - minx).max(0), (PAD - miny).max(0));
        let mv = |p: (i64, i64)| (p.0 + sx, p.1 + sy);
        for a in out_arrows.iter_mut().flatten() {
            a.points.iter_mut().for_each(|p| *p = mv(*p));
            a.label = a
                .label
                .map(|b| [b[0] + sx, b[1] + sy, b[2] + sx, b[3] + sy]);
        }
        for b in &mut boxes {
            *b = [b[0] + sx, b[1] + sy, b[2] + sx, b[3] + sy];
        }
        let dot = dot.map(mv);
        let start = start.map(|s| s.into_iter().map(mv).collect::<Vec<_>>());
        let maxx = content.iter().map(|p| p.0).max().unwrap_or(0);
        let maxy = content.iter().map(|p| p.1).max().unwrap_or(0);
        let size = (maxx + sx + PAD, maxy + sy + PAD);

        Routed {
            reversed: self.reversed,
            graph: self.graph,
            laid: self.laid,
            forward: self.forward,
            knobs: self.knobs,
            down,
            size,
            nodes: boxes,
            arrows: out_arrows,
            dot,
            start,
            lanes: self.nlanes,
            band_empty: self.band_empty,
            rings: self.rings,
            label_squeezed: self.label_squeezed,
            unrepaired: self.unrepaired,
            repair_rounds: self.repair_rounds,
        }
    }
}
