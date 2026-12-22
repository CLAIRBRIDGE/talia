use super::{
    Arrow, DOT, DOT_REACH, End, Ident, LABEL_PAD, LOOP_WIDEN, MINCH, PAD, RKind, Side, What, Work,
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Place {
    Channel(i64),
    Slot(i64),
}

enum Grow {
    Slot(usize, i64),
    Channel(i64, i64),
}

fn grow_between(p: Place, q: Place, d: i64) -> Option<Grow> {
    match (p, q) {
        (Place::Channel(c1), Place::Channel(c2)) if c1 < c2 => {
            Some(Grow::Slot((c1 + 1) as usize, d))
        }
        (Place::Channel(c1), Place::Slot(s2)) if s2 > c1 + 1 => {
            Some(Grow::Slot((c1 + 1) as usize, d))
        }
        (Place::Channel(c1), Place::Slot(s2)) if s2 == c1 + 1 => {
            Some(Grow::Slot(s2 as usize, 2 * d))
        }
        (Place::Slot(s1), Place::Channel(c2)) if c2 > s1 => Some(Grow::Slot((s1 + 1) as usize, d)),
        (Place::Slot(s1), Place::Channel(c2)) if c2 == s1 => Some(Grow::Channel(c2, 2 * d)),
        (Place::Slot(s1), Place::Slot(s2)) if s2 > s1 + 1 => Some(Grow::Slot((s1 + 1) as usize, d)),
        (Place::Slot(s1), Place::Slot(s2)) if s2 == s1 + 1 => Some(Grow::Channel(s1, d)),
        _ => None,
    }
}

impl Work {
    fn chw(&self, s: i64) -> i64 {
        let n = self.ntracks.get(&s).copied().unwrap_or(0);
        if s == -1 && n == 0 {
            0
        } else {
            MINCH.max((n + 1) * self.track) + self.extra_ch.get(&s).copied().unwrap_or(0)
        }
    }

    fn b_at(&self, s: i64) -> i64 {
        if s < 0 {
            self.b_first
        } else {
            self.b_of[s as usize]
        }
    }

    pub(super) fn track_maj(&self, s: i64, t: usize) -> i64 {
        let n = self.ntracks.get(&s).copied().unwrap_or(1);
        self.b_at(s) + (self.chw(s) - (n - 1) * self.track).div_euclid(2) + t as i64 * self.track
    }

    fn slot_widths(&self) -> Vec<i64> {
        let mut width = vec![0i64; self.slots.len()];
        for it in &self.items {
            match it.kind {
                RKind::Node(i) => {
                    let n = &self.nodes[i];
                    let mut w = n.majsize;
                    if let Some(k) = n.lp {
                        let e = &self.laid.graph.edges[k];
                        w = (w + 2 * LOOP_WIDEN).max(self.lsize(e.lw, e.lh).0 + 100);
                    }
                    width[it.slot] = width[it.slot].max(w);
                }
                RKind::Label(k) => {
                    let e = &self.laid.graph.edges[k];
                    let (la, lc) = self.lsize(e.lw, e.lh);
                    if la > 0 && lc > 0 {
                        width[it.slot] = width[it.slot].max(la + 2 * LABEL_PAD);
                    }
                }
                RKind::Pass => {}
            }
        }
        width
    }

    fn set_places(&mut self, base: &[i64]) {
        let mut a_of = Vec::with_capacity(base.len());
        let mut b_of = Vec::with_capacity(base.len());
        let mut at = PAD + if self.page_start { DOT_REACH + DOT } else { 0 };
        self.b_first = at;
        at += self.chw(-1);
        for (s, w) in base.iter().enumerate() {
            let w = w + self.extra_slot[s];
            a_of.push(at);
            b_of.push(at + w);
            at += w + self.chw(s as i64);
        }
        self.a_of = a_of;
        self.b_of = b_of;
        for (i, n) in self.nodes.iter_mut().enumerate() {
            let s = self.node_slot[i];
            n.maj0 = (self.a_of[s] + self.b_of[s]).div_euclid(2) - n.majsize.div_euclid(2);
            n.maj1 = n.maj0 + n.majsize;
        }
        for (&(node, _), whats) in &self.minor_side_order {
            let n = &self.nodes[node];
            let m = whats.len() as i64;
            let gap = self.port.min(n.majsize.div_euclid(m + 1));
            let mid = (n.maj0 + n.maj1).div_euclid(2);
            for (idx, w) in whats.iter().enumerate() {
                self.portpos
                    .insert(*w, mid + ((2 * idx as i64 - (m - 1)) * gap).div_euclid(2));
            }
        }
    }

    pub(super) fn places(&mut self) {
        let base = self.slot_widths();
        self.extra_slot = vec![0; base.len()];
        if let Some((c, _)) = self.start_channel() {
            *self.extra_ch.entry(c).or_insert(0) += 2 * (DOT_REACH - self.track).max(0);
        }
        self.set_places(&base);
        for ri in 0..self.rets.len() {
            for _ in 0..4 {
                match self.label_room(ri) {
                    Some(Grow::Slot(s, d)) => self.extra_slot[s] += d,
                    Some(Grow::Channel(c, d)) => *self.extra_ch.entry(c).or_insert(0) += d,
                    None => break,
                }
                self.set_places(&base);
            }
        }
    }

    pub(super) fn return_xs(&self, i: usize) -> (i64, i64) {
        let r = &self.rets[i];
        let up = self.track_of.get(&Ident::U(i)).copied().unwrap_or((0, 0));
        let xu = self.track_maj(up.0, up.1);
        let xd = if r.straight {
            self.portpos
                .get(&What::Down(i))
                .copied()
                .unwrap_or(self.nodes[r.src].maj0)
        } else {
            let down = self.track_of.get(&Ident::D(i)).copied().unwrap_or((0, 0));
            self.track_maj(down.0, down.1)
        };
        (xu, xd)
    }

    fn drop_place(&self, i: usize) -> Place {
        let r = &self.rets[i];
        if r.straight {
            Place::Slot(self.node_slot[r.src] as i64)
        } else {
            Place::Channel(r.chs)
        }
    }

    fn label_room(&self, ri: usize) -> Option<Grow> {
        let r = &self.rets[ri];
        let (la, lc) = r.size;
        if la <= 0 || lc <= 0 {
            return None;
        }
        let lane = self.lane;
        let (xu, xd) = self.return_xs(ri);
        let (lo, hi) = (xu + lane, xd - lane);
        let mut cuts: Vec<(i64, Place)> = Vec::new();
        for (qi, q) in self.rets.iter().enumerate() {
            if qi == ri || q.lane < r.lane {
                continue;
            }
            let (qu, qd) = self.return_xs(qi);
            cuts.push((qu, Place::Channel(q.cht)));
            cuts.push((qd, self.drop_place(qi)));
        }
        cuts.retain(|&(x, _)| lo < x && x < hi);
        cuts.sort_by_key(|&(x, p)| (x, p));
        let mut points = vec![(xu, Place::Channel(r.cht))];
        points.extend(cuts);
        points.push((xd, self.drop_place(ri)));
        let mid = (xu + xd).div_euclid(2);
        let mut best: Option<(i64, Grow)> = None;
        for w in points.windows(2) {
            let ((x0, p0), (x1, p1)) = (w[0], w[1]);
            let room = (x1 - lane) - (x0 + lane);
            if room >= la {
                return None;
            }
            let Some(grow) = grow_between(p0, p1, la - room) else {
                continue;
            };
            let far = ((x0 + x1).div_euclid(2) - mid).abs();
            if best.as_ref().is_none_or(|(f, _)| far < *f) {
                best = Some((far, grow));
            }
        }
        best.map(|(_, g)| g)
    }

    fn second_half(
        &self,
        k: usize,
        pos: i64,
        x: i64,
        to: i64,
        pts: &mut Vec<(i64, i64)>,
        tracks: &mut Vec<(i64, usize)>,
    ) {
        let split = self
            .arrows
            .get(&k)
            .and_then(|a| a.doglegs.get(&pos))
            .copied();
        let second = self.track_of.get(&Ident::B(k, pos)).copied();
        if let (Some(m), Some((s, t))) = (split, second) {
            let x2 = self.track_maj(s, t);
            pts.extend([(x, m), (x2, m), (x2, to)]);
            tracks.push((s, t));
        } else {
            pts.push((x, to));
        }
    }

    pub(super) fn draw_forward(&mut self) {
        for (&k, a) in &self.arrows {
            let (ch, lv) = (&a.chain, &a.lv);
            let (ln, rn) = (&self.nodes[a.left], &self.nodes[a.right]);
            let mut pts: Vec<(i64, i64)> = Vec::new();
            let mut tracks: Vec<(i64, usize)> = Vec::new();
            if !a.border {
                pts.push((ln.maj1, lv[0]));
            } else if a.lead {
                let (s, t) = self
                    .track_of
                    .get(&Ident::A(k, -1))
                    .copied()
                    .unwrap_or((0, 0));
                let x = self.track_maj(s, t);
                pts.extend([(self.a_of[0], a.free), (x, a.free)]);
                tracks.push((s, t));
                self.second_half(k, -1, x, lv[0], &mut pts, &mut tracks);
            } else {
                pts.push(((ln.maj0 + ln.maj1).div_euclid(2), lv[0]));
            }
            for i in 0..ch.len() - 1 {
                if lv[i] != lv[i + 1] {
                    let (s, t) = self
                        .track_of
                        .get(&Ident::A(k, i as i64))
                        .copied()
                        .unwrap_or((0, 0));
                    let x = self.track_maj(s, t);
                    pts.push((x, lv[i]));
                    tracks.push((s, t));
                    self.second_half(k, i as i64, x, lv[i + 1], &mut pts, &mut tracks);
                }
            }
            pts.push((rn.maj0, lv[lv.len() - 1]));
            let e = &self.laid.graph.edges[k];
            let (la, lc) = self.lsize(e.lw, e.lh);
            let mut label = None;
            for (pos, &i) in ch[1..ch.len() - 1].iter().enumerate() {
                if let RKind::Label(_) = self.items[i].kind
                    && la > 0
                    && lc > 0
                {
                    let off = self.items[i].l0 - self.items[i].c;
                    let s = self.items[i].slot;
                    let mid = (self.a_of[s] + self.b_of[s]).div_euclid(2);
                    let v = lv[pos + 1];
                    label = Some([
                        mid - la.div_euclid(2),
                        v + off,
                        mid - la.div_euclid(2) + la,
                        v + off + lc,
                    ]);
                }
            }
            let orig = self.forward[k];
            self.out_arrows[orig] = Some(Arrow {
                points: pts,
                out: End {
                    side: if a.border { Side::Frame } else { Side::MajP },
                    state: a.left,
                    slot: self.slot_of.get(&What::Arrow(k, 0)).copied().unwrap_or(0),
                },
                into: End {
                    side: Side::MajM,
                    state: a.right,
                    slot: self.slot_of.get(&What::Arrow(k, 1)).copied().unwrap_or(0),
                },
                tracks,
                label,
                back: false,
                lane: 0,
                self_loop: false,
                changes: a.changes,
                least: a.least,
            });
        }
    }

    pub(super) fn draw_returns(&mut self) {
        let mut rets = std::mem::take(&mut self.rets);
        for (i, r) in rets.iter_mut().enumerate() {
            let (s_n, t_n) = (&self.nodes[r.src], &self.nodes[r.tgt]);
            let td = self.track_of.get(&Ident::U(i)).copied().unwrap_or((0, 0));
            let xu = self.track_maj(td.0, td.1);
            let xp = self
                .portpos
                .get(&What::Down(i))
                .copied()
                .unwrap_or(s_n.maj0);
            let (pts, xd, tracks) = if r.straight {
                (
                    vec![
                        (xp, s_n.hi),
                        (xp, r.y),
                        (xu, r.y),
                        (xu, r.port),
                        (t_n.maj0, r.port),
                    ],
                    xp,
                    vec![td],
                )
            } else {
                let sd = self.track_of.get(&Ident::D(i)).copied().unwrap_or((0, 0));
                let xd = self.track_maj(sd.0, sd.1);
                (
                    vec![
                        (xp, s_n.hi),
                        (xp, r.strip),
                        (xd, r.strip),
                        (xd, r.y),
                        (xu, r.y),
                        (xu, r.port),
                        (t_n.maj0, r.port),
                    ],
                    xd,
                    vec![sd, td],
                )
            };
            r.xu = xu;
            r.xd = xd;
            self.out_arrows[r.orig] = Some(Arrow {
                points: pts,
                out: End {
                    side: Side::MnrP,
                    state: r.src,
                    slot: self.slot_of.get(&What::Down(i)).copied().unwrap_or(0),
                },
                into: End {
                    side: Side::MajM,
                    state: r.tgt,
                    slot: self.slot_of.get(&What::Up(i)).copied().unwrap_or(0),
                },
                tracks,
                label: None,
                back: true,
                lane: r.lane,
                self_loop: false,
                changes: 2,
                least: 2,
            });
        }
        self.rets = rets;
    }
}
