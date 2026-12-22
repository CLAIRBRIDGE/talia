use std::collections::BTreeMap;

use super::fit::{least, spread};
use super::{Entry, LIFT, LOOP_FAR, RKind, STRAIGHT, Side, What, Work};

impl Work {
    pub(super) fn ports(&mut self) {
        let mut sides: BTreeMap<(usize, Side), Vec<Entry>> = BTreeMap::new();
        for (&k, a) in &self.arrows {
            let w = if a.ch1 == 0 && !a.border { STRAIGHT } else { 1 };
            let ch = &a.chain;
            if !a.border {
                sides.entry((a.left, Side::MajP)).or_default().push(Entry {
                    key: (0, self.items[ch[1]].c, 0),
                    desired: a.lv1[0],
                    what: What::Arrow(k, 0),
                    weight: w,
                });
            }
            sides.entry((a.right, Side::MajM)).or_default().push(Entry {
                key: (0, self.items[ch[ch.len() - 2]].c, 0),
                desired: a.lv1[a.lv1.len() - 1],
                what: What::Arrow(k, 1),
                weight: w,
            });
        }
        for (i, r) in self.rets.iter().enumerate() {
            sides.entry((r.tgt, Side::MajM)).or_default().push(Entry {
                key: (1, -(r.lane as i64), -(r.orig as i64)),
                desired: self.nodes[r.tgt].hi,
                what: What::Up(i),
                weight: 1,
            });
            sides.entry((r.src, Side::MnrP)).or_default().push(Entry {
                key: (0, r.lane as i64, r.orig as i64),
                desired: 0,
                what: What::Down(i),
                weight: 1,
            });
        }
        for &k in &self.loops {
            let node = self.laid.graph.edges[k].from;
            if self.down {
                sides.entry((node, Side::MnrP)).or_default().push(Entry {
                    key: (9, 0, 0),
                    desired: 0,
                    what: What::Loop(k, 0),
                    weight: 1,
                });
                sides.entry((node, Side::MajM)).or_default().push(Entry {
                    key: (9, 0, 0),
                    desired: self.nodes[node].hi,
                    what: What::Loop(k, 1),
                    weight: 1,
                });
            } else {
                sides.entry((node, Side::MajP)).or_default().push(Entry {
                    key: (-9, 0, 0),
                    desired: self.nodes[node].lo,
                    what: What::Loop(k, 0),
                    weight: 1,
                });
                sides.entry((node, Side::MnrM)).or_default().push(Entry {
                    key: (9, 0, 0),
                    desired: 0,
                    what: What::Loop(k, 1),
                    weight: 1,
                });
            }
        }
        if self.page_start {
            let i = self.initials[0];
            sides.entry((i, Side::MajM)).or_default().push(Entry {
                key: (0, self.nodes[i].c, 1),
                desired: self.nodes[i].c,
                what: What::Start,
                weight: 1,
            });
        }
        for (&(node, side), lst) in &mut sides {
            lst.sort_by_key(|e| (e.key, e.what));
            let n = &self.nodes[node];
            if matches!(side, Side::MajP | Side::MajM) {
                let (lo, hi) = self.end_interval(node);
                let gap = if n.hi - n.lo >= 2 * self.port {
                    self.port
                } else {
                    self.lane
                };
                let desired: Vec<i64> = lst.iter().map(|e| e.desired).collect();
                let weight: Vec<i64> = lst.iter().map(|e| e.weight).collect();
                for (j, (e, p)) in lst
                    .iter()
                    .zip(spread(&desired, lo, hi, gap, &weight))
                    .enumerate()
                {
                    self.portpos.insert(e.what, p);
                    self.slot_of.insert(e.what, j);
                }
            } else {
                let outs: Vec<What> = lst
                    .iter()
                    .filter(|e| matches!(e.what, What::Down(_)))
                    .map(|e| e.what)
                    .collect();
                for (idx, w) in outs.iter().enumerate() {
                    self.strip.insert(*w, n.hi + (idx as i64 + 1) * self.lane);
                }
                for e in lst.iter() {
                    if matches!(e.what, What::Loop(..)) {
                        let v = if side == Side::MnrP {
                            n.hi + (outs.len() as i64 + 1).max(2) * self.lane
                        } else {
                            n.lo - LOOP_FAR
                        };
                        self.strip.insert(e.what, v);
                    }
                }
                for (j, e) in lst.iter().enumerate() {
                    self.slot_of.insert(e.what, j);
                }
                self.minor_side_order
                    .insert((node, side), lst.iter().map(|e| e.what).collect());
            }
        }
    }

    pub(super) fn levels_second(&mut self) {
        let mut arrows = std::mem::take(&mut self.arrows);
        for (&k, a) in arrows.iter_mut() {
            let s0 = if a.border {
                self.iv(a.chain[0])
            } else {
                let v0 = self
                    .portpos
                    .get(&What::Arrow(k, 0))
                    .copied()
                    .unwrap_or(self.nodes[a.left].c);
                (v0, v0)
            };
            let v = self
                .portpos
                .get(&What::Arrow(k, 1))
                .copied()
                .unwrap_or(self.nodes[a.right].c);
            let (lv, changes, room) = self.levels_of(a, s0, (v, v));
            a.lv = lv;
            a.changes = changes;
            a.room = room;
            let inner: Vec<(i64, i64)> = a.chain[1..a.chain.len() - 1]
                .iter()
                .map(|&i| self.iv(i))
                .collect();
            a.least = least(s0, &inner, (v, v));
        }
        self.arrows = arrows;
    }

    pub(super) fn leads(&mut self) {
        let lows = self
            .ext
            .iter()
            .map(|e| e.0)
            .chain(self.arrows.values().flat_map(|a| a.lv.iter().copied()));
        let free_base = lows.min().unwrap_or(0) - 2 * self.lane;
        self.free_base = free_base;
        for a in self.arrows.values_mut() {
            a.lead = a.border && self.items[a.chain[0]].slot > 0;
        }
        let mut leads: Vec<usize> = self
            .arrows
            .iter()
            .filter(|(_, a)| a.lead)
            .map(|(&k, _)| k)
            .collect();
        leads.sort_by_key(|&k| (self.items[self.arrows[&k].chain[0]].slot, k));
        for (i, k) in leads.iter().enumerate() {
            if let Some(a) = self.arrows.get_mut(k) {
                a.free = free_base - i as i64 * self.lane;
            }
        }
    }

    pub(super) fn lanes_under(&mut self) {
        let highs = self
            .ext
            .iter()
            .map(|e| e.1)
            .chain(self.arrows.values().flat_map(|a| a.lv.iter().copied()))
            .chain(self.strip.values().copied())
            .chain(self.nodes.iter().map(|n| n.hi));
        let mut y = highs.max().unwrap_or(0) + 2 * self.lane;
        self.lane_base = y;
        let mut lane_y = vec![0i64; self.nlanes + 1];
        for (ln, slot) in lane_y.iter_mut().enumerate().skip(1) {
            let lh = self
                .rets
                .iter()
                .filter(|r| r.lane == ln)
                .map(|r| r.size.1)
                .max()
                .unwrap_or(0);
            y += if lh > 0 {
                self.lane.max(lh + 2 * LIFT)
            } else {
                self.lane
            };
            *slot = y;
        }
        for (i, r) in self.rets.iter_mut().enumerate() {
            r.y = lane_y[r.lane];
            r.strip = self
                .strip
                .get(&What::Down(i))
                .copied()
                .unwrap_or(self.nodes[r.src].hi);
            r.port = self
                .portpos
                .get(&What::Up(i))
                .copied()
                .unwrap_or(self.nodes[r.tgt].c);
        }
    }

    pub(super) fn settle(&mut self) {
        let (mut lo, mut hi) = (i64::MAX, i64::MIN);
        let mut see = |a: i64, b: i64| {
            lo = lo.min(a);
            hi = hi.max(b);
        };
        for &(a, b) in &self.ext {
            see(a, b);
        }
        for n in &self.nodes {
            see(n.lo, n.hi);
        }
        for &v in self.strip.values() {
            see(v, v);
        }
        for (&k, a) in &self.arrows {
            for &v in a.lv.iter().chain(a.doglegs.values()) {
                see(v, v);
            }
            let e = &self.laid.graph.edges[k];
            let (la, lc) = self.lsize(e.lw, e.lh);
            if la <= 0 || lc <= 0 {
                continue;
            }
            for (pos, &i) in a.chain[1..a.chain.len() - 1].iter().enumerate() {
                if let RKind::Label(_) = self.items[i].kind {
                    let v = a.lv[pos + 1] + self.items[i].l0 - self.items[i].c;
                    see(v, v + lc);
                }
            }
        }
        for &k in &self.loops {
            let e = &self.laid.graph.edges[k];
            let (la, lc) = self.lsize(e.lw, e.lh);
            let n = &self.nodes[e.from];
            if la <= 0 || lc <= 0 {
                continue;
            }
            if self.down {
                let far = self
                    .strip
                    .get(&What::Loop(k, 0))
                    .copied()
                    .unwrap_or(n.hi + 2 * self.lane);
                see(far, far + LIFT + lc);
            } else {
                let far = self
                    .strip
                    .get(&What::Loop(k, 1))
                    .copied()
                    .unwrap_or(n.lo - LOOP_FAR);
                see(far - LIFT - lc, far);
            }
        }
        if hi > i64::MIN && hi + 2 * self.lane > self.lane_base {
            let d = hi + 2 * self.lane - self.lane_base;
            self.lane_base += d;
            for r in &mut self.rets {
                r.y += d;
            }
        }
        if lo < i64::MAX && lo - 2 * self.lane < self.free_base {
            let d = self.free_base - (lo - 2 * self.lane);
            self.free_base -= d;
            for a in self.arrows.values_mut().filter(|a| a.lead) {
                a.free -= d;
            }
        }
    }
}
