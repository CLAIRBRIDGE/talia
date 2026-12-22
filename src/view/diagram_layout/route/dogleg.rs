use std::collections::BTreeMap;

use super::tracks::{Shape, close_pairs, halves, in_track_order, near_pairs};
use super::{Ident, NEAR, RKind, What, Work};

#[cfg(feature = "test-hooks")]
pub(crate) static FALLBACKS: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

#[cfg(feature = "test-hooks")]
pub(crate) static STACKED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

impl Work {
    fn first_near(js: &[Shape], order: &[usize]) -> Option<(usize, usize)> {
        in_track_order(close_pairs(js, NEAR), order)
            .into_iter()
            .map(|(i, j)| (order[i], order[j]))
            .find(|&(x, y)| {
                !halves(&js[x], &js[y])
                    && near_pairs(&js[x], &js[y]).any(|(p, q)| (p.0 - q.0).abs() < NEAR)
            })
    }

    fn at_a_state(&self, k: usize, pos: i64) -> bool {
        let Some(a) = self.arrows.get(&k) else {
            return false;
        };
        let ends: Vec<usize> = if pos < 0 {
            a.chain.first().copied().into_iter().collect()
        } else {
            [pos as usize, pos as usize + 1]
                .iter()
                .filter_map(|&i| a.chain.get(i).copied())
                .collect()
        };
        ends.iter()
            .any(|&i| matches!(self.items[i].kind, RKind::Node(n) if !self.nodes[n].border))
    }

    fn splittable(&self, js: &[Shape], x: usize) -> Option<(usize, i64)> {
        let Ident::A(k, pos) = js[x].ident else {
            return None;
        };
        let done = self
            .arrows
            .get(&k)
            .is_some_and(|a| a.doglegs.contains_key(&pos));
        (!done).then_some((k, pos))
    }

    fn levels_in(&self, s: i64, js: &[Shape]) -> Vec<i64> {
        let mut levels: Vec<i64> = js
            .iter()
            .flat_map(|j| j.pieces.iter().map(|p| p.0))
            .collect();
        for a in self.arrows.values() {
            if a.lead {
                levels.push(a.free);
            }
            for i in 0..a.chain.len().saturating_sub(1) {
                if self.items[a.chain[i]].slot as i64 == s && a.lv[i] == a.lv[i + 1] {
                    levels.push(a.lv[i]);
                }
            }
        }
        for &k in &self.loops {
            let node = self.laid.graph.edges[k].from;
            let slot = self.node_slot[node] as i64;
            if slot == s || slot == s + 1 {
                for w in [What::Loop(k, 0), What::Loop(k, 1)] {
                    levels.extend(self.portpos.get(&w).copied());
                    levels.extend(self.strip.get(&w).copied());
                }
            }
        }
        if let Some(&i) = self.initials.first().filter(|_| self.page_start)
            && self.node_slot[i] as i64 - 1 == s
        {
            levels.extend(self.portpos.get(&What::Start).copied());
        }
        levels.sort_unstable();
        levels.dedup();
        levels
    }

    fn free_level(&self, levels: &[i64], near: i64) -> i64 {
        let cap = self.lane_base - 2 * self.lane;
        let room = 2 * self.lane;
        let mut best: Option<i64> = None;
        for w in levels.windows(2) {
            if w[1] > cap || w[1] - w[0] < room {
                continue;
            }
            let m = (w[0] + w[1]).div_euclid(2);
            if best.is_none_or(|b| (m - near).abs() < (b - near).abs()) {
                best = Some(m);
            }
        }
        best.unwrap_or_else(|| {
            #[cfg(feature = "test-hooks")]
            FALLBACKS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            levels.first().copied().unwrap_or(0) - self.lane
        })
    }

    pub(super) fn dogleg(
        &mut self,
        jogs: &mut BTreeMap<i64, Vec<Shape>>,
        orders: &mut BTreeMap<i64, (Vec<usize>, usize)>,
    ) {
        for (&s, js) in jogs.iter_mut() {
            let Some((order, _)) = orders.get_mut(&s) else {
                continue;
            };
            #[cfg(feature = "test-hooks")]
            let fallbacks_before = FALLBACKS.load(std::sync::atomic::Ordering::Relaxed);
            for _ in 0..2 * js.len() + 4 {
                let Some((x, y)) = Self::first_near(js, order) else {
                    break;
                };
                let mut options: Vec<usize> = [x, y]
                    .into_iter()
                    .filter(|&v| self.splittable(js, v).is_some())
                    .collect();
                options.sort_by_key(|&v| {
                    let (k, pos) = self.splittable(js, v).unwrap_or((0, 0));
                    self.at_a_state(k, pos)
                });
                let Some(&v) = options.first() else {
                    #[cfg(feature = "test-hooks")]
                    panic!(
                        "a close pair in channel {s} with no jog that can be split: {:?} and {:?}",
                        js[x].ident, js[y].ident
                    );
                    #[cfg(not(feature = "test-hooks"))]
                    break;
                };
                let Some((k, pos)) = self.splittable(js, v) else {
                    break;
                };
                let span: Vec<i64> = js[v].pieces.iter().map(|p| p.0).collect();
                let middle = (span.iter().min().unwrap_or(&0) + span.iter().max().unwrap_or(&0))
                    .div_euclid(2);
                let m = self.free_level(&self.levels_in(s, js), middle);
                let (before, after): (Vec<_>, Vec<_>) =
                    js[v].pieces.iter().copied().partition(|p| !p.1);
                let key = js[v].key;
                let mut first = before;
                first.push((m, true, None));
                let mut second = vec![(m, false, None)];
                second.extend(after);
                js[v] = Shape {
                    key,
                    ident: Ident::A(k, pos),
                    pieces: first,
                };
                js.push(Shape {
                    key,
                    ident: Ident::B(k, pos),
                    pieces: second,
                });
                let w = js.len() - 1;
                order.retain(|&q| q != v);
                order.insert(0, v);
                order.push(w);
                if let Some(a) = self.arrows.get_mut(&k) {
                    a.doglegs.insert(pos, m);
                }
            }
            #[cfg(feature = "test-hooks")]
            if FALLBACKS.load(std::sync::atomic::Ordering::Relaxed) >= fallbacks_before + 2 {
                STACKED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
        }
    }
}
