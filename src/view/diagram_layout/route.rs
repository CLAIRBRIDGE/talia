use std::collections::BTreeMap;

use super::{Graph, Knobs, Laid};

mod dogleg;
mod draw;
mod finish;
mod fit;
mod ports;
mod setup;
mod tracks;

use fit::greedy;

const PAD: i64 = 160;
const MINCH: i64 = 240;
const LOOP_ALONG: i64 = 160;
const LOOP_WIDEN: i64 = 180;
const LOOP_FAR: i64 = 180;
const LABEL_PAD: i64 = 60;
const LIFT: i64 = 40;
const DOT: i64 = 100;
const DOT_REACH: i64 = 340;
const MARGIN: i64 = 60;
const STRAIGHT: i64 = 1000;
const NEAR: i64 = 45;
pub(crate) const ROUNDS: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Side {
    MajM,
    MajP,
    MnrM,
    MnrP,
    Frame,
}

impl Side {
    pub(crate) fn letter(self, down: bool) -> &'static str {
        match (self, down) {
            (Side::MajP, false) | (Side::MnrP, true) => "r",
            (Side::MajM, false) | (Side::MnrM, true) => "l",
            (Side::MnrP, false) | (Side::MajP, true) => "b",
            (Side::MnrM, false) | (Side::MajM, true) => "t",
            (Side::Frame, _) => "f",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct End {
    pub(crate) side: Side,
    pub(crate) state: usize,
    pub(crate) slot: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct Arrow {
    pub(crate) points: Vec<(i64, i64)>,
    pub(crate) out: End,
    pub(crate) into: End,
    pub(crate) tracks: Vec<(i64, usize)>,
    pub(crate) label: Option<[i64; 4]>,
    pub(crate) back: bool,
    pub(crate) lane: usize,
    pub(crate) self_loop: bool,
    pub(crate) changes: usize,
    pub(crate) least: usize,
}

pub(crate) struct Routed {
    pub(crate) graph: Graph,
    pub(crate) laid: Laid,
    pub(crate) forward: Vec<usize>,
    pub(crate) reversed: Vec<bool>,
    pub(crate) knobs: Knobs,
    pub(crate) down: bool,
    pub(crate) size: (i64, i64),
    pub(crate) nodes: Vec<[i64; 4]>,
    pub(crate) arrows: Vec<Option<Arrow>>,
    pub(crate) dot: Option<(i64, i64)>,
    pub(crate) start: Option<Vec<(i64, i64)>>,
    pub(crate) lanes: usize,
    pub(crate) band_empty: usize,
    pub(crate) rings: usize,
    pub(crate) label_squeezed: usize,
    pub(crate) unrepaired: usize,
    pub(crate) repair_rounds: usize,
}

#[derive(Clone, Copy, PartialEq)]
enum RKind {
    Node(usize),
    Pass,
    Label(usize),
}

#[derive(Clone, Copy)]
struct RItem {
    slot: usize,
    c: i64,
    lo: i64,
    hi: i64,
    l0: i64,
    kind: RKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum What {
    Arrow(usize, usize),
    Down(usize),
    Loop(usize, usize),
    Start,
    Up(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Ident {
    A(usize, i64),
    B(usize, i64),
    D(usize),
    S,
    U(usize),
}

struct Entry {
    key: (i64, i64, i64),
    desired: i64,
    what: What,
    weight: i64,
}

struct Arr {
    chain: Vec<usize>,
    left: usize,
    right: usize,
    border: bool,
    lv1: Vec<i64>,
    ch1: usize,
    lv: Vec<i64>,
    changes: usize,
    room: Vec<(usize, usize, i64, i64)>,
    least: usize,
    lead: bool,
    free: i64,
    doglegs: BTreeMap<i64, i64>,
}

struct Ret {
    orig: usize,
    src: usize,
    tgt: usize,
    cs: i64,
    ct: i64,
    chs: i64,
    cht: i64,
    size: (i64, i64),
    straight: bool,
    lane: usize,
    y: i64,
    strip: i64,
    port: i64,
    xu: i64,
    xd: i64,
}

struct Node {
    majsize: i64,
    lo: i64,
    hi: i64,
    c: i64,
    border: bool,
    lp: Option<usize>,
    maj0: i64,
    maj1: i64,
}

struct Work {
    graph: Graph,
    laid: Laid,
    forward: Vec<usize>,
    reversed: Vec<bool>,
    returns: Vec<usize>,
    knobs: Knobs,
    port: i64,
    lane: i64,
    track: i64,
    down: bool,
    items: Vec<RItem>,
    slots: Vec<Vec<usize>>,
    node_slot: Vec<usize>,
    dot_node: Option<usize>,
    initials: Vec<usize>,
    page_start: bool,
    nodes: Vec<Node>,
    loops: Vec<usize>,
    ext: Vec<(i64, i64)>,
    band: Vec<(i64, i64)>,
    arrows: BTreeMap<usize, Arr>,
    rets: Vec<Ret>,
    nlanes: usize,
    portpos: BTreeMap<What, i64>,
    strip: BTreeMap<What, i64>,
    slot_of: BTreeMap<What, usize>,
    minor_side_order: BTreeMap<(usize, Side), Vec<What>>,
    track_of: BTreeMap<Ident, (i64, usize)>,
    ntracks: BTreeMap<i64, i64>,
    a_of: Vec<i64>,
    extra_slot: Vec<i64>,
    extra_ch: BTreeMap<i64, i64>,
    lane_base: i64,
    free_base: i64,
    b_of: Vec<i64>,
    b_first: i64,
    out_arrows: Vec<Option<Arrow>>,
    band_empty: usize,
    rings: usize,
    label_squeezed: usize,
    unrepaired: usize,
    repair_rounds: usize,
}

impl Work {
    fn lsize(&self, lw: f64, lh: f64) -> (i64, i64) {
        if self.down {
            (fit::tenths(lh), fit::tenths(lw))
        } else {
            (fit::tenths(lw), fit::tenths(lh))
        }
    }

    fn start_channel(&self) -> Option<(i64, i64)> {
        let i = *self.initials.first().filter(|_| self.page_start)?;
        let s = self.node_slot[i];
        let p = self
            .portpos
            .get(&What::Start)
            .copied()
            .unwrap_or(self.nodes[i].c);
        (s > 0).then_some((s as i64 - 1, p))
    }

    fn iv(&self, i: usize) -> (i64, i64) {
        (
            self.items[i].c + self.band[i].0,
            self.items[i].c + self.band[i].1,
        )
    }

    fn end_interval(&self, node: usize) -> (i64, i64) {
        let n = &self.nodes[node];
        if n.hi - n.lo < 2 * self.port {
            return (n.c, n.c);
        }
        let m0 = MARGIN.min((n.hi - n.lo).div_euclid(2));
        (n.lo + m0, n.hi - m0)
    }

    fn levels_of(
        &self,
        a: &Arr,
        start: (i64, i64),
        end: (i64, i64),
    ) -> (Vec<i64>, usize, Vec<fit::Room>) {
        let inner = &a.chain[1..a.chain.len() - 1];
        let mut seq = vec![start];
        seq.extend(inner.iter().map(|&i| self.iv(i)));
        seq.push(end);
        let mut cs = vec![None];
        cs.extend(inner.iter().map(|&i| Some(self.items[i].c)));
        cs.push(None);
        greedy(&seq, &cs)
    }
}

#[cfg(feature = "test-hooks")]
pub(crate) fn dogleg_fallbacks() -> (usize, usize) {
    (
        dogleg::FALLBACKS.load(std::sync::atomic::Ordering::Relaxed),
        dogleg::STACKED.load(std::sync::atomic::Ordering::Relaxed),
    )
}

pub(crate) fn route(input: &str) -> Option<Routed> {
    let mut w = Work::new(input)?;
    w.levels_first();
    w.return_lanes();
    w.ports();
    w.levels_second();
    w.leads();
    w.lanes_under();
    w.tracks();
    w.settle();
    w.places();
    w.draw_forward();
    w.draw_returns();
    w.return_labels();
    w.draw_loops();
    Some(w.finish())
}

fn inside(r: &Routed) -> bool {
    let (w, h) = r.size;
    let ok = |x: i64, y: i64| (0..=w).contains(&x) && (0..=h).contains(&y);
    let boxed = |b: &[i64; 4]| ok(b[0], b[1]) && ok(b[2], b[3]);
    w <= i64::from(i32::MAX)
        && h <= i64::from(i32::MAX)
        && r.nodes.iter().all(boxed)
        && r.dot.is_none_or(|(x, y)| ok(x, y))
        && r.start.iter().flatten().all(|&(x, y)| ok(x, y))
        && r.arrows
            .iter()
            .flatten()
            .all(|a| a.points.iter().all(|&(x, y)| ok(x, y)) && a.label.as_ref().is_none_or(boxed))
}

pub(crate) fn write(routed: &Option<Routed>) -> String {
    use std::fmt::Write;
    let mut out = String::from("v 2\n");
    let Some(r) = routed else {
        out.push_str("size 0 0 0 0 0\n");
        return out;
    };
    if !inside(r) {
        out.push_str(
            "error 0 the engine made a point outside its own drawing: a fault of the engine\n",
        );
        return out;
    }
    let _ = writeln!(
        out,
        "size {} {} {} {} {}",
        r.size.0,
        r.size.1,
        r.laid.chosen.crossings,
        u8::from(r.laid.chosen.exact),
        r.unrepaired
    );
    for b in &r.nodes {
        let _ = writeln!(out, "node {} {} {} {}", b[0], b[1], b[2], b[3]);
    }
    if let Some((x, y)) = r.dot {
        let _ = writeln!(out, "dot {x} {y}");
    }
    if let Some(s) = &r.start {
        let _ = write!(out, "start {}", s.len());
        for (x, y) in s {
            let _ = write!(out, " {x} {y}");
        }
        out.push('\n');
    }
    for (k, a) in r.arrows.iter().enumerate() {
        let Some(a) = a else { continue };
        let _ = write!(
            out,
            "route {k} {} {} {} {} {} {} {} {} {}",
            a.out.side.letter(r.down),
            a.out.state,
            a.out.slot,
            a.into.side.letter(r.down),
            a.into.state,
            a.into.slot,
            u8::from(a.back),
            a.lane,
            a.points.len()
        );
        for (x, y) in &a.points {
            let _ = write!(out, " {x} {y}");
        }
        out.push('\n');
        for (s, t) in &a.tracks {
            let _ = writeln!(out, "track {k} {s} {t}");
        }
        if let Some(b) = a.label {
            let _ = writeln!(out, "label {k} {} {} {} {}", b[0], b[1], b[2], b[3]);
        }
    }
    out
}
