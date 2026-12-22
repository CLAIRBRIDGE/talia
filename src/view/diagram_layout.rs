const NODE_SEP: f64 = 28.0;
const DUMMY_SEP: f64 = 14.0;
const SLOT_SEP: f64 = 8.0;
const MIN_GAP: f64 = 48.0;
const CURVE: f64 = 22.0;
const BEND: f64 = 0.25;
const PAD: f64 = 16.0;
const LOOP: f64 = 36.0;
const EXACT_MAX: usize = 7;
const HELD: f64 = 1.0;

mod geometry;
mod items;
mod layers;
mod order;
mod positions;
mod record;
mod request;
mod route;
#[cfg(test)]
mod tests;

pub use record::record;

pub const VERSION: u32 = 2;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Node(usize),
    Pass,
    Label(usize),
}

struct Item {
    kind: Kind,
    slot: usize,
    major: f64,
    lo: f64,
    hi: f64,
    prev: Vec<usize>,
    next: Vec<usize>,
}

#[derive(Clone)]
struct Edge {
    from: usize,
    to: usize,
    lw: f64,
    lh: f64,
}

#[derive(Clone)]
struct Node {
    w: f64,
    h: f64,
    initial: bool,
    any: bool,
    border: bool,
    dot: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Knobs {
    pub(crate) rows: i64,
    pub(crate) port: i64,
    pub(crate) label: i64,
    pub(crate) state: i64,
    pub(crate) wrap: i64,
    pub(crate) lane: i64,
    pub(crate) track: i64,
    pub(crate) corner: i64,
    pub(crate) weight: i64,
}

pub(crate) const KNOBS: Knobs = Knobs {
    rows: 460,
    port: 160,
    label: 140,
    state: 170,
    wrap: 120,
    lane: 90,
    track: 140,
    corner: 70,
    weight: 15,
};
const KNOB_RANGES: [(i64, i64); 9] = [
    (80, 3200),
    (80, 360),
    (100, 220),
    (120, 260),
    (60, 260),
    (40, 240),
    (40, 300),
    (0, 160),
    (8, 35),
];

fn knobs_of(p: &[&str]) -> Knobs {
    let mut v = [
        KNOBS.rows,
        KNOBS.port,
        KNOBS.label,
        KNOBS.state,
        KNOBS.wrap,
        KNOBS.lane,
        KNOBS.track,
        KNOBS.corner,
        KNOBS.weight,
    ];
    for (i, slot) in v.iter_mut().enumerate() {
        if let Some(n) = p.get(i + 1).and_then(|s| s.parse::<i64>().ok()) {
            *slot = n.clamp(KNOB_RANGES[i].0, KNOB_RANGES[i].1);
        }
    }
    Knobs {
        rows: v[0],
        port: v[1],
        label: v[2],
        state: v[3],
        wrap: v[4],
        lane: v[5],
        track: v[6],
        corner: v[7],
        weight: v[8],
    }
}

#[derive(Clone)]
struct Graph {
    knobs: Knobs,
    dropped: usize,
    down: bool,
    max_minor: Option<f64>,
    node_sep: f64,
    dummy_sep: f64,
    nodes: Vec<Node>,
    edges: Vec<Edge>,
}

impl Graph {
    fn nmaj(&self, i: usize) -> f64 {
        if self.down {
            self.nodes[i].h
        } else {
            self.nodes[i].w
        }
    }

    fn nmin(&self, i: usize) -> f64 {
        if self.down {
            self.nodes[i].w
        } else {
            self.nodes[i].h
        }
    }

    fn lmaj(&self, e: &Edge) -> f64 {
        if self.down { e.lh } else { e.lw }
    }

    fn lmin(&self, e: &Edge) -> f64 {
        if self.down { e.lw + 10.0 } else { e.lh + 6.0 }
    }
}

fn num(s: Option<&&str>) -> f64 {
    s.and_then(|s| s.parse::<i64>().ok()).unwrap_or(0) as f64 / 10.0
}

fn parse(input: &str) -> Graph {
    let mut down = false;
    let mut max_minor: Option<f64> = None;
    let mut node_sep = NODE_SEP;
    let mut dummy_sep = DUMMY_SEP;
    let mut nodes: Vec<Node> = Vec::new();
    let mut edges: Vec<Edge> = Vec::new();
    let mut dropped = 0;
    let mut knobs = KNOBS;
    let mut sep_given = false;
    let mut route_given = false;
    for line in input.lines() {
        let p: Vec<&str> = line.split_whitespace().collect();
        match p.first().copied() {
            Some("dir") => down = p.get(1).copied() == Some("D"),
            Some("max") => max_minor = Some(num(p.get(1))),
            Some("sep") => {
                node_sep = num(p.get(1));
                dummy_sep = num(p.get(2));
                sep_given = true;
            }
            Some("route") => {
                knobs = knobs_of(&p);
                route_given = true;
            }
            Some("node") => nodes.push(Node {
                w: num(p.get(1)),
                h: num(p.get(2)),
                initial: p.get(3).copied() == Some("1"),
                any: p.get(4).copied() == Some("1"),
                border: p.get(5).copied() == Some("1"),
                dot: p.get(6).copied() == Some("1"),
            }),
            Some("edge") => {
                let idx = |s: Option<&&str>| s.and_then(|s| s.parse::<usize>().ok());
                if let (Some(from), Some(to)) = (idx(p.get(1)), idx(p.get(2))) {
                    edges.push(Edge {
                        from,
                        to,
                        lw: num(p.get(3)),
                        lh: num(p.get(4)),
                    });
                } else {
                    dropped += 1;
                }
            }
            _ => {}
        }
    }
    if route_given && !sep_given {
        node_sep = knobs.rows as f64 / 10.0;
        dummy_sep = (knobs.rows / 2) as f64 / 10.0;
    }
    let n = nodes.len();
    let read = edges.len();
    edges.retain(|e| e.from < n && e.to < n);
    Graph {
        knobs,
        dropped: dropped + read - edges.len(),
        down,
        max_minor,
        node_sep,
        dummy_sep,
        nodes,
        edges,
    }
}

struct LoopRoom {
    across: Vec<f64>,
    along: Vec<f64>,
}

fn loop_room(graph: &Graph) -> LoopRoom {
    let n = graph.nodes.len();
    let mut across = vec![0.0f64; n];
    let mut along = vec![0.0f64; n];
    for e in graph.edges.iter().filter(|e| e.from == e.to) {
        across[e.from] = if graph.down {
            (LOOP * 0.8).max((2 * graph.knobs.lane.max(45) + 40) as f64 / 10.0) + 8.0 + e.lw
        } else {
            LOOP * 0.75 + 6.0 + e.lh
        };
        along[e.from] = if graph.down { e.lh } else { e.lw + 10.0 };
    }
    LoopRoom { across, along }
}

struct Laid {
    graph: Graph,
    acyclic: layers::Acyclic,
    plan: items::Plan,
    chosen: order::Chosen,
    c: Vec<f64>,
}

fn lay_graph(graph: Graph) -> Option<Laid> {
    if graph.nodes.is_empty() {
        return None;
    }
    let room = loop_room(&graph);
    let acyclic = layers::remove_cycles(&graph);
    let layer = layers::assign(&graph, &acyclic, &room.across);
    let mut plan = items::build(&graph, &acyclic, &layer, &room);
    let chosen = order::choose(&graph, &acyclic.rank, &plan);
    let mut c = positions::place(&graph, &plan, &chosen.slots);
    if positions::label_sides(&graph, &mut plan, &chosen.slots, &c) {
        c = positions::place(&graph, &plan, &chosen.slots);
    }
    Some(Laid {
        graph,
        acyclic,
        plan,
        chosen,
        c,
    })
}

#[cfg(feature = "test-hooks")]
pub fn dogleg_fallbacks() -> (usize, usize) {
    route::dogleg_fallbacks()
}

pub fn layout(input: &str) -> String {
    match request::check(input) {
        Ok(()) => route::write(&route::route(input)),
        Err(refused) => request::refusal(&refused),
    }
}
