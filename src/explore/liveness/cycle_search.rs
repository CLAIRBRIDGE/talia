use super::*;
mod couvreur;
mod trim;
use couvreur::couvreur;
use trim::trim;

struct Layout {
    recurring: usize,
    untils: usize,
    clauses: usize,
    conditions: usize,
    words: usize,
}

impl Layout {
    const CYCLE: usize = 0;
    fn recurring(&self, index: usize) -> usize {
        1 + index
    }
    fn until(&self, index: usize) -> usize {
        1 + self.recurring + index
    }
    fn answer(&self, clause: usize) -> usize {
        1 + self.recurring + self.untils + clause
    }
    fn trigger(&self, clause: usize) -> usize {
        1 + self.recurring + self.untils + self.clauses + clause
    }
    fn taken(&self, condition: usize) -> usize {
        1 + self.recurring + self.untils + 2 * self.clauses + condition
    }
    fn enabled(&self, condition: usize) -> usize {
        self.taken(condition) + self.conditions
    }
    fn disabled(&self, condition: usize) -> usize {
        self.taken(condition) + 2 * self.conditions
    }
}

fn set(bits: &mut [u64], bit: usize) {
    bits[bit / 64] |= 1 << (bit % 64);
}

fn get(bits: &[u64], bit: usize) -> bool {
    bits[bit / 64] & (1 << (bit % 64)) != 0
}

fn or(into: &mut [u64], from: &[u64]) {
    for (into, from) in into.iter_mut().zip(from) {
        *into |= from;
    }
}

const FRESH: u32 = 1;
const DEAD: u32 = u32::MAX;
const ACCEPTED: u32 = u32::MAX - 1;

#[derive(Clone, Copy)]
enum Cause {
    Trigger,
    Threaded,
    Strong,
}

#[derive(Default)]
struct Counts {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    trimmed: u64,
    one_vertex: u64,
    components: u64,
    trigger: u64,
    threaded: u64,
    strong: u64,
    depth: usize,
    nested_accepted: u64,
    nested_rejected: u64,
    frames: usize,
    stack_bytes: usize,
    stack_spilled: usize,
    pages_written: u64,
    pages_read: u64,
    vertex_index_bytes: usize,
    component_peak_bytes: usize,
}

enum Decision {
    Reject,
    Refine(Cause, HashSet<u32>),
    Accept,
    Unanswered(Vec<usize>),
}

enum Shape<'p, 'a> {
    Product {
        product: &'p Product<'a>,
        recurring: &'p [Vec<bool>],
        responses: &'p [acceptance_conditions::Response],
    },
    Implicit(&'p Implicit<'p, 'a>),
}

struct Facts<'s, 'p, 'a> {
    store: &'s FormulaStore<'s, 'a>,
    automaton: &'p Automaton,
    graph: &'p Graph<'a>,
    conditions: &'p [FairCondition<'a>],
    threaded: &'p [ThreadFamily<'a>],
    shape: Shape<'p, 'a>,
    layout: Layout,
}

impl<'a> Facts<'_, '_, 'a> {
    fn zero(&self) -> Vec<u64> {
        vec![0; self.layout.words]
    }

    fn state(&self, vertex: u32) -> u32 {
        match &self.shape {
            Shape::Product { product, .. } => product.vertices[vertex as usize].state,
            Shape::Implicit(implicit) => implicit.state(vertex),
        }
    }

    fn automaton_state(&self, vertex: u32) -> u32 {
        match &self.shape {
            Shape::Product { product, .. } => product.vertices[vertex as usize].automaton,
            Shape::Implicit(implicit) => implicit.automaton_state(vertex),
        }
    }

    fn edges(&self, vertex: u32, out: &mut Vec<(u32, u32)>) {
        out.clear();
        match &self.shape {
            Shape::Product { product, .. } => out.extend(
                product.adjacency[vertex as usize]
                    .iter()
                    .map(|edge| (product.edges[*edge as usize].target, *edge)),
            ),
            Shape::Implicit(implicit) => implicit.restricted_successors(vertex, out),
        }
    }

    fn system_edge(&self, edge: u32) -> u32 {
        match &self.shape {
            Shape::Product { product, .. } => product.edges[edge as usize].system_edge,
            Shape::Implicit(_) => edge,
        }
    }

    fn trigger(&self, clause: usize, vertex: u32) -> bool {
        match &self.shape {
            Shape::Product { responses, .. } => responses[clause].trigger[vertex as usize],
            Shape::Implicit(implicit) => implicit.trigger(clause, vertex),
        }
    }

    fn edge(&self, source: u32, edge: u32, bits: &mut [u64]) {
        let layout = &self.layout;
        set(bits, Layout::CYCLE);
        for index in 0..layout.recurring {
            let witness = match &self.shape {
                Shape::Product { recurring, .. } => recurring[index][edge as usize],
                Shape::Implicit(implicit) => implicit.recurring(index, source, edge),
            };
            if witness {
                set(bits, layout.recurring(index));
            }
        }
        for clause in 0..layout.clauses {
            let answer = match &self.shape {
                Shape::Product { responses, .. } => responses[clause].answer[edge as usize],
                Shape::Implicit(implicit) => implicit.answer(clause, source, edge),
            };
            if answer {
                set(bits, layout.answer(clause));
            }
        }
        let system_edge = self.system_edge(edge);
        for (index, condition) in self.conditions.iter().enumerate() {
            let taken = match &self.shape {
                Shape::Implicit(implicit) => implicit.taken(system_edge, condition),
                Shape::Product { .. } => edge_matches(self.graph, system_edge, condition),
            };
            if taken {
                set(bits, layout.taken(index));
            }
        }
    }

    fn vertex(&self, vertex: u32) -> Vec<u64> {
        let mut edges = Vec::new();
        self.edges(vertex, &mut edges);
        let mut bits = self.zero();
        self.vertex_with(vertex, &edges, &mut bits);
        bits
    }

    fn vertex_with(&self, vertex: u32, edges: &[(u32, u32)], bits: &mut [u64]) {
        let layout = &self.layout;
        for (target, edge) in edges {
            if *target == vertex {
                self.edge(vertex, *edge, bits);
            }
        }
        let state = self.state(vertex);
        let old = &self.automaton.states[self.automaton_state(vertex) as usize].old;
        for (index, until) in self.automaton.untils.iter().enumerate() {
            let Formula::Until(_, right) = self.store.formula(*until) else {
                unreachable!()
            };
            if !old.contains(until) || old.contains(right) {
                set(bits, layout.until(index));
            }
        }
        for clause in 0..layout.clauses {
            if self.trigger(clause, vertex) {
                set(bits, layout.trigger(clause));
            }
        }
        for (index, condition) in self.conditions.iter().enumerate() {
            if enabled(self.graph, state, condition) {
                set(bits, layout.enabled(index));
            } else {
                set(bits, layout.disabled(index));
            }
        }
    }

    fn decide(&self, bits: &[u64], members: &[u32]) -> Decision {
        let layout = &self.layout;
        if !get(bits, Layout::CYCLE)
            || (0..layout.recurring).any(|index| !get(bits, layout.recurring(index)))
            || (0..layout.untils).any(|index| !get(bits, layout.until(index)))
        {
            return Decision::Reject;
        }
        let unanswered: Vec<usize> = (0..layout.clauses)
            .filter(|clause| !get(bits, layout.answer(*clause)))
            .collect();
        if unanswered
            .iter()
            .any(|clause| get(bits, layout.trigger(*clause)))
        {
            let removed = members
                .iter()
                .copied()
                .filter(|vertex| {
                    unanswered
                        .iter()
                        .any(|clause| self.trigger(*clause, *vertex))
                })
                .collect();
            return Decision::Refine(Cause::Trigger, removed);
        }
        if let Shape::Product { product, .. } = &self.shape
            && !self.threaded.is_empty()
        {
            let bad = self
                .threaded
                .iter()
                .flat_map(|family| threaded_bad_vertices(product, self.graph, members, family))
                .collect::<HashSet<_>>();
            if !bad.is_empty() {
                return Decision::Refine(Cause::Threaded, bad);
            }
        }
        let weak_failed = self
            .conditions
            .iter()
            .enumerate()
            .any(|(index, condition)| {
                !condition.strong
                    && !get(bits, layout.taken(index))
                    && !get(bits, layout.disabled(index))
            });
        if weak_failed {
            return Decision::Reject;
        }
        let strong_failed = self
            .conditions
            .iter()
            .enumerate()
            .find(|(index, condition)| {
                condition.strong
                    && !get(bits, layout.taken(*index))
                    && get(bits, layout.enabled(*index))
            });
        if let Some((_, condition)) = strong_failed {
            let removed = members
                .iter()
                .copied()
                .filter(|vertex| enabled(self.graph, self.state(*vertex), condition))
                .collect();
            return Decision::Refine(Cause::Strong, removed);
        }
        if unanswered.is_empty() {
            Decision::Accept
        } else {
            Decision::Unanswered(unanswered)
        }
    }
}

pub(super) type Decided = (Vec<Vec<u32>>, Vec<(Vec<u32>, Vec<usize>)>);

pub(super) fn search<'a>(
    store: &FormulaStore<'_, 'a>,
    automaton: &Automaton,
    product: &Product<'a>,
    graph: &Graph<'a>,
    conditions: &[FairCondition<'a>],
    threaded: &[ThreadFamily<'a>],
    recurring: &[Vec<bool>],
    responses: &[acceptance_conditions::Response],
) -> Result<Decided, ()> {
    let shape = Shape::Product {
        product,
        recurring,
        responses,
    };
    let facts = Facts::new(store, automaton, graph, conditions, threaded, shape);
    let mut decided = (Vec::new(), Vec::new());
    let inside = trim(product);
    let mut counts = Counts {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        trimmed: inside.iter().filter(|inside| !**inside).count() as u64,
        ..Counts::default()
    };
    for vertex in 0..product.adjacency.len() as u32 {
        if inside[vertex as usize]
            || !product.adjacency[vertex as usize]
                .iter()
                .any(|edge| product.edges[*edge as usize].target == vertex)
        {
            continue;
        }
        let bits = facts.vertex(vertex);
        counts.one_vertex += 1;
        settle(&mut decided, facts.decide(&bits, &[vertex]), vec![vertex]);
    }
    let mut bits = vec![0u64; inside.len().div_ceil(64)];
    for (vertex, _) in inside.iter().enumerate().filter(|(_, inside)| **inside) {
        set(&mut bits, vertex);
    }
    couvreur(&facts, &bits, inside.len(), None, &mut counts, &mut decided)?;
    log(&counts, product.adjacency.len(), &decided);
    Ok(decided)
}

pub(super) fn search_implicit<'a>(
    store: &FormulaStore<'_, 'a>,
    automaton: &Automaton,
    graph: &Graph<'a>,
    conditions: &[FairCondition<'a>],
    implicit: &Implicit<'_, 'a>,
) -> Result<Decided, ()> {
    let facts = Facts::new(
        store,
        automaton,
        graph,
        conditions,
        &[],
        Shape::Implicit(implicit),
    );
    let inside = implicit.reach().ok_or(())?;
    let mut counts = Counts::default();
    let mut decided = (Vec::new(), Vec::new());
    let place = system::live(graph).map(|prepared| (prepared.folder(), prepared.stack_budget()));
    let result = couvreur(
        &facts,
        &inside,
        implicit.count(),
        place,
        &mut counts,
        &mut decided,
    );
    log(&counts, implicit.count(), &decided);
    result?;
    Ok(decided)
}

impl<'s, 'p, 'a> Facts<'s, 'p, 'a> {
    fn new(
        store: &'s FormulaStore<'s, 'a>,
        automaton: &'p Automaton,
        graph: &'p Graph<'a>,
        conditions: &'p [FairCondition<'a>],
        threaded: &'p [ThreadFamily<'a>],
        shape: Shape<'p, 'a>,
    ) -> Self {
        let (recurring, clauses) = match &shape {
            Shape::Product {
                recurring,
                responses,
                ..
            } => (recurring.len(), responses.len()),
            Shape::Implicit(implicit) => (implicit.recurring_count(), implicit.clause_count()),
        };
        let bits = 1 + recurring + automaton.untils.len() + 2 * clauses + 3 * conditions.len();
        Facts {
            store,
            automaton,
            graph,
            conditions,
            threaded,
            shape,
            layout: Layout {
                recurring,
                untils: automaton.untils.len(),
                clauses,
                conditions: conditions.len(),
                words: bits.div_ceil(64),
            },
        }
    }
}

fn settle(decided: &mut Decided, decision: Decision, members: Vec<u32>) {
    match decision {
        Decision::Accept => decided.0.push(members),
        Decision::Unanswered(clauses) => decided.1.push((members, clauses)),
        Decision::Reject | Decision::Refine(..) => {}
    }
}

#[allow(unused_variables)]
fn log(counts: &Counts, vertices: usize, decided: &Decided) {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    crate::observe::engine_event("liveness_search", || {
        let (loads, bytes, read_ns, parse_ns) = edge_log::block_counters();
        let (lookups, peak_cache_bytes) = edge_log::cache_counters();
        serde_json::json!({
            "edge_block_lookups": lookups,
            "edge_cache_peak_bytes": peak_cache_bytes,
            "edge_block_loads": loads,
            "edge_block_bytes": bytes,
            "edge_block_read_ns": read_ns,
            "edge_block_parse_ns": parse_ns,
            "vertices": vertices,
            "trimmed": counts.trimmed,
            "one_vertex": counts.one_vertex,
            "components": counts.components,
            "refine_trigger": counts.trigger,
            "refine_threaded": counts.threaded,
            "refine_strong": counts.strong,
            "depth": counts.depth,
            "nested_accepted": counts.nested_accepted,
            "nested_rejected": counts.nested_rejected,
            "frames": counts.frames,
            "stack_bytes": counts.stack_bytes,
            "stack_spilled": counts.stack_spilled,
            "pages_written": counts.pages_written,
            "pages_read": counts.pages_read,
            "vertex_index_bytes": counts.vertex_index_bytes,
            "component_peak_bytes": counts.component_peak_bytes,
            "accepted": decided.0.len(),
            "unanswered": decided.1.len(),
        })
    });
}
