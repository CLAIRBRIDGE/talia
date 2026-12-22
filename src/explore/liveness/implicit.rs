use super::*;
use std::cell::RefCell;

pub(super) struct Implicit<'p, 'a> {
    store: &'p FormulaStore<'p, 'a>,
    graph: &'p Graph<'a>,
    automaton: &'p Automaton,
    atoms: &'p AtomValues<'a>,
    steps: &'p StepValues<'a>,
    disjunct: &'p acceptance_conditions::Disjunct,
    width: u32,
    system: RefCell<(Vec<(u32, u32, u64)>, bool)>,
}

impl<'p, 'a> Implicit<'p, 'a> {
    pub(super) fn new(
        store: &'p FormulaStore<'p, 'a>,
        graph: &'p Graph<'a>,
        automaton: &'p Automaton,
        atoms: &'p AtomValues<'a>,
        steps: &'p StepValues<'a>,
        disjunct: &'p acceptance_conditions::Disjunct,
    ) -> Option<Self> {
        let width = u32::try_from(automaton.states.len()).ok()?;
        graph
            .states
            .len()
            .checked_mul(width as usize)
            .filter(|count| *count < crate::explore::id_limit::implicit_product_limit())?;
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        crate::observe::engine_event("liveness_edge_log", || {
            let reason = graph
                .liveness_atoms
                .as_ref()
                .map_or_else(|| Some("nothing prepared".into()), |p| p.not_ready());
            serde_json::json!({
                "edges": system::edge_count(graph),
                "from_log": reason.is_none(),
                "reason": reason,
            })
        });
        Some(Self {
            store,
            graph,
            automaton,
            atoms,
            steps,
            disjunct,
            width,
            system: RefCell::new((Vec::new(), false)),
        })
    }

    pub(super) fn fault(&self) -> Option<String> {
        system::fault(self.graph)
    }

    pub(super) fn count(&self) -> usize {
        self.graph.states.len() * self.width as usize
    }

    pub(super) fn state(&self, vertex: u32) -> u32 {
        vertex / self.width
    }

    pub(super) fn automaton_state(&self, vertex: u32) -> u32 {
        vertex % self.width
    }

    fn vertex(&self, vertex: u32) -> ProductVertex<'a> {
        ProductVertex {
            state: self.state(vertex),
            automaton: self.automaton_state(vertex),
            index: None,
        }
    }

    pub(super) fn initial(&self) -> Vec<u32> {
        let mut out = Vec::new();
        let states = product::initial_states(self.graph);
        for state in states {
            for automaton_state in &self.automaton.initial {
                if self.atoms.matches(state, &None, *automaton_state) {
                    out.push(state * self.width + automaton_state);
                }
            }
        }
        out
    }

    pub(super) fn successors(&self, vertex: u32, out: &mut Vec<(u32, u32)>) {
        out.clear();
        let state = self.state(vertex);
        let automaton_state = self.automaton_state(vertex);
        let mut system = self.system.borrow_mut();
        let (edges, flagged) = &mut *system;
        *flagged = system::successors_flagged(self.graph, state, edges);
        if !*flagged {
            let mut plain = Vec::new();
            system::successors(self.graph, state, &mut plain);
            edges.clear();
            edges.extend(plain.into_iter().map(|(edge, target)| (edge, target, 0)));
        }
        for (system_edge, target_state, _) in edges.iter() {
            if !self.steps.matches(automaton_state, &None, *system_edge) {
                continue;
            }
            for target in &self.automaton.states[automaton_state as usize].successors {
                if self.atoms.matches(*target_state, &None, *target) {
                    out.push((target_state * self.width + target, *system_edge));
                }
            }
        }
    }

    pub(super) fn restricted_successors(&self, vertex: u32, out: &mut Vec<(u32, u32)>) {
        self.successors(vertex, out);
        if self.disjunct.persistent.is_empty() {
            return;
        }
        let source = self.vertex(vertex);
        out.retain(|(_, system_edge)| {
            self.disjunct.persistent.iter().all(|id| {
                acceptance_conditions::holds(
                    self.store,
                    *id,
                    self.atoms,
                    self.steps,
                    &source,
                    *system_edge,
                )
            })
        });
    }

    fn holds(&self, id: FormulaId, vertex: u32, system_edge: u32) -> bool {
        acceptance_conditions::holds(
            self.store,
            id,
            self.atoms,
            self.steps,
            &self.vertex(vertex),
            system_edge,
        )
    }

    pub(super) fn recurring_count(&self) -> usize {
        self.disjunct.recurring.len()
    }

    pub(super) fn clause_count(&self) -> usize {
        self.disjunct.responses.len()
    }

    pub(super) fn taken(&self, system_edge: u32, condition: &FairCondition<'a>) -> bool {
        let system = self.system.borrow();
        let (edges, flagged) = &*system;
        if *flagged
            && let Some((_, _, flags)) = edges.iter().find(|(edge, _, _)| *edge == system_edge)
        {
            return system::flags_take(self.graph, system_edge, *flags, condition);
        }
        system::matches(self.graph, system_edge, condition)
    }

    pub(super) fn recurring(&self, index: usize, vertex: u32, system_edge: u32) -> bool {
        self.holds(self.disjunct.recurring[index], vertex, system_edge)
    }

    pub(super) fn answer(&self, clause: usize, vertex: u32, system_edge: u32) -> bool {
        self.holds(self.disjunct.responses[clause].2, vertex, system_edge)
    }

    pub(super) fn trigger(&self, clause: usize, vertex: u32) -> bool {
        let mut out = Vec::new();
        self.successors(vertex, &mut out);
        let first = out.first().map_or(0, |(_, system_edge)| *system_edge);
        !self.holds(self.disjunct.responses[clause].1, vertex, first)
    }

    pub(super) fn reach(&self) -> Option<Vec<u64>> {
        let mut seen = vec![0u64; self.count().div_ceil(64)];
        let mut first = |vertex: u32| {
            let (word, bit) = (vertex as usize / 64, 1u64 << (vertex % 64));
            let new = seen[word] & bit == 0;
            seen[word] |= bit;
            new
        };
        let mut queue = VecDeque::new();
        for vertex in self.initial() {
            if first(vertex) {
                queue.push_back(vertex);
            }
        }
        let mut out = Vec::new();
        let mut steps = 0u32;
        let mut longest = 0usize;
        while let Some(vertex) = queue.pop_front() {
            longest = longest.max(queue.len() + 1);
            steps = steps.wrapping_add(1);
            if steps.is_multiple_of(4096) && timed_out(self.graph) {
                return None;
            }
            self.successors(vertex, &mut out);
            for (target, _) in &out {
                if first(*target) {
                    queue.push_back(*target);
                }
            }
        }
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        if stack_meter::on() {
            crate::observe::engine_event("liveness_reach", || {
                serde_json::json!({
                    "slots": self.count(),
                    "reached": seen.iter().map(|word| word.count_ones() as u64).sum::<u64>(),
                    "longest_queue": longest,
                    "queue_bytes": queue.capacity() * 4,
                    "peak_resident": stack_meter::peak_resident(),
                })
            });
        }
        let _ = longest;
        Some(seen)
    }
}
