use super::*;

pub(super) struct Disjunct {
    pub root: FormulaId,
    pub recurring: Vec<FormulaId>,
    pub persistent: Vec<FormulaId>,
    pub responses: Vec<(FormulaId, FormulaId, FormulaId)>,
}

impl Disjunct {
    pub(super) fn without_responses(&self, store: &mut FormulaStore<'_, '_>) -> Disjunct {
        let mut root = self.root;
        for (clause, _, _) in &self.responses {
            root = store.and(root, *clause);
        }
        Disjunct {
            root,
            recurring: self.recurring.clone(),
            persistent: self.persistent.clone(),
            responses: vec![],
        }
    }
}

pub(super) struct Response {
    pub trigger: Vec<bool>,
    pub answer: Vec<bool>,
}

impl FormulaStore<'_, '_> {
    fn state_only(&self, id: FormulaId) -> bool {
        match *self.formula(id) {
            Formula::True | Formula::False | Formula::Literal(..) => true,
            Formula::And(left, right) | Formula::Or(left, right) => {
                self.state_only(left) && self.state_only(right)
            }
            _ => false,
        }
    }

    fn response(&self, always: FormulaId) -> Option<(FormulaId, FormulaId)> {
        let Formula::Or(left, right) = *self.formula(always) else {
            return None;
        };
        for (not_p, eventual) in [(left, right), (right, left)] {
            if let Formula::Until(0, answer) = *self.formula(eventual)
                && self.state_only(not_p)
                && self.state_or_step(answer)
            {
                return Some((not_p, answer));
            }
        }
        None
    }

    fn state_or_step(&self, id: FormulaId) -> bool {
        match *self.formula(id) {
            Formula::True | Formula::False | Formula::Literal(..) | Formula::Step(..) => true,
            Formula::And(left, right) | Formula::Or(left, right) => {
                self.state_or_step(left) && self.state_or_step(right)
            }
            _ => false,
        }
    }

    pub(super) fn acceptance_disjuncts(
        &mut self,
        root: FormulaId,
        deadline: Option<Instant>,
    ) -> Option<Vec<Disjunct>> {
        fn dnf(
            store: &FormulaStore<'_, '_>,
            root: FormulaId,
            deadline: Option<Instant>,
        ) -> Option<Vec<Vec<FormulaId>>> {
            if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                return None;
            }
            match *store.formula(root) {
                Formula::Or(left, right) => {
                    let mut terms = dnf(store, left, deadline)?;
                    terms.extend(dnf(store, right, deadline)?);
                    Some(terms)
                }
                Formula::And(left, right) => {
                    let left = dnf(store, left, deadline)?;
                    let right = dnf(store, right, deadline)?;
                    let mut terms = Vec::new();
                    for a in &left {
                        for b in &right {
                            if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                                return None;
                            }
                            let mut term = a.clone();
                            term.extend(b);
                            terms.push(term);
                        }
                    }
                    Some(terms)
                }
                _ => Some(vec![vec![root]]),
            }
        }
        let terms = dnf(self, root, deadline)?;
        Some(
            terms
                .into_iter()
                .map(|term| {
                    let mut disjunct = Disjunct {
                        root: 0,
                        recurring: vec![],
                        persistent: vec![],
                        responses: vec![],
                    };
                    for clause in term {
                        match *self.formula(clause) {
                            Formula::Release(1, eventual) => {
                                if let Formula::Until(0, predicate) = *self.formula(eventual)
                                    && self.state_or_step(predicate)
                                {
                                    disjunct.recurring.push(predicate);
                                    continue;
                                }
                                if let Some((not_p, answer)) = self.response(eventual) {
                                    disjunct.responses.push((clause, not_p, answer));
                                    continue;
                                }
                            }
                            Formula::Until(0, always) => {
                                if let Formula::Release(1, predicate) = *self.formula(always)
                                    && self.state_or_step(predicate)
                                {
                                    disjunct.persistent.push(predicate);
                                    continue;
                                }
                            }
                            _ => {}
                        }
                        disjunct.root = self.and(disjunct.root, clause);
                    }
                    disjunct
                })
                .collect(),
        )
    }
}

pub(super) fn holds<'a>(
    store: &FormulaStore<'_, 'a>,
    id: FormulaId,
    atoms: &AtomValues<'a>,
    steps: &StepValues<'a>,
    vertex: &ProductVertex<'a>,
    edge: u32,
) -> bool {
    match store.formula(id) {
        Formula::True => true,
        Formula::False => false,
        Formula::Literal(expression, positive) => {
            atoms
                .values
                .get(vertex.state, &vertex.index, atoms.ids[expression])
                == *positive
        }
        Formula::Step(expression, inner, positive) => {
            steps.values.get(
                edge,
                &vertex.index,
                steps.ids[&(expression.clone(), *inner)],
            ) == *positive
        }
        Formula::And(left, right) => {
            holds(store, *left, atoms, steps, vertex, edge)
                && holds(store, *right, atoms, steps, vertex, edge)
        }
        Formula::Or(left, right) => {
            holds(store, *left, atoms, steps, vertex, edge)
                || holds(store, *right, atoms, steps, vertex, edge)
        }
        _ => unreachable!("extracted predicate contains a temporal operator"),
    }
}

pub(super) fn restrict<'a>(
    store: &FormulaStore<'_, 'a>,
    product: &mut Product<'a>,
    graph: &Graph<'a>,
    atoms: &AtomValues<'a>,
    steps: &StepValues<'a>,
    disjunct: &Disjunct,
) -> Result<Vec<Vec<bool>>, RuntimeError> {
    if disjunct.recurring.is_empty() && disjunct.persistent.is_empty() {
        return Ok(vec![]);
    }
    let mut witnesses = vec![vec![false; product.edges.len()]; disjunct.recurring.len()];
    for (source, adjacency) in product.adjacency.iter_mut().enumerate() {
        if timed_out(graph) {
            return Err(engine_error(
                store.explorer,
                "native liveness checking timed out".into(),
            ));
        }
        let vertex = &product.vertices[source];
        adjacency.retain(|edge| {
            let system = product.edges[*edge as usize].system_edge;
            if !disjunct
                .persistent
                .iter()
                .all(|id| holds(store, *id, atoms, steps, vertex, system))
            {
                return false;
            }
            for (id, witness) in disjunct.recurring.iter().zip(&mut witnesses) {
                witness[*edge as usize] = holds(store, *id, atoms, steps, vertex, system);
            }
            true
        });
    }
    Ok(witnesses)
}

pub(super) fn responses<'a>(
    store: &FormulaStore<'_, 'a>,
    product: &Product<'a>,
    graph: &Graph<'a>,
    atoms: &AtomValues<'a>,
    steps: &StepValues<'a>,
    disjunct: &Disjunct,
) -> Result<Vec<Response>, RuntimeError> {
    let mut responses = Vec::with_capacity(disjunct.responses.len());
    for (_, not_p, answer) in &disjunct.responses {
        if timed_out(graph) {
            return Err(engine_error(
                store.explorer,
                "native liveness checking timed out".into(),
            ));
        }
        let mut response = Response {
            trigger: vec![false; product.vertices.len()],
            answer: vec![false; product.edges.len()],
        };
        for (source, adjacency) in product.adjacency.iter().enumerate() {
            let vertex = &product.vertices[source];
            let first = adjacency
                .first()
                .map_or(0, |edge| product.edges[*edge as usize].system_edge);
            response.trigger[source] = !holds(store, *not_p, atoms, steps, vertex, first);
            for edge in adjacency {
                let system = product.edges[*edge as usize].system_edge;
                response.answer[*edge as usize] =
                    holds(store, *answer, atoms, steps, vertex, system);
            }
        }
        responses.push(response);
    }
    Ok(responses)
}
