use super::*;

pub(in crate::explore) const VIEW_STEP: &str = "kept by view";

const LAPS: usize = 3;

pub(super) struct Observer<'s, 'b, 'a> {
    pub store: &'b FormulaStore<'s, 'a>,
    pub atoms: Vec<ExpressionRef<'a>>,
    pub steps: Vec<ExpressionRef<'a>>,
}

impl<'s, 'b, 'a> Observer<'s, 'b, 'a> {
    pub(super) fn new(
        store: &'b FormulaStore<'s, 'a>,
        atoms: &AtomValues<'a>,
        steps: &StepValues<'a>,
    ) -> Self {
        let mut step_atoms: Vec<ExpressionRef<'a>> = vec![];
        for (expression, _) in steps.ids.keys() {
            if !step_atoms.contains(expression) {
                step_atoms.push(expression.clone());
            }
        }
        Self {
            store,
            atoms: atoms.ids.keys().cloned().collect(),
            steps: step_atoms,
        }
    }

    fn state(&self, state: &State<'a>) -> Option<Vec<Value<'a>>> {
        self.atoms
            .iter()
            .map(|atom| self.store.eval(atom, Some(state)).ok())
            .collect()
    }

    fn step(&self, before: &State<'a>, after: &State<'a>) -> Option<Vec<bool>> {
        self.steps
            .iter()
            .map(|atom| self.store.eval_step(atom, before, after).ok())
            .collect()
    }
}

#[derive(Clone)]
struct Replay<'r, 's, 'b, 'a> {
    explorer: &'r Explorer<'a>,
    graph: &'r Graph<'a>,
    spec: &'r str,
    view: String,
    observer: Option<&'r Observer<'s, 'b, 'a>>,
    conditions: Vec<FairCondition<'a>>,
    real: State<'a>,
    steps: Vec<Step>,
    states: Vec<BTreeMap<String, trace::Value>>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn replay<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    product: &Product<'a>,
    spec: &str,
    observer: Option<&Observer<'_, '_, 'a>>,
    (steps, states): (Vec<Step>, Vec<BTreeMap<String, trace::Value>>),
    initial: u32,
    prefix: &[u32],
    cycle: &[u32],
) -> Counterexample {
    let (_, _, view) = explorer.spec_clauses(spec);
    let view = view.map_or_else(String::new, |view| {
        explorer
            .checked
            .names
            .display(&explorer.model.symbol(view).source_name)
            .to_string()
    });
    let conditions =
        fairness(explorer, &graph.scenario, spec).map_or_else(|_| vec![], |(direct, _)| direct);
    let mut replay = Replay {
        explorer,
        graph,
        spec,
        view,
        observer,
        conditions,
        real: stored(explorer, graph, initial),
        steps,
        states,
    };
    let mut kept = initial;
    for edge in prefix {
        kept = replay.edge(kept, product.edges[*edge as usize].system_edge);
    }
    let loop_step = replay.steps.len() - 1;
    let stuttering = cycle.iter().all(|edge| {
        let system = product.edges[*edge as usize].system_edge;
        !system::changes_state(graph, system)
    });
    let end = if stuttering {
        TraceEnd::Stuttering { step: loop_step }
    } else {
        let mut attempt = replay.clone();
        let mut closed = None;
        for _ in 0..LAPS {
            let (start_step, start_state) = (attempt.steps.len() - 1, attempt.real.clone());
            attempt.lap(kept, product, cycle);
            if attempt.real == start_state {
                closed = Some(start_step);
                break;
            }
        }
        match closed {
            Some(start_step) => {
                replay = attempt;
                TraceEnd::Loop { step: start_step }
            }
            None => {
                let loop_state = replay.real.clone();
                replay.lap(kept, product, cycle);
                replay.jump(loop_state);
                TraceEnd::Loop { step: loop_step }
            }
        }
    };
    Counterexample {
        trace: Trace {
            steps: replay.steps,
            end: Some(end),
            stored: Default::default(),
        },
        states: replay.states,
    }
}

fn stored<'a>(explorer: &Explorer<'a>, graph: &Graph<'a>, state: u32) -> State<'a> {
    graph_state(explorer, graph, state as usize)
        .expect("stored native state can be reconstructed for liveness trace")
}

impl<'a> Replay<'_, '_, '_, 'a> {
    fn lap(&mut self, kept: u32, product: &Product<'a>, cycle: &[u32]) {
        let mut next = kept;
        for edge in cycle {
            next = self.edge(next, product.edges[*edge as usize].system_edge);
        }
    }

    fn edge(&mut self, kept: u32, system_edge: u32) -> u32 {
        let graph_edge = self.graph.edge(system_edge);
        let target = graph_edge.target;
        let Some(label) = graph_edge
            .transition
            .map(|label| &self.graph.labels[label as usize])
        else {
            let real = self.real.clone();
            self.push(stutter(), &real, None);
            return target;
        };
        let source = stored(self.explorer, self.graph, kept);
        let generated = graph_edge.concrete_successor.as_ref().map_or_else(
            || stored(self.explorer, self.graph, target),
            |successor| successor.decode_in(self.explorer),
        );
        let found = if self.real == source {
            Some(generated.clone())
        } else {
            self.matching_step(label, &graph_edge, &source, &generated, target)
        };
        let reached = match found {
            Some(reached) => reached,
            None => {
                self.jump(source);
                generated
            }
        };
        self.push(action(self.explorer, label), &reached, Some(label));
        let kept_target = stored(self.explorer, self.graph, target);
        if reached != kept_target && !self.agrees(&reached, &kept_target) {
            self.jump(kept_target);
        }
        target
    }

    fn matching_step(
        &self,
        label: &TransitionLabel<'a>,
        graph_edge: &GraphEdge<'a>,
        source: &State<'a>,
        generated: &State<'a>,
        target: u32,
    ) -> Option<State<'a>> {
        let kept_target = stored(self.explorer, self.graph, target);
        let wanted = self
            .observer
            .map(|observer| observer.step(source, generated));
        let mut fair = self.fair_steps(&self.real).ok()?;
        fair.retain(|(transition, _)| {
            transition.action == label.action && transition.arguments == label.arguments
        });
        fair.into_iter()
            .find(|(transition, instances)| {
                let after = &transition.successor;
                (*after != self.real) == graph_edge.changes_state
                    && same_instances(instances, &graph_edge.fairness_instances)
                    && self
                        .explorer
                        .same_view(self.spec, &self.graph.scenario, after, &kept_target)
                        .unwrap_or(false)
                    && wanted.as_ref().is_none_or(|wanted| {
                        self.observer
                            .map(|observer| observer.step(&self.real, after))
                            .as_ref()
                            == Some(wanted)
                    })
            })
            .map(|(transition, _)| transition.successor)
    }

    fn fair_steps(
        &self,
        state: &State<'a>,
    ) -> Result<Vec<(Transition<'a>, Vec<ActionInstance<'a>>)>, RuntimeError> {
        let mut cache = fairness_cache::Successors::new(None);
        self.explorer
            .successors(&self.graph.scenario, state)?
            .into_iter()
            .map(|transition| {
                let encoded = EncodedState::encode(&transition.successor);
                let instances = matching_fairness_instances(
                    self.explorer,
                    &self.graph.scenario,
                    state,
                    &transition.successor,
                    &transition.instances,
                    &self.conditions,
                    usize::MAX,
                    &encoded,
                    &mut cache,
                )?;
                Ok((transition, instances))
            })
            .collect()
    }

    fn agrees(&self, reached: &State<'a>, kept: &State<'a>) -> bool {
        let atoms = self.observer.is_none_or(|observer| {
            let reached = observer.state(reached);
            reached.is_some() && reached == observer.state(kept)
        });
        let mapped =
            |state| super::mapped_state_values(self.explorer, &self.graph.scenario, state).ok();
        let mapped = matches!((mapped(reached), mapped(kept)), (Some(a), Some(b)) if a == b);
        atoms && mapped && {
            let enabled = |state| {
                self.fair_steps(state).ok().map(|steps| {
                    let mut instances: Vec<ActionInstance<'a>> = vec![];
                    for instance in steps.into_iter().flat_map(|(_, instances)| instances) {
                        if !instances.contains(&instance) {
                            instances.push(instance);
                        }
                    }
                    instances
                })
            };
            match (enabled(reached), enabled(kept)) {
                (Some(reached), Some(kept)) => same_instances(&reached, &kept),
                _ => false,
            }
        }
    }

    fn jump(&mut self, kept: State<'a>) {
        let name = format!("{VIEW_STEP} {}", self.view);
        self.push(
            trace::Action {
                name,
                arguments: vec![],
                source: None,
            },
            &kept,
            None,
        );
    }

    fn push(
        &mut self,
        action: trace::Action,
        after: &State<'a>,
        label: Option<&TransitionLabel<'a>>,
    ) {
        let mut changes = state_changes(self.explorer, Some(&self.real), after);
        let branch = label.and_then(|label| {
            super::annotate_changes(self.explorer.checked, &label.edge, &mut changes)
        });
        self.steps.push(Step {
            fits: None,
            index: self.steps.len(),
            initial: false,
            action,
            branch,
            changes,
            mapped: super::mapped_state_values(self.explorer, &self.graph.scenario, after)
                .ok()
                .flatten(),
        });
        self.real = after.clone();
        self.states.push(state_values(self.explorer, after));
    }
}

fn same_instances<'a>(left: &[ActionInstance<'a>], right: &[ActionInstance<'a>]) -> bool {
    left.len() == right.len() && left.iter().all(|instance| right.contains(instance))
}

fn stutter() -> trace::Action {
    trace::Action {
        name: "stutter".into(),
        arguments: vec![],
        source: None,
    }
}

fn action<'a>(explorer: &Explorer<'a>, label: &TransitionLabel<'a>) -> trace::Action {
    trace::Action {
        name: label.action_name(explorer).into(),
        arguments: label
            .named_arguments(explorer)
            .map(|(name, value)| Argument {
                name: name.into(),
                value: trace_value(explorer, value),
            })
            .collect(),
        source: Some((*label.source).clone()),
    }
}

pub(super) fn view_step_diagnosis(trace: &Trace) -> Option<Diagnosis> {
    trace.steps.iter().find_map(|step| {
        step.action
            .name
            .strip_prefix(VIEW_STEP)
            .map(|view| Diagnosis {
                kind: format!("view_step:{}", view.trim()),
                actions: vec![],
                loop_actions: vec![],
            })
    })
}
