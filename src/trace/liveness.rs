use super::*;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct ActionKey {
    name: String,
    arguments: Vec<(String, Value)>,
}

impl ActionKey {
    fn call(&self, names: &crate::modules::NameTable) -> String {
        self.shown(names).0
    }

    fn shown(&self, names: &crate::modules::NameTable) -> (String, Vec<Argument>) {
        let mut action = Action {
            name: self.name.clone(),
            arguments: self
                .arguments
                .iter()
                .map(|(name, value)| Argument {
                    name: name.clone(),
                    value: value.clone(),
                })
                .collect(),
            source: None,
        };
        translate_action(&mut action, names);
        let call = step_form::step_form(&self.name, &action, names).call;
        let indices = step_form::index_names(&self.name, names);
        for (argument, (_, authored)) in action.arguments.iter_mut().zip(indices) {
            argument.name = authored.to_string();
        }
        (call, action.arguments)
    }

    fn step(&self, names: &crate::modules::NameTable) -> Option<(String, Vec<Value>)> {
        let count = names
            .action_parameter_count(&self.name)
            .unwrap_or(self.arguments.len());
        let values = self.arguments.get(..count)?;
        Some((
            self.name.clone(),
            values.iter().map(|(_, value)| value.clone()).collect(),
        ))
    }
}

pub(crate) fn diagnose_liveness(
    model: &core::Model,
    checked: &Checked,
    scenario: &str,
    spec: &str,
    decoded: &DecodedTrace,
) -> Option<Diagnosis> {
    let end = decoded.trace.end.as_ref()?;
    let (cycle_start, cycle_states): (usize, Vec<_>) = match end {
        TraceEnd::Stuttering { step } => {
            let index = decoded.states.len().checked_sub(1)?;
            (*step, vec![decoded.states.get(index)?])
        }
        TraceEnd::Loop { step } => (
            *step,
            decoded.states.get(*step..)?.iter().collect::<Vec<_>>(),
        ),
    };
    if cycle_states.is_empty() {
        return None;
    }
    let arena = crate::explore::ValueArena::default();
    let explorer = explore::Explorer::new(model, checked, &arena);
    let mut enabled: BTreeMap<ActionKey, Vec<bool>> = BTreeMap::new();
    let mut unchanged = BTreeSet::new();
    let mut any_enabled = false;
    let mut resolved_states = Vec::new();
    let mut cycle_transitions = Vec::new();
    let mut reconstruction = Reconstruction::default();
    for (position, values) in cycle_states.iter().enumerate() {
        let state = explorer
            .state_from_trace_values(values)
            .or_else(|| reconstruction.find(&explorer, scenario, values, RECONSTRUCTION_STATES))?;
        let transitions = explorer.successors(scenario, &state).ok()?;
        any_enabled |= !transitions.is_empty();
        let mut keys = BTreeSet::new();
        for transition in &transitions {
            let key = ActionKey {
                name: transition.action_name(&explorer).into(),
                arguments: transition
                    .named_arguments(&explorer)
                    .map(|(name, value)| (name.into(), explore::trace_value(&explorer, value)))
                    .collect(),
            };
            if transition.successor == state {
                unchanged.insert(key);
            } else {
                keys.insert(key);
            }
        }
        for pattern in enabled.values_mut() {
            pattern.push(false);
        }
        for key in keys {
            enabled
                .entry(key)
                .or_insert_with(|| vec![false; position + 1])[position] = true;
        }
        resolved_states.push(state);
        cycle_transitions.push(transitions);
    }
    if !any_enabled {
        return Some(Diagnosis {
            kind: "deadlock_like_end".into(),
            actions: vec![],
            loop_actions: vec![],
        });
    }
    let mut taken = match end {
        TraceEnd::Stuttering { .. } => BTreeSet::new(),
        TraceEnd::Loop { step } => decoded
            .trace
            .steps
            .iter()
            .skip(step.saturating_add(1))
            .map(|step| ActionKey {
                name: step.action.name.clone(),
                arguments: step
                    .action
                    .arguments
                    .iter()
                    .map(|argument| (argument.name.clone(), argument.value.clone()))
                    .collect(),
            })
            .collect(),
    };
    if matches!(end, TraceEnd::Loop { .. })
        && let (Some(first), Some(transitions)) =
            (resolved_states.first(), cycle_transitions.last())
    {
        taken.extend(
            transitions
                .iter()
                .filter(|transition| &transition.successor == first)
                .map(|transition| ActionKey {
                    name: transition.action_name(&explorer).into(),
                    arguments: transition
                        .named_arguments(&explorer)
                        .map(|(name, value)| (name.into(), explore::trace_value(&explorer, value)))
                        .collect(),
                }),
        );
    }
    let mut loop_actions = Vec::new();
    for key in &taken {
        let call = key.call(&checked.names);
        if !loop_actions.contains(&call) {
            loop_actions.push(call);
        }
    }
    let mut happens = BTreeSet::new();
    let mut unmatched = BTreeSet::new();
    for key in &taken {
        if let Some(step) = key.step(&checked.names) {
            happens.insert(step);
        } else {
            unmatched.insert(key.name.clone());
        }
    }
    let fair = spec_fairness(checked, scenario);
    let no_change: BTreeSet<ActionKey> = if matches!(end, TraceEnd::Stuttering { .. }) {
        unchanged
            .into_iter()
            .filter(|key| !enabled.contains_key(key))
            .collect()
    } else {
        BTreeSet::new()
    };
    let mut actions = enabled
        .into_iter()
        .filter(|(_, pattern)| pattern.iter().any(|enabled| *enabled))
        .filter(|(key, _)| {
            !unmatched.contains(&key.name)
                && key
                    .step(&checked.names)
                    .is_some_and(|step| !happens.contains(&step))
        })
        .filter(|(key, pattern)| {
            let continuous = pattern.iter().all(|enabled| *enabled);
            !fair
                .iter()
                .any(|(name, strong)| name == &key.name && (*strong || continuous))
        })
        .map(|(key, pattern)| {
            let continuous = pattern.iter().all(|enabled| *enabled);
            let env = checked.declarations.iter().any(|declaration| {
                declaration.name == key.name
                    && declaration.env
                    && matches!(
                        declaration.kind,
                        DeclKind::Action(..) | DeclKind::Branch(..)
                    )
            });
            let fair_name = checked.names.fairness_action_name(&key.name);
            let (call, arguments) = key.shown(&checked.names);
            DiagnosisAction {
                suggested_fairness: if continuous {
                    format!("fair {fair_name}")
                } else {
                    format!("strong fair {fair_name}")
                },
                call,
                name: key.name,
                arguments,
                env,
                enabled_pattern: if continuous {
                    "continuous".into()
                } else {
                    "intermittent".into()
                },
                from_step: continuous.then_some(cycle_start),
                clause: String::new(),
                step_calls: None,
                own_guard: None,
            }
        })
        .collect::<Vec<_>>();
    let gap = !actions.is_empty();
    actions.extend(no_change.into_iter().map(|key| {
        let (call, arguments) = key.shown(&checked.names);
        DiagnosisAction {
            suggested_fairness: String::new(),
            call,
            env: false,
            enabled_pattern: NO_CHANGE_PATTERN.into(),
            from_step: Some(cycle_start),
            name: key.name,
            arguments,
            clause: String::new(),
            step_calls: None,
            own_guard: None,
        }
    }));
    let closes = matches!(end, TraceEnd::Loop { .. });
    let mut named = BTreeSet::new();
    for found in explore::step_cannot_take(
        &explorer,
        scenario,
        spec,
        &resolved_states,
        &cycle_transitions,
        closes,
    ) {
        let key = ActionKey {
            name: found.action.into(),
            arguments: found
                .arguments
                .iter()
                .map(|(name, value)| ((*name).into(), explore::trace_value(&explorer, value)))
                .collect(),
        };
        if !named.insert(key.clone()) {
            continue;
        }
        let (call, arguments) = key.shown(&checked.names);
        let fair_name = checked.names.fairness_action_name(&key.name);
        let clause = if found.strong {
            format!("strong fair {fair_name}")
        } else {
            format!("fair {fair_name}")
        };
        actions.push(DiagnosisAction {
            suggested_fairness: String::new(),
            call,
            env: false,
            enabled_pattern: STEP_CANNOT_TAKE_PATTERN.into(),
            from_step: Some(cycle_start + found.position),
            name: key.name,
            arguments,
            clause,
            step_calls: Some(found.step_calls),
            own_guard: Some(found.own_guard),
        });
    }
    Some(Diagnosis {
        kind: if gap {
            "fairness_gap".into()
        } else {
            "no_fairness_gap".into()
        },
        actions,
        loop_actions,
    })
}

fn spec_fairness(checked: &Checked, scenario: &str) -> Vec<(String, bool)> {
    let owners = checked
        .declarations
        .iter()
        .filter(|declaration| declaration.name == scenario)
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Scenario { spec, .. } => Some(spec.as_deref()),
            _ => None,
        })
        .collect::<Vec<_>>();
    checked
        .declarations
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Spec { fairness, .. }
                if declaration.name == scenario
                    || owners
                        .iter()
                        .any(|owner| owner.is_none_or(|owner| owner == declaration.name)) =>
            {
                Some(fairness)
            }
            _ => None,
        })
        .flatten()
        .filter_map(|clause| match &clause.target.kind {
            ExprKind::Call(..) => None,
            _ if clause.variables.is_some() => None,
            _ => Some((crate::check::call_name(&clause.target)?, clause.strong)),
        })
        .collect()
}

const RECONSTRUCTION_STATES: usize = 20_000;

#[derive(Default)]
struct Reconstruction<'a> {
    queue: std::collections::VecDeque<explore::State<'a>>,
    seen: std::collections::HashSet<explore::State<'a>>,
    values: BTreeMap<BTreeMap<String, Value>, explore::State<'a>>,
    pending: Option<explore::State<'a>>,
    started: bool,
    stopped: bool,
}

impl<'a> Reconstruction<'a> {
    fn find(
        &mut self,
        explorer: &explore::Explorer<'a>,
        scenario: &str,
        expected: &BTreeMap<String, Value>,
        max_states: usize,
    ) -> Option<explore::State<'a>> {
        if let Some(state) = self.values.get(expected) {
            return Some(state.clone());
        }
        if !self.started {
            self.started = true;
            match explorer.initial_states(scenario) {
                Ok(states) => self.queue = states.into(),
                Err(_) => self.stopped = true,
            }
        }
        while !self.stopped {
            if let Some(state) = self.pending.take() {
                if self.seen.len() >= max_states {
                    self.stopped = true;
                    break;
                }
                let Ok(transitions) = explorer.successors(scenario, &state) else {
                    self.stopped = true;
                    break;
                };
                for transition in transitions {
                    if !self.seen.contains(&transition.successor) {
                        self.queue.push_back(transition.successor);
                    }
                }
            }
            let Some(state) = self.queue.pop_front() else {
                self.stopped = true;
                break;
            };
            if !self.seen.insert(state.clone()) {
                continue;
            }
            let actual = explorer
                .state_values(&state)
                .into_iter()
                .collect::<BTreeMap<_, _>>();
            self.values
                .entry(actual.clone())
                .or_insert_with(|| state.clone());
            self.pending = Some(state.clone());
            if &actual == expected {
                return Some(state);
            }
        }
        None
    }
}

#[cfg(test)]
mod cost_tests {
    use super::*;
    #[test]
    fn cost_reconstruction_reuses_bfs_and_preserves_limit_boundary() {
        let checked = crate::check::check(
            crate::parser::parse(
                "reconstruction.tal",
                "state x: Int\ninit { x = 0 }\nstep { next { x' = x + 1 } }\nspec main {}\n",
            )
            .unwrap(),
        )
        .unwrap();
        let model = crate::backend::resolve::resolve(&checked).unwrap();
        let arena = crate::explore::ValueArena::default();
        let explorer = explore::Explorer::new(&model, &checked, &arena);
        let expected = |i: usize| BTreeMap::from([("x".to_owned(), Value::Int(i.to_string()))]);
        let mut reconstruction = Reconstruction::default();
        for i in 0..20_000 {
            let state = reconstruction
                .find(&explorer, "default", &expected(i), 20_000)
                .unwrap();
            assert_eq!(
                explorer
                    .state_values(&state)
                    .into_iter()
                    .collect::<BTreeMap<_, _>>(),
                expected(i)
            );
        }
        assert!(
            reconstruction
                .find(&explorer, "default", &expected(20_000), 20_000)
                .is_none()
        );
        assert!(
            reconstruction
                .find(&explorer, "default", &expected(19_999), 20_000)
                .is_some()
        );
        assert!(
            reconstruction
                .find(&explorer, "default", &expected(0), 20_000)
                .is_some()
        );
    }
}
