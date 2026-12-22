use super::*;

const STEP_BUDGET: usize = 4096;

impl<'a> ViewProbe<'a> {
    pub(super) fn fairness_conditions(&self) -> &[liveness::FairCondition<'a>] {
        self.fairness.as_deref().unwrap_or(&[])
    }
}

pub(super) struct ViewProbe<'a> {
    on: bool,
    spec: String,
    kept: HashMap<usize, Observed>,
    fairness: Option<Vec<liveness::FairCondition<'a>>>,
    ordered_properties: Vec<(String, String, ExprId)>,
    steps_left: usize,
    last: Option<(usize, usize)>,
    delivered: usize,
    inversions: usize,
}

#[derive(Clone)]
struct Observed {
    values: Vec<(String, String)>,
    later: Option<BTreeMap<String, String>>,
}

impl Drop for ViewProbe<'_> {
    fn drop(&mut self) {
        if self.on {
            let (delivered, inversions) = (self.delivered, self.inversions);
            crate::observe::engine_event(
                "view_probe_order",
                || serde_json::json!({ "delivered": delivered, "inversions": inversions }),
            );
        }
    }
}

impl<'a> ViewProbe<'a> {
    pub(super) fn new(
        explorer: &Explorer<'a>,
        spec: &str,
        has_view: bool,
        options: &Options,
    ) -> Self {
        #[cfg(test)]
        let has_view = has_view && !options.skip_view_probe;
        let on = has_view
            && !options.fingerprint
            && crate::check::spec_view_safety(explorer.checked, spec)
                .is_some_and(|view| options.probe_proved_safe_views || !view.proved_safe());
        Self {
            on,
            spec: spec.to_string(),
            kept: HashMap::default(),
            fairness: None,
            ordered_properties: Vec::new(),
            steps_left: STEP_BUDGET,
            last: None,
            delivered: 0,
            inversions: 0,
        }
    }

    pub(super) fn is_on(&self) -> bool {
        self.on
    }

    pub(super) fn with_properties(mut self, properties: &[(String, String, ExprId)]) -> Self {
        self.ordered_properties = properties.to_vec();
        self
    }

    pub(super) fn compare(
        &mut self,
        explorer: &Explorer<'a>,
        scenario: &str,
        graph: &mut Graph<'a>,
        ids: (usize, usize),
        dropped: &EncodedState,
        transition: &Transition<'a>,
    ) {
        let step = |_: &State<'a>| Some(step_text(explorer, transition));
        let properties = std::mem::take(&mut self.ordered_properties);
        self.compare_step(explorer, scenario, graph, &properties, ids, dropped, step);
        self.ordered_properties = properties;
    }

    pub(super) fn deliver(
        &mut self,
        explorer: &Explorer<'a>,
        scenario: &str,
        graph: &mut Graph<'a>,
        properties: &[(String, String, ExprId)],
        (source, t, kept): (usize, usize, usize),
        view_part: &[u8],
    ) {
        if !self.on {
            return;
        }
        self.delivered += 1;
        if self.last.is_some_and(|last| (source, t) < last) {
            self.inversions += 1;
        }
        self.last = Some((source, t));
        if graph.view_witness.is_some() {
            return;
        }
        let dropped = EncodedState::from_bytes(view_part.to_vec());
        match graph_state(explorer, graph, kept) {
            Ok(state) if EncodedState::encode(&state) == dropped => return,
            Ok(_) => {}
            Err(_) => return,
        }
        let step = |from: &State<'a>| {
            let transitions = explorer.successors(scenario, from).ok()?;
            transitions
                .get(t)
                .map(|transition| step_text(explorer, transition))
        };
        self.compare_step(
            explorer,
            scenario,
            graph,
            properties,
            (kept, source),
            &dropped,
            step,
        );
    }

    fn compare_step(
        &mut self,
        explorer: &Explorer<'a>,
        scenario: &str,
        graph: &mut Graph<'a>,
        properties: &[(String, String, ExprId)],
        (kept, source): (usize, usize),
        dropped: &EncodedState,
        step: impl FnOnce(&State<'a>) -> Option<String>,
    ) {
        if !self.on || graph.view_witness.is_some() {
            return;
        }
        let Ok(kept_state) = graph_state(explorer, graph, kept) else {
            return;
        };
        let dropped_state = dropped.decode_in(explorer);
        let stopped =
            graph.constraint_stopped.contains(&kept) || graph.action_stopped.contains(&kept);
        let steps = !stopped && self.steps_left > 0;
        let fairness = if steps && graph.liveness_rows_kept() {
            self.fair_conditions(explorer, scenario)
        } else {
            vec![]
        };
        let context = Context {
            explorer,
            scenario,
            properties,
            spec: &self.spec,
            fairness: &fairness,
        };
        let kept_observed = match self.kept.get(&kept) {
            Some(observed) if observed.later.is_some() || !steps => observed.clone(),
            _ => match context.observe(&kept_state, steps) {
                Some(observed) => observed,
                None => return,
            },
        };
        self.kept.insert(kept, kept_observed.clone());
        let Some(dropped_observed) = context.observe(&dropped_state, steps) else {
            return;
        };
        if steps {
            self.steps_left -= 1;
        }
        let Some((observation, kept_value, dropped_value)) =
            difference(&kept_observed, &dropped_observed)
        else {
            return;
        };
        let Ok(source_state) = graph_state(explorer, graph, source) else {
            return;
        };
        graph.view_witness = Some(trace::ViewWitness {
            observation,
            kept: state_text(explorer, &kept_state),
            dropped: state_text(explorer, &dropped_state),
            reached_by: format!(
                "{} from {}",
                step(&source_state).unwrap_or_default(),
                state_text(explorer, &source_state)
            ),
            kept_value,
            dropped_value,
        });
    }

    fn fair_conditions(
        &mut self,
        explorer: &Explorer<'a>,
        scenario: &str,
    ) -> Vec<liveness::FairCondition<'a>> {
        self.fairness
            .get_or_insert_with(|| {
                liveness::fairness(explorer, scenario, &self.spec)
                    .map(|(conditions, _)| conditions)
                    .unwrap_or_default()
            })
            .clone()
    }
}

fn difference(kept: &Observed, dropped: &Observed) -> Option<(String, String, String)> {
    if let Some(((what, kept_value), (_, dropped_value))) = kept
        .values
        .iter()
        .zip(&dropped.values)
        .find(|((_, kept), (_, dropped))| kept != dropped)
    {
        return Some((what.clone(), kept_value.clone(), dropped_value.clone()));
    }
    let (Some(kept), Some(dropped)) = (&kept.later, &dropped.later) else {
        return None;
    };
    let only = |one: &BTreeMap<String, String>, other: &BTreeMap<String, String>| {
        one.iter()
            .find(|(values, _)| !other.contains_key(*values))
            .map(|(values, step)| (values.clone(), step.clone()))
    };
    if let Some((values, step)) = only(dropped, kept) {
        return Some((
            format!("a step to a state with {values}"),
            "none".into(),
            step,
        ));
    }
    only(kept, dropped).map(|(values, step)| {
        (
            format!("a step to a state with {values}"),
            step,
            "none".into(),
        )
    })
}

struct Context<'c, 'a> {
    explorer: &'c Explorer<'a>,
    scenario: &'c str,
    properties: &'c [(String, String, ExprId)],
    spec: &'c str,
    fairness: &'c [liveness::FairCondition<'a>],
}

impl<'a> Context<'_, 'a> {
    fn observe(&self, state: &State<'a>, steps: bool) -> Option<Observed> {
        let mut values = self.checks(state)?;
        if !steps {
            return Some(Observed {
                values,
                later: None,
            });
        }
        let transitions = self.explorer.successors(self.scenario, state).ok()?;
        if !allows_deadlock(self.explorer.checked, self.spec) {
            let deadlock = !transitions::has_step(&transitions);
            values.push(("deadlock".into(), deadlock.to_string()));
        }
        for condition in self.fairness {
            let enabled = transitions.iter().any(|transition| {
                transition.assertion.is_none()
                    && liveness::matching_fairness_instances(
                        self.explorer,
                        self.scenario,
                        state,
                        &transition.successor,
                        &transition.instances,
                        std::slice::from_ref(condition),
                        usize::MAX,
                        &EncodedState::encode(&transition.successor),
                        &mut fairness_cache::Successors::new(None),
                    )
                    .is_ok_and(|matches| !matches.is_empty())
            });
            let what = format!("whether {} is enabled", condition.describe(self.explorer));
            values.push((what, enabled.to_string()));
        }
        let mut later = BTreeMap::new();
        later.insert(check_text(&self.checks(state)?), "stuttering".into());
        for transition in transitions.iter().filter(|t| t.assertion.is_none()) {
            let checks = check_text(&self.checks(&transition.successor)?);
            later.entry(checks).or_insert_with(|| {
                format!(
                    "{} to {}",
                    step_text(self.explorer, transition),
                    state_text(self.explorer, &transition.successor)
                )
            });
        }
        Some(Observed {
            values,
            later: Some(later),
        })
    }

    fn checks(&self, state: &State<'a>) -> Option<Vec<(String, String)>> {
        let explorer = self.explorer;
        let mut environment = explorer.scenario_environment(self.scenario).ok()?;
        let mut cache = eval_cache::CacheLease::new();
        let mut values = self
            .properties
            .iter()
            .map(|(name, kind, expression)| {
                let value = match explorer.eval_bool_cached(
                    *expression,
                    Some(state),
                    &mut environment,
                    &mut cache,
                ) {
                    Ok(value) => value.to_string(),
                    Err(error) => format!("error: {error}"),
                };
                (format!("{kind} {name}"), value)
            })
            .collect::<Vec<_>>();
        let typed = match explorer.structural(state, &mut environment) {
            Ok(true) => "passes".to_string(),
            Ok(false) => "fails".to_string(),
            Err(error) => format!("error: {error}"),
        };
        values.push(("the type check".into(), typed));
        Some(values)
    }
}

fn check_text(values: &[(String, String)]) -> String {
    values
        .iter()
        .map(|(what, value)| format!("{what} = {value}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn step_text<'a>(explorer: &Explorer<'a>, transition: &Transition<'a>) -> String {
    let arguments = transition
        .named_arguments(explorer)
        .map(|(name, value)| format!("{name} = {}", trace_value(explorer, value).human()))
        .collect::<Vec<_>>();
    if arguments.is_empty() {
        transition.action_name(explorer).to_string()
    } else {
        format!(
            "{}({})",
            transition.action_name(explorer),
            arguments.join(", ")
        )
    }
}

fn state_text<'a>(explorer: &Explorer<'a>, state: &State<'a>) -> String {
    explorer
        .model
        .states
        .iter()
        .enumerate()
        .map(|(index, symbol)| {
            format!(
                "{} = {}",
                explorer.model.symbol(*symbol).source_name,
                trace_value(explorer, &state.0[index]).human()
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn mark_unsafe_view(report: &mut JobReport, explorer: &Explorer<'_>, graph: &Graph<'_>) {
    let Some(witness) = &graph.view_witness else {
        return;
    };
    let Some(view) = crate::check::spec_view_safety(explorer.checked, &report.spec) else {
        return;
    };
    let names = &explorer.checked.names;
    let name = names.display(&view.view).to_string();
    report.actual = Actual::ToolError;
    report.matched = false;
    report.trace = None;
    report.reason = None;
    report.error = Some(trace::unsafe_view_error(
        &name,
        names.display(&report.spec),
        witness,
    ));
    report.view = Some(trace::ViewMark {
        name,
        state: trace::ViewState::ProvedUnsafe,
        applied: true,
        conditional: None,
        reason: None,
        witness: Some(witness.clone()),
        accepted: false,
        verdict_matched: false,
        tlc_rule: None,
    });
}
