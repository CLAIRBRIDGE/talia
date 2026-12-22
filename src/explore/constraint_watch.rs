use super::compiled_eval::Node;
use super::*;
use crate::modules::ConstraintWatch;

#[path = "constraint_break.rs"]
mod constraint_break;
pub(crate) use constraint_break::engine_break_warning;

struct Watch<'a> {
    property: String,
    watch: ConstraintWatch,
    expression: ExprId,
    before: Node<'a>,
    refines: Vec<(String, Span)>,
    complete: BTreeMap<String, bool>,
    found: Option<Finding>,
}

struct Finding {
    trace: Trace,
    label: String,
    state: String,
    error: Option<String>,
}

#[derive(Default)]
pub(super) struct Watches<'a> {
    list: Vec<Watch<'a>>,
}

impl<'a> Watches<'a> {
    pub(super) fn new(explorer: &mut Explorer<'a>, checked: &Checked, options: &Options) -> Self {
        if !checked.names.has_constraint_watches()
            || options.stop_at_first
            || options.tlc_parity
            || options.simulation.is_some()
        {
            return Self::default();
        }
        let names = &checked.names;
        let mut list = Vec::new();
        for declaration in &checked.declarations {
            let DeclKind::Property(..) = &declaration.kind else {
                continue;
            };
            let Some(watch) = names.constraint_watch(&declaration.name) else {
                continue;
            };
            let path = watch.path();
            let refines = checked
                .declarations
                .iter()
                .filter_map(|spec| match &spec.kind {
                    DeclKind::Spec { refinements, .. } => Some((spec, refinements)),
                    _ => None,
                })
                .flat_map(|(spec, refinements)| {
                    refinements
                        .iter()
                        .filter(|refinement| {
                            refinement.instance.as_deref() == Some(path.as_str())
                                && refinement.abstract_spec.as_deref() == Some(&watch.spec)
                        })
                        .map(|refinement| (spec.name.clone(), refinement.target.span.clone()))
                })
                .collect::<Vec<_>>();
            if names.is_mapped_instance(&path) && refines.is_empty() {
                continue;
            }
            let Some(symbol) = explorer.generated_symbols.get(declaration.name.as_str()) else {
                continue;
            };
            let Some(DefinitionKind::Value(expression)) = explorer.definitions[symbol.0] else {
                continue;
            };
            let expression = *expression;
            let Some(Some(before)) = explorer.compiled.get(expression.0).cloned() else {
                continue;
            };
            let on_error = !watch.action;
            let inner = before.clone();
            let total = Node::Bool(Arc::new(move |e, s, b, c| {
                let mark = b.mark();
                match inner.eval(e, s, b, c) {
                    Ok(Value::Bool(value)) => Ok(value),
                    Ok(_) => unreachable!("typed Boolean expression"),
                    Err(_) => {
                        b.truncate(mark);
                        Ok(on_error)
                    }
                }
            }));
            explorer.compiled.replace(expression, total);
            list.push(Watch {
                property: declaration.name.clone(),
                watch: watch.clone(),
                expression,
                before,
                refines,
                complete: BTreeMap::new(),
                found: None,
            });
        }
        Self { list }
    }

    fn searched_in<'w>(&'w self, spec: &'w str) -> impl Iterator<Item = (usize, &'w Watch<'a>)> {
        self.list.iter().enumerate().filter(move |(_, watch)| {
            watch.refines.is_empty() || watch.refines.iter().any(|(name, _)| name == spec)
        })
    }

    pub(super) fn jobs(&self, jobs: &[Job]) -> Vec<Job> {
        let Some(first) = jobs.first() else {
            return Vec::new();
        };
        let hidden = self.searched_in(&first.spec).map(|(_, watch)| {
            let mut job = first.clone();
            job.name = format!("__talia_watch__{}", watch.property);
            job.property = watch.property.clone();
            job.kind = if watch.watch.action {
                "invariant"
            } else {
                "reach"
            }
            .into();
            job.step = watch.watch.action;
            job.expected = Outcome::Holds;
            job.checked_operator = watch.property.clone();
            job.config = String::new();
            job.refinement = None;
            job.frame = None;
            job
        });
        jobs.iter().cloned().chain(hidden).collect()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    pub(super) fn observe(
        &mut self,
        explorer: &Explorer<'a>,
        graph: &Graph<'a>,
        jobs: &[Job],
        stopped: bool,
    ) {
        let Some(first) = jobs.first() else {
            return;
        };
        let ended = !stopped
            && !graph.incomplete
            && !graph.timed_out
            && !graph.interrupted
            && graph.error.is_none()
            && graph.stopped_job.is_none();
        let searched = self
            .searched_in(&first.spec)
            .map(|(position, _)| position)
            .collect::<Vec<_>>();
        for position in searched {
            let watch = &mut self.list[position];
            *watch.complete.entry(first.spec.clone()).or_insert(true) &= ended;
            if watch.found.is_none() {
                watch.found = find(explorer, graph, &first.scenario, watch);
            }
        }
    }

    pub(super) fn finish(self, checked: &Checked, warnings: &mut Vec<trace::Warning>) {
        let mut shown = BTreeSet::new();
        let mut list = self.list;
        list.sort_by_key(|watch| watch.watch.action);
        for mut watch in list {
            let found = watch.found.take();
            let text_match = |warning: &trace::Warning| {
                warning.kind == trace::WarningKind::RefinementConstraint
                    && warning.trace.is_none()
                    && watch
                        .refines
                        .iter()
                        .any(|(_, span)| *span == warning.source)
            };
            let Some(found) = found else {
                let decided = watch
                    .refines
                    .iter()
                    .all(|(spec, _)| watch.complete.get(spec).copied() == Some(true));
                if !watch.refines.is_empty() && decided {
                    warnings.retain(|warning| !text_match(warning));
                }
                continue;
            };
            if !shown.insert((watch.watch.path(), watch.watch.spec.clone())) {
                continue;
            }
            warnings.retain(|warning| !text_match(warning));
            warnings.push(break_warning(checked, &watch, found));
        }
    }
}

fn break_warning(checked: &Checked, watch: &Watch<'_>, found: Finding) -> trace::Warning {
    let ConstraintWatch {
        module, spec, text, ..
    } = &watch.watch;
    let reaches = if watch.watch.action {
        format!(
            "{} takes a step to {} that the action constraint {text} of {module} (spec {spec}) excludes",
            found.label, found.state
        )
    } else {
        format!(
            "{} reaches {}, which the constraint {text} of {module} (spec {spec}) excludes",
            found.label, found.state
        )
    };
    let error = found
        .error
        .map(|error| format!(" (it has no value there: {error})"))
        .unwrap_or_default();
    let (kind, source, carry) = match watch.refines.first() {
        Some((_, span)) => (
            trace::WarningKind::RefinementConstraint,
            span.clone(),
            format!("does not carry over through refines {}", watch.watch.path()),
        ),
        None => (
            trace::WarningKind::InstanceConstraint,
            instance_place(checked, &watch.watch, &watch.property),
            format!("does not hold for {} here", found.label),
        ),
    };
    trace::Warning {
        kind,
        message: format!(
            "{reaches}{error}; a result of {module} alone under that constraint {carry}"
        ),
        source,
        value: None,
        places: Vec::new(),
        trace: Some(Box::new(found.trace)),
    }
}

fn instance_place(checked: &Checked, watch: &ConstraintWatch, property: &str) -> Span {
    let instance = watch.path();
    let first = instance.split('.').next().unwrap_or_default();
    checked
        .names
        .instance_span(first)
        .cloned()
        .unwrap_or_else(|| property_place(checked, property))
}

fn property_place(checked: &Checked, name: &str) -> Span {
    checked
        .declarations
        .iter()
        .find(|declaration| declaration.name == name)
        .map(|declaration| declaration.span.clone())
        .expect("a hidden property of the model")
}

fn find<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    scenario: &str,
    watch: &Watch<'a>,
) -> Option<Finding> {
    let (trace, before, after) = if watch.watch.action {
        let witness = graph.step_properties.get(&watch.property)?;
        let trace = graph_step_trace(explorer, graph, witness).ok()?;
        let before = graph_state(explorer, graph, witness.source).ok()?;
        (trace, before, Some(witness.successor.clone()))
    } else {
        let id = *graph.properties.get(&watch.property)?;
        let trace = read_graph_trace(explorer, graph, id).ok()?;
        (trace, graph_state(explorer, graph, id).ok()?, None)
    };
    finding(explorer, scenario, watch, trace, &before, after.as_ref())
}

fn finding<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    watch: &Watch<'a>,
    trace: Trace,
    before: &State<'a>,
    after: Option<&State<'a>>,
) -> Option<Finding> {
    let mut environment = explorer.scenario_environment(scenario).ok()?;
    let indexes = first_index(explorer, watch, before, after, &mut environment);
    let label = watch.watch.label_with(&indexes);
    let mark = environment.mark();
    if let Some(after) = after {
        for (symbol, value) in explorer.model.states.iter().zip(&after.0) {
            environment.bind(symbol.0, Some(*value));
        }
    }
    let mut cache = eval_cache::CacheLease::new();
    let error = watch
        .before
        .eval(explorer, Some(before), &mut environment, &mut cache)
        .err()
        .map(|error| error.message);
    environment.truncate(mark);
    Some(Finding {
        state: instance_values(
            &trace,
            &watch.watch,
            &label,
            &indexes,
            &explorer.checked.names,
        ),
        trace,
        label,
        error,
    })
}

fn first_index<'a>(
    explorer: &Explorer<'a>,
    watch: &Watch<'a>,
    before: &State<'a>,
    after: Option<&State<'a>>,
    environment: &mut Environment<'a>,
) -> Vec<String> {
    if !watch.watch.label.contains("[]") {
        return Vec::new();
    }
    let ExprKind::Quant {
        binder,
        domain,
        value,
        ..
    } = &explorer.model.expression(watch.expression).kind
    else {
        return Vec::new();
    };
    let Ok(Value::Set(values)) = explorer.eval(*domain, None, environment) else {
        return Vec::new();
    };
    for index in values.iter() {
        let mark = environment.mark();
        environment.bind(binder.0, Some(*index));
        let breaks = match after {
            Some(after) => !matches!(
                explorer.eval_step_bool(*value, before, after, environment),
                Ok(true)
            ),
            None => !matches!(
                explorer.eval_bool(*value, Some(before), environment),
                Ok(false)
            ),
        };
        environment.truncate(mark);
        if breaks {
            return vec![trace_value(explorer, index).human()];
        }
    }
    Vec::new()
}

fn instance_values(
    trace: &Trace,
    watch: &ConstraintWatch,
    label: &str,
    indexes: &[String],
    names: &crate::modules::NameTable,
) -> String {
    let value = |value: &trace::Value| names.translate_text(&value.human());
    let path = watch.path();
    let last = trace.steps.last();
    if let Some(mapped) = last
        .and_then(|step| step.mapped.as_ref())
        .and_then(|mapped| mapped.get(label).or_else(|| mapped.get(&path)))
    {
        return mapped
            .iter()
            .map(|(name, shown)| format!("{label}.{name} = {}", value(shown)))
            .collect::<Vec<_>>()
            .join(", ");
    }
    let prefix = format!("{}__", path.replace('.', "__"));
    let states = trace::replay_changes(trace).unwrap_or_default();
    states
        .last()
        .map(|state| {
            state
                .iter()
                .filter(|(name, _)| name.starts_with(&prefix))
                .map(|(name, shown)| match (indexes, shown) {
                    ([index], trace::Value::Map(entries)) => entries
                        .iter()
                        .find(|(key, _)| key.human() == *index)
                        .map_or_else(
                            || format!("{} = {}", names.display(name), value(shown)),
                            |(_, entry)| {
                                format!("{}[{index}] = {}", names.display(name), value(entry))
                            },
                        ),
                    _ => format!("{} = {}", names.display(name), value(shown)),
                })
                .collect::<Vec<_>>()
                .join(", ")
        })
        .unwrap_or_default()
}
