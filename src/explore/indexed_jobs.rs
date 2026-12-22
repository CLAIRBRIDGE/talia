use super::*;

#[path = "indexed_reach.rs"]
pub(crate) mod indexed_reach;
#[path = "mapped_fits.rs"]
mod mapped_fits;

enum Indexes {
    Empty,
    Hold,
    Fails(Vec<String>),
}

type Bound<'a> = Vec<(SymbolId, Value<'a>)>;

fn indexes<'a>(
    explorer: &Explorer<'a>,
    expression: ExprId,
    levels: usize,
    environment: &mut Environment<'a>,
    bound: &mut Bound<'a>,
    fails: &dyn Fn(ExprId, &mut Environment<'a>, &Bound<'a>) -> bool,
) -> Indexes {
    let quantifier = match &explorer.model.expression(expression).kind {
        ExprKind::Quant {
            universal: true,
            binder,
            domain,
            value,
        } if levels > 0 => Some((*binder, *domain, *value)),
        _ => None,
    };
    let Some((binder, domain, value)) = quantifier else {
        return if fails(expression, environment, bound) {
            Indexes::Fails(vec![])
        } else {
            Indexes::Hold
        };
    };
    let Ok(Value::Set(values)) = explorer.eval(domain, None, environment) else {
        return Indexes::Hold;
    };
    let mut result = Indexes::Empty;
    for index in values.iter() {
        let mark = environment.mark();
        environment.bind(binder.0, Some(*index));
        bound.push((binder, *index));
        let inner = indexes(explorer, value, levels - 1, environment, bound, fails);
        bound.pop();
        environment.truncate(mark);
        match inner {
            Indexes::Fails(mut path) => {
                path.insert(0, trace_value(explorer, index).human());
                return Indexes::Fails(path);
            }
            Indexes::Hold => result = Indexes::Hold,
            Indexes::Empty => {}
        }
    }
    result
}

fn assert_index_name(names: &crate::modules::NameTable, job: &trace::JobReport) -> Option<String> {
    let instances = names.assert_instances(&job.property)?;
    let action = &job.trace.as_ref()?.steps.last()?.action;
    let path = names.action_path(&action.name)?;
    let same = path.instances.len() == instances.len()
        && path
            .instances
            .iter()
            .zip(&instances)
            .all(|(step, (name, indexed))| step.name == *name && step.index.is_some() == *indexed);
    let count = path.indices().count();
    let parameters = names.action_parameter_count(&action.name)?;
    let known = parameters >= count && action.arguments.len() >= parameters;
    if !same || !known {
        return None;
    }
    let indexes = action.arguments[..count]
        .iter()
        .map(|argument| argument.value.human())
        .collect::<Vec<_>>();
    names.assert_label(&job.property, &indexes)
}

pub fn name_indexed_jobs(model: &core::Model, checked: &Checked, report: &mut Report) {
    indexed_reach::join(model, checked, report);
    mapped_fits::name(model, checked, report);
    for job in &mut report.jobs {
        if job.kind == "assert"
            && job.actual == Actual::Counterexample
            && let Some(name) = assert_index_name(&checked.names, job)
        {
            job.index_name = Some(name);
        }
    }
    let hidden_of = |property: &str| {
        let levels = checked.names.indexed_job_levels(property);
        checked
            .names
            .indexed_job(property)
            .or_else(|| checked.names.mapped_step_frame(property))
            .filter(|_| levels > 0)
            .map(|hidden| (hidden, levels))
    };
    if !report
        .jobs
        .iter()
        .any(|job| hidden_of(&job.property).is_some())
    {
        return;
    }
    let arena = ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    for job in &mut report.jobs {
        let Some((hidden, levels)) = hidden_of(&job.property) else {
            continue;
        };
        let Some(symbol) = explorer.generated_symbols.get(hidden).copied() else {
            continue;
        };
        let Some(DefinitionKind::Value(expression)) = explorer.definitions[symbol.0] else {
            continue;
        };
        let Ok(mut environment) = explorer.scenario_environment(&job.scenario) else {
            continue;
        };
        let trace = (job.actual == Actual::Counterexample)
            .then_some(job.trace.as_ref())
            .flatten();
        let states = trace
            .and_then(|trace| trace::replay_changes(trace).ok())
            .and_then(|values| {
                values
                    .iter()
                    .map(|values| explorer.state_from_trace_values(values))
                    .collect::<Option<Vec<_>>>()
            })
            .unwrap_or_default();
        let end = trace.and_then(|trace| trace.end.as_ref());
        let (step, temporal) = (job.step, job.kind == "temporal");
        let scenario = job.scenario.as_str();
        let found = indexes(
            &explorer,
            *expression,
            levels,
            &mut environment,
            &mut Vec::new(),
            &|value, environment, bound| {
                if temporal {
                    let falsified =
                        liveness::lasso_falsifies(&explorer, scenario, value, bound, &states, end);
                    return falsified == Some(true);
                }
                let holds = match states.as_slice() {
                    [.., before, after] if step => {
                        explorer.eval_step_bool(value, before, after, environment)
                    }
                    [.., last] if !step => explorer.eval_bool(value, Some(last), environment),
                    _ => Ok(true),
                };
                matches!(holds, Ok(false))
            },
        );
        match found {
            Indexes::Empty => {
                if matches!(job.actual, Actual::Holds | Actual::BoundedHolds)
                    && job.reason.is_none()
                {
                    job.reason = Some(trace::TAUTOLOGY_REASON.into());
                }
            }
            Indexes::Fails(_)
                if job.index_name.is_some()
                    && checked.names.mapped_assert_job(&job.property).is_some() => {}
            Indexes::Fails(path) => {
                job.index_name = Some(checked.names.indexed_job_label(&job.property, &path));
            }
            Indexes::Hold => {}
        }
    }
}
