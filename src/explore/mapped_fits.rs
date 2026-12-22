use super::*;

type Found = Vec<(String, String)>;

pub(super) fn name(model: &core::Model, checked: &Checked, report: &mut Report) {
    let wanted = |job: &trace::JobReport| {
        job.actual == Actual::Counterexample
            && job.trace.is_some()
            && checked.names.mapped_assert_job(&job.property).is_some()
    };
    if !report.jobs.iter().any(wanted) {
        return;
    }
    let arena = ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    for job in &mut report.jobs {
        if !wanted(job) {
            continue;
        }
        let Some((text, index_name)) = fits(&explorer, checked, job) else {
            continue;
        };
        if let Some(step) = job.trace.as_mut().and_then(|trace| trace.steps.last_mut()) {
            step.fits = Some(text);
        }
        if index_name.is_some() {
            job.index_name = index_name;
        }
    }
}

fn fits(
    explorer: &Explorer<'_>,
    checked: &Checked,
    job: &trace::JobReport,
) -> Option<(String, Option<String>)> {
    let mapped = checked.names.mapped_assert_job(&job.property)?;
    let paths = &mapped.paths;
    let operator = checked
        .names
        .indexed_job(&job.property)
        .unwrap_or(&job.property);
    let symbol = explorer.generated_symbols.get(operator).copied()?;
    let Some(DefinitionKind::Value(expression)) = explorer.definitions[symbol.0] else {
        return None;
    };
    let states = trace::replay_changes(job.trace.as_ref()?)
        .ok()?
        .iter()
        .map(|values| explorer.state_from_trace_values(values))
        .collect::<Option<Vec<_>>>()?;
    let [.., before, after] = states.as_slice() else {
        return None;
    };
    let mut environment = explorer.scenario_environment(&job.scenario).ok()?;
    let walk = Walk {
        explorer,
        before,
        after,
        count: paths.len(),
    };
    let levels = checked.names.indexed_job_levels(&job.property);
    let mut indexes = Vec::new();
    let (path, found) = walk.open(*expression, levels, &mut environment, &mut indexes)?;
    let label = if indexes.is_empty() {
        checked.names.display(&job.property).to_string()
    } else {
        checked.names.indexed_job_label(&job.property, &indexes)
    };
    let own = mapped.label.replace("[]", "");
    let prefix = label
        .strip_suffix(&own)
        .map_or("", |prefix| prefix.trim_end_matches('.'));
    let path = &paths[path];
    let value = |name: &str| {
        found
            .iter()
            .rev()
            .find(|(binder, _)| binder == name)
            .map(|(_, value)| value.clone())
    };
    let mut arguments = path
        .arguments
        .iter()
        .map(|argument| value(argument).unwrap_or_else(|| argument.clone()))
        .collect::<Vec<_>>();
    let indexes = path.call.matches("[]").count().min(arguments.len());
    let index_values = arguments.drain(..indexes).collect::<Vec<_>>();
    let call = filled(&path.call, &index_values);
    let mut text = if prefix.is_empty() {
        call
    } else {
        format!("{prefix}.{call}")
    };
    if !arguments.is_empty() {
        text.push_str(&format!("({})", arguments.join(", ")));
    }
    for binder in &path.binders {
        if let Some(value) = value(binder) {
            let written = binder
                .strip_prefix("$b")
                .and_then(|fresh| fresh.split_once('_'))
                .map_or(binder.as_str(), |(_, written)| written);
            text.push_str(&format!(", {written} = {value}"));
        }
    }
    let instance = |label: &str| {
        label
            .rsplit_once('.')
            .map(|(instance, _)| instance.to_string())
    };
    let (holder, holder_arguments) = &path.holder;
    let holder_indexes = holder.matches("[]").count().min(holder_arguments.len());
    let holder_values = holder_arguments[..holder_indexes]
        .iter()
        .map(|argument| value(argument).unwrap_or_else(|| argument.clone()))
        .collect::<Vec<_>>();
    let index_name = (mapped.label.contains("[]")
        && instance(&mapped.label) == instance(holder)
        && !holder_values.is_empty())
    .then(|| {
        let own = filled(&mapped.label, &holder_values);
        if prefix.is_empty() {
            own
        } else {
            format!("{prefix}.{own}")
        }
    });
    Some((text, index_name))
}

fn filled(label: &str, values: &[String]) -> String {
    let mut parts = label.split("[]");
    let mut text = parts.next().unwrap_or_default().to_string();
    for (part, value) in parts.zip(values) {
        text.push_str(&format!("[{value}]{part}"));
    }
    text
}

struct Walk<'w, 'a> {
    explorer: &'w Explorer<'a>,
    before: &'w State<'a>,
    after: &'w State<'a>,
    count: usize,
}

impl<'a> Walk<'_, 'a> {
    fn open(
        &self,
        expression: ExprId,
        levels: usize,
        environment: &mut Environment<'a>,
        indexes: &mut Vec<String>,
    ) -> Option<(usize, Found)> {
        let expression = self.through_calls(expression, environment);
        if levels > 0
            && let ExprKind::Quant {
                universal: true,
                binder,
                domain,
                value,
            } = &self.explorer.model.expression(expression).kind
        {
            let (binder, value) = (*binder, *value);
            let Ok(Value::Set(values)) =
                self.explorer.eval(*domain, Some(self.before), environment)
            else {
                return None;
            };
            for index in values.iter() {
                let mark = environment.mark();
                environment.bind(binder.0, Some(*index));
                indexes.push(trace_value(self.explorer, index).human());
                let found = self.open(value, levels - 1, environment, indexes);
                environment.truncate(mark);
                if found.is_some() {
                    return found;
                }
                indexes.pop();
            }
            return None;
        }
        let mut conjuncts = Vec::new();
        let mut rest = expression;
        for _ in 1..self.count {
            match &self.explorer.model.expression(rest).kind {
                ExprKind::Binary(Binary::And, left, right) => {
                    conjuncts.push(*right);
                    rest = *left;
                }
                _ => return None,
            }
        }
        conjuncts.push(rest);
        conjuncts.reverse();
        conjuncts
            .into_iter()
            .enumerate()
            .find_map(|(index, conjunct)| {
                let mut found = Found::new();
                self.breaks(conjunct, environment, &mut found)
                    .then_some((index, found))
            })
    }

    fn through_calls(&self, expression: ExprId, environment: &mut Environment<'a>) -> ExprId {
        let mut expression = expression;
        while let ExprKind::Call(symbol, arguments) =
            &self.explorer.model.expression(expression).kind
        {
            let Some(DefinitionKind::Function { parameters, body }) =
                self.explorer.definitions[symbol.0]
            else {
                break;
            };
            for (parameter, argument) in parameters.iter().zip(arguments) {
                let Ok(value) = self
                    .explorer
                    .eval(*argument, Some(self.before), environment)
                else {
                    return expression;
                };
                environment.bind(parameter.0, Some(value));
            }
            expression = *body;
        }
        expression
    }

    fn breaks(
        &self,
        expression: ExprId,
        environment: &mut Environment<'a>,
        found: &mut Found,
    ) -> bool {
        let expression = self.through_calls(expression, environment);
        match &self.explorer.model.expression(expression).kind {
            ExprKind::Quant {
                universal: true,
                binder,
                domain,
                value,
            } => {
                let (binder, value) = (*binder, *value);
                let Ok(Value::Set(values)) =
                    self.explorer.eval(*domain, Some(self.before), environment)
                else {
                    return false;
                };
                let name = self.explorer.model.symbol(binder).source_name.clone();
                for member in values.iter() {
                    let mark = environment.mark();
                    environment.bind(binder.0, Some(*member));
                    found.push((name.clone(), trace_value(self.explorer, member).human()));
                    let breaks = self.breaks(value, environment, found);
                    environment.truncate(mark);
                    if breaks {
                        return true;
                    }
                    found.pop();
                }
                false
            }
            ExprKind::Binary(Binary::Implies, left, right) => {
                let right = *right;
                matches!(
                    self.explorer
                        .eval_step_bool(*left, self.before, self.after, environment),
                    Ok(true)
                ) && self.breaks(right, environment, found)
            }
            _ => matches!(
                self.explorer
                    .eval_step_bool(expression, self.before, self.after, environment),
                Ok(false)
            ),
        }
    }
}
